import Observations

/-! The diagnostics of the basis algorithm. Every element observed at
least once enters the group. The sampling analysis does not require
estimating individual probabilities. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α} {C V : Finset α}
    {q m R : ℕ} [NeZero q]
abbrev Diagnostics (α : Type*) (q m R : ℕ) := Fin (R^4) → Toss α q m

def large (M : Rank α) (C V : Finset α) (r : Toss α q m) :=
  V.card ≤ 2 * (arrives (64*m) V r).card ∧
  M.Indep (C ∪ arrives (64*m) V r)

def group (M : Rank α) (C V : Finset α) (z : Diagnostics α q m R) :=
  V.filter fun x => ∃ i, sees M C V x (z i)

theorem group_sub (z : Diagnostics α q m R) : group M C V z ⊆ V :=
  filter_subset _ _

variable [Fintype α] [NeZero m]

theorem sparse_arrivals (V : Finset α) :
    pr (fun r : Toss α q m => ¬V.card ≤ 2*(arrives (64*m) V r).card) ≤ 1/4 := by
  let X (r : Toss α q m) : ℝ := (V.card:ℝ) - (arrives (64*m) V r).card
  have ex : avg X = (V.card:ℝ)*(1-rate q) := by
    unfold X
    rw [avg_sub,avg_const]
    have he := avg_card V (fun x (r : Toss α q m) => tick (r x) ≤ 64*m)
    have ha (x : α) : pr (fun r : Toss α q m => tick (r x) ≤ 64*m) = rate q :=
      (pr_eval x (fun c : Coin q m => tick c ≤ 64*m)).trans tick_last
    simp only [ha,sum_const,nsmul_eq_mul] at he
    unfold arrives sample
    rw [he]
    ring
  have hn (r : Toss α q m) : 0 ≤ X r := by
    have sub : arrives (64*m) V r ⊆ V := by
      intro i hi
      simp only [arrives,sample,mem_filter] at hi
      exact hi.1
    exact sub_nonneg.mpr (by exact_mod_cast card_le_card sub)
  rcases V.eq_empty_or_nonempty with h|h
  · rw [h]
    simp [pr,flag]
  have hv : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr h
  have hh := avg_markov (c := (V.card:ℝ)/2) hn
  rw [ex] at hh
  have hs : pr (fun r : Toss α q m => ¬V.card ≤ 2*(arrives (64*m) V r).card) ≤
      pr (fun r => V.card/2 ≤ X r) := by
    apply pr_mono
    intro r hr
    have hh : (2:ℝ) * (arrives (64*m) V r).card < V.card := by
      exact_mod_cast lt_of_not_ge hr
    unfold X
    linarith
  apply hs.trans
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < V.card/2 by positivity)
  apply hh.trans
  nlinarith [rate_bounds (q := q)]

theorem no_large (M : Rank α) (C V : Finset α) (hR : 64 ≤ R)
    (hl : chance q m (bad M C) V (64*m) < 1/2) :
    pr (fun z : Diagnostics α q m R => ∀ i, ¬ large M C V (z i)) ≤ 1/(R:ℝ) := by
  have hr : (64:ℝ) ≤ R := by exact_mod_cast hR
  have hpos : (0:ℝ) < R := by linarith
  have extra : pr (fun r : Toss α q m => ¬bad M C (arrives (64*m) V r)) ≤
      pr (large (q := q) (m := m) M C V) +
      pr (fun r : Toss α q m => ¬V.card ≤ 2*(arrives (64*m) V r).card) := by
    apply pr_split
    intro r hi
    by_cases h : V.card ≤ 2*(arrives (64*m) V r).card
    · exact .inl ⟨h,not_not.mp hi⟩
    · exact .inr h
  rw [pr_not] at extra
  unfold chance at hl
  have hb : 1/4 ≤ pr (large (q := q) (m := m) M C V) := by
    linarith [sparse_arrivals (q := q) (m := m) V]
  apply miss_bound (large (q := q) (m := m) M C V) hpos
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
  have hx : 4*R ≤ R^4 := by
    calc
      4*R ≤ R*R := Nat.mul_le_mul_right _ (by omega)
      _ = R^2 := (sq R).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  linarith [show (4:ℝ)*R ≤ ↑(R^4 : ℕ) by exact_mod_cast hx]

def reliable (M : Rank α) (C V : Finset α) (z : Diagnostics α q m R) :=
  (∀ x ∈ V, x ∉ group M C V z → pr (sees (q := q) (m := m) M C V x) ≤ 1/(16*R)) ∧
  (∀ x ∈ group M C V z, 1/(R:ℝ)^10 ≤ pr (sees (q := q) (m := m) M C V x))

set_option maxHeartbeats 480000 in
theorem diagnostics_ok (M : Rank α) (C V : Finset α)
    (hR : 64 ≤ R) (hn : Fintype.card α ≤ R) :
    pr (fun z : Diagnostics α q m R => ¬reliable M C V z) ≤ 2/(R:ℝ) := by
  have hr : (64:ℝ) ≤ R := by exact_mod_cast hR
  have hpos : (0:ℝ) < R := by linarith
  let E (x : α) := sees (q := q) (m := m) M C V x
  let skip (x : α) (z : Diagnostics α q m R) :=
    x ∈ V ∧ x ∉ group M C V z ∧ 1/(16*R) < pr (E x)
  let rare (x : α) (z : Diagnostics α q m R) :=
    x ∈ group M C V z ∧ pr (E x) < 1/(R:ℝ)^10
  have a (x : α) : pr (skip x) ≤ 1/(R:ℝ)^2 := by
    by_cases g : 1/(16*R) < pr (E x)
    · have hu : pr (skip x) ≤ pr (fun z : Diagnostics α q m R => ∀ i, ¬E x (z i)) := by
        apply pr_mono
        rintro z ⟨hx,hg,_⟩ i he
        exact hg (mem_filter.mpr ⟨hx,i,he⟩)
      apply hu.trans
      apply miss_bound (E x) (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left g.le (by positivity))
      rw [Nat.cast_pow]
      field_simp
      nlinarith
    · have he (z : Diagnostics α q m R) : ¬skip x z := fun h => g h.2.2
      simp only [pr,flag_no (he _),avg_const]
      positivity
  have b (x : α) : pr (rare x) ≤ 1/(R:ℝ)^2 := by
    by_cases g : pr (E x) < 1/(R:ℝ)^10
    · have each (i : Fin (R^4)) : pr (fun z : Diagnostics α q m R => E x (z i)) ≤ 1/(R:ℝ)^10 :=
        (pr_eval i (E x)).trans_le g.le
      have hh := pr_exists (I := Fin (R^4)) (A := Diagnostics α q m R)
        (P := fun i z => E x (z i)) each
      rw [Fintype.card_fin,Nat.cast_pow] at hh
      apply le_trans _ (hh.trans _)
      · apply pr_mono
        rintro z ⟨hx,_⟩
        exact (mem_filter.mp hx).2
      · field_simp
        nlinarith [show 1 ≤ (R:ℝ)^4 from one_le_pow₀ (by linarith)]
    · have he (z : Diagnostics α q m R) : ¬rare x z := fun h => g h.2
      simp only [pr,flag_no (he _),avg_const]
      positivity
  have ha := pr_exists (P := skip) a
  have hb := pr_exists (P := rare) b
  apply le_trans _ ((add_le_add ha hb).trans _)
  · apply pr_split
    intro z hz
    by_contra! he
    apply hz
    constructor
    · exact fun x hx h => le_of_not_gt (fun hp => he.1 x ⟨hx,h,hp⟩)
    · exact fun x hx => le_of_not_gt (fun hp => he.2 x ⟨hx,hp⟩)
  · field_simp
    linarith [show (Fintype.card α:ℝ) ≤ R by exact_mod_cast hn]

end BatchMI.Finite

