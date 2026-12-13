import WorkQueries
import WorkConfidence

/-!
# Classifying the frequencies of selected elements

Report whether an element was ever seen in a capped geometric search.
At the two frequency thresholds there is a constant gap in this binary
statistic. A majority of independent searches works even though a capped
search may have discarded its whole list.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α A : Type*} [LinearOrder α] [Fintype α] {M : Rank α}
  {K : Rank α → Prop} {C V T : Finset α} {q m a j d p : ℕ} [NeZero q]

def price (m : ℕ) := 8388608*m^2

/-- The logarithmic parameter must cover both the ground set and the
sampling budgets. The latter can refer to the local size of a subproblem. -/
structure Room (α : Type*) [Fintype α] (q m : ℕ) : Prop where
  size : Fintype.card α < 2^q
  trials : 4*q*price m ≤ 2^q

omit [LinearOrder α] [NeZero q] in
theorem Room.small (h : Room α q m) (V : Finset α) : V.card < 2^q :=
  (card_le_univ V).trans_lt h.size

def voteError (n q : ℕ) := (n:ℝ)*(2*gap q)

def majority (T : Finset α) {n : ℕ} (f : Fin n → Finset α) :=
  T.filter fun x => (1:ℝ)/2 ≤ avg (fun i => flag (x ∈ f i))

def Accurate [Fintype A] (g : A → Rank α → Finset α) (T : Finset α)
    (M : Rank α) (Y : Finset α) :=
  Y ⊆ T ∧
  (∀ x ∈ T, 3/4 ≤ pr (fun z => x ∈ g z M) → x ∈ Y) ∧
  (∀ x ∈ Y, 1/4 < pr (fun z => x ∈ g z M))

omit [LinearOrder α] in
theorem vote_trial [Fintype A] [Nonempty A] (T : Finset α)
    (g : A → Rank α → Finset α) (h : ∀ z, Learns K (g z) (fun _ => d) (fun _ => p)) :
    Trial K (Accurate g T) d (512*q*p) (voteError (Fintype.card α) q) := by
  let G (z : Fin (512*q) → A) (M : Rank α) := ∀ x,
    |empirical (fun a => flag (x ∈ g a M)) z - pr (fun a => x ∈ g a M)| ≤ (1:ℝ)/8
  apply Trial.ofSeeds G (fun M _ => majority_tail (fun x a => x ∈ g a M))
  intro z
  have all := learns_all (d := fun _ => d) (P := fun _ _ => p) (f := fun i => g (z i))
    fun i => h (z i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at all
  apply all.change (majority T) (fun _ hx => hx.1)
  · rintro M hx _ rfl
    refine ⟨filter_subset _ _,?_,?_⟩
    · intro x ht hp
      have hh := (abs_le.mp (hx.2 x)).1
      exact mem_filter.mpr ⟨ht,show 1/2 ≤ empirical (fun a => flag (x ∈ g a M)) z by
        linarith⟩
    · intro x hx'
      have hh := (abs_le.mp (hx.2 x)).2
      have he : 1/2 ≤ empirical (fun a => flag (x ∈ g a M)) z := (mem_filter.mp hx').2
      linarith
  all_goals intros; exact le_rfl

def Classified (q m a : ℕ) [NeZero q] (C V T : Finset α) (M : Rank α) (Y : Finset α) :=
  Y ⊆ T ∧
  (∀ x ∈ T, 1/(↑(a*m^2 : ℕ) : ℝ) ≤ freq q m M C V x → x ∈ Y) ∧
  ∀ x ∈ Y, 1/(↑(128*a*m^2 : ℕ) : ℝ) ≤ freq q m M C V x

variable [NeZero m]

theorem classify_reports (ha : 0 < a) (hj : 8*(a*m^2) ≤ 2^j)
    (hj' : 2^j ≤ 2*(8*(a*m^2))) {Y : Finset α}
    {g : Deck (Toss α q m) (j+1) → Rank α → Finset α}
    (h : ∀ z, g z M = report (occurrences q m C V M) T j z ∨ g z M = ∅)
    (he : pr (fun z => g z M ≠ report (occurrences q m C V M) T j z) ≤ 1/(8:ℝ))
    (hy : Accurate g T M Y) : Classified q m a C V T M Y := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  let F := occurrences q m C V M
  let B := a*m^2
  have hb : (0:ℝ) < B := by unfold B; positivity
  refine ⟨hy.1,?_,?_⟩
  · intro x hx hp
    let E (r : Toss α q m) := x ∈ circuit M C V r
    have hl : (8:ℝ) ≤ (↑(2^j : ℕ) : ℝ) * pr E := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity))
      change _ ≤ _ * (1/(B:ℝ))
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hb]
      exact_mod_cast hj
    have miss := (stay_prob (D := T) (F := F) x E (fun _ _ hx' _ hr =>
      mem_inter.mpr ⟨hr,hx'⟩) j).trans (miss_bound E (by norm_num) hl)
    have hn : pr (fun z => x ∉ g z M) ≤ 1/(8:ℝ)+1/8 := by
      apply le_trans _ (add_le_add he miss)
      apply pr_split
      intro z hz
      by_cases hh : g z M = report F T j z
      · rw [hh] at hz
        exact Or.inr (by_contra fun h' => hz (mem_sdiff.mpr ⟨hx,h'⟩))
      · exact Or.inl hh
    rw [pr_not (fun z => x ∈ g z M)] at hn
    exact hy.2.1 x hx (by linarith)
  · intro x hx
    have hl : pr (fun z => x ∈ g z M) ≤
        (↑(2^(j+1) : ℕ) : ℝ) * freq q m M C V x := by
      refine le_trans ?_ ((found_prob (occ_mono (q := q) (m := m) M C V T)
        (hy.1 hx) (j+1)).trans (mul_le_mul_of_nonneg_left (pr_mono ?_) (by positivity)))
      · apply pr_mono
        intro z hz
        rcases h z with hz'|hz'
        · rw [hz'] at hz
          exact (mem_sdiff.mp hz).2
        · simp [hz'] at hz
      · exact fun _ hr => (mem_inter.mp hr).1
    have hu : 4*(↑(2^(j+1) : ℕ) : ℝ) ≤ ↑(128*a*m^2 : ℕ) := by
      exact_mod_cast (show 4*2^(j+1) ≤ 128*a*m^2 by rw [pow_succ]; nlinarith)
    have hf := pr_nonneg (fun r : Toss α q m => x ∈ circuit M C V r)
    change 0 ≤ freq q m M C V x at hf
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hy.2.2 x hx,hl,mul_le_mul_of_nonneg_right hu hf]

def classDepth (q : ℕ) := (q+1)*(2*q+1)
def classWork (q : ℕ) := 512*q*(2*q+1)*8*(q+1)*(2+32*65536)

theorem classify (room : Room α q m) (ha : 0 < a) (ha' : a ≤ 65536)
    (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V) (hs : T ⊆ V) (ht : T.card ≤ m^2) :
    Trial K (Classified q m a C V T) (classDepth q) (classWork q*m^2)
      (voteError (Fintype.card α) q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hsize : 8*(a*m^2) ≤ 2^q := by
    apply le_trans _ room.trials
    unfold price
    nlinarith only [Nat.mul_le_mul_right (m^2) (show 8*a ≤ 4*q*8388608 by omega)]
  obtain ⟨j,hj,h1,h2⟩ := dyadic (by positivity) hsize
  obtain ⟨g,hg,hspec⟩ := harvest (list_circuit (q := q) (m := m) hd hc (room.small V) hs)
    (fun M _ => occ_mono M C V T) (R := 8) (by decide) j
  apply (vote_trial (q := q) T g hg).change id (fun _ hx => hx)
  · intro M hM Y hy
    exact classify_reports ha h1 h2 (hspec M hM).1
      (by simpa using (hspec M hM).2) hy
  · exact Nat.mul_le_mul_right _ (by omega)
  · have he : 2*T.card+2^(j+1) ≤ (2+32*65536)*m^2 := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (m^2) ha']
    have hw : allowance T.card j ≤ (q+1)*((2+32*65536)*m^2) :=
      Nat.mul_le_mul (by omega) he
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)))
    exact le_of_eq (by unfold classWork; ring)
  · exact le_rfl

end BatchMI.Efficient
#print axioms BatchMI.Efficient.classify
