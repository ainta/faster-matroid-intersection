import WorkWitness

/-! The random exclusion row retains a witness at sufficient density.
Only O(q m²) fresh samples are needed in the last geometric batch. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V G : Finset α}
  {q m j : ℕ} [NeZero q] [NeZero m] {x : α}

abbrev TryRow (α : Type*) (q m j : ℕ) :=
  Fin q × Mask α q × Deck (Toss α q m) (j+1)

def fullReport (M : Rank α) (C V G : Finset α) (a : TryRow α q m j) :=
  report (rejection C V a.1 a.2.1 M) (candidates G a.2.1) j a.2.2

theorem witness_hit (hx : x ∈ G) (hj : 4*q*price m ≤ 2^j) (i : Fin q) (D : Mask α q)
    (hd : D x = 0) (h : 1/(2*q*(price m:ℝ)) ≤ density (sees (m := m) M C V x) i D) :
    1/2 ≤ pr (fun z : Deck (Toss α q m) (j+1) => x ∈ fullReport M C V G (i,D,z)) := by
  let E (r : Toss α q m) := sees M C V x (fixRow i D r)
  let F := rejection (m := m) C V i D M
  let X := candidates G D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : 0 < price m := by unfold price; positivity
  have hl : (2:ℝ) ≤ (↑(2^j : ℕ) : ℝ) * pr E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    rw [show (2:ℝ)*(2*q*price m)=4*q*price m by ring]
    exact_mod_cast hj
  have miss := (stay_prob (D := X) (F := F) x E (fun _ _ hy _ he =>
    rejected_of_seen hy hd he) j).trans (miss_bound E (by norm_num) hl)
  have hx' : x ∈ X := mem_filter.mpr ⟨hx,hd⟩
  have he : pr (fun z : Deck (Toss α q m) (j+1) => x ∈ fullReport M C V G (i,D,z)) =
      1 - pr (fun z => x ∈ active F X (j+1) z) :=
    pr_complement fun _ => mem_sdiff.trans (and_iff_right hx')
  rw [he]
  linarith

theorem row_hit (hx : x ∈ G) (hj : 4*q*price m ≤ 2^j) (i : Fin q)
    (h : 1/2 ≤ pr (fun D => 1/(2*q*(price m:ℝ)) ≤ density (sees (m := m) M C V x) i D)) :
    1/(32*q) ≤ pr (fun z : Mask α q × Deck (Toss α q m) (j+1) => x ∈ fullReport M C V G (i,z)) := by
  let good (D : Mask α q) := 1/(2*q*(price m:ℝ)) ≤ density (sees (m := m) M C V x) i D
  let ok (D : Mask α q) := D x = 0 ∧ good D
  have ho : pr ok = (1/(8*q)) * pr good := by
    have e := pr_unseen x (fun y : Color q => y = 0) good (fun y D => by
      unfold good
      rw [density_ignore (sees_ignore M C V x)])
    rw [pr_single,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at e
    exact e
  rw [pr_prod]
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have low : 1/(32*(q:ℝ)) ≤ (1/2)*pr ok := by
    rw [ho]
    calc
      _ = 1/2 * (1/(8*(q:ℝ)) * (1/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
        (by positivity)) (by norm_num)
  apply low.trans
  change 1/2 * avg (fun D => flag (ok D)) ≤ _
  rw [← avg_mul]
  apply avg_mono
  intro D
  by_cases hg : ok D
  · rw [flag_yes hg,mul_one]
    exact witness_hit hx hj i D hg.1 hg.2
  · rw [flag_no hg,mul_zero]
    exact pr_nonneg _

theorem report_rate (room : Room α q m) (hx : x ∈ G) (hd : Disjoint C V)
    (hf : 1/(price m:ℝ) ≤ freq q m M C V x) (hj : 4*q*price m ≤ 2^j) :
    1/(32*(q:ℝ)^2) ≤ pr (fun a : TryRow α q m j => x ∈ fullReport M C V G a) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : 0 < price m := by unfold price; positivity
  have hu : 2*price m < 2^q := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by omega : 2 < 4*q) hp) room.trials
  have hs : 1/(price m:ℝ) ≤ pr (sees (q := q) (m := m) M C V x) :=
    hf.trans (pr_mono fun _ h => circuit_sees hd h)
  obtain ⟨i,hi⟩ := good_row _ (by positivity) hs (by exact_mod_cast hu)
  have h := row_hit hx hj i hi
  rw [pr_prod]
  unfold avg
  rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
  calc
    _ = 1/(32*(q:ℝ)) := by field_simp
    _ ≤ _ := h.trans (single_le_sum
      (f := fun k : Fin q => pr (fun z : Mask α q × Deck (Toss α q m) (j+1) =>
        x ∈ fullReport M C V G (k,z))) (fun _ _ => pr_nonneg _) (mem_univ i))

theorem enough_rate (room : Room α q m) (hd : Disjoint C V) (hg : Cluster q m M C V G)
    (hj : 4*q*price m ≤ 2^j) :
    1/(64*(q:ℝ)^2) ≤ pr (fun a : TryRow α q m j => enough q G (fullReport M C V G a)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have den : 0 < 64*(q:ℝ)^2 := by positivity
  rcases G.eq_empty_or_nonempty with hem|hne
  · rw [hem]
    have hl : 1 ≤ 64*(q:ℝ)^2 := by exact_mod_cast
      (Nat.one_le_iff_ne_zero.mpr (by positivity : 64*q^2 ≠ 0))
    simp only [enough,card_empty,Nat.zero_le,pr,flag_yes trivial,avg_const]
    exact (div_le_iff₀ den).mpr (by linarith)
  let Y (a : TryRow α q m j) := fullReport M C V G a
  let X (a : TryRow α q m j) : ℝ := (Y a).card
  have hsub (a : TryRow α q m j) : Y a ⊆ G := sdiff_subset.trans (filter_subset _ _)
  have hlow : (G.card:ℝ) * (1/(32*(q:ℝ)^2)) ≤ avg X := by
    have low := sum_le_sum (s := G) (fun x hx => report_rate room hx hd (hg.2 x hx) hj)
    rw [sum_const,nsmul_eq_mul] at low
    exact low.trans_eq (avg_length G Y hsub).symm
  have up (a : TryRow α q m j) : X a ≤ (G.card:ℝ) := by
    unfold X
    exact_mod_cast card_le_card (hsub a)
  have tail := avg_tail X (c := G.card/(64*(q:ℝ)^2)) (by positivity) up
  have cmp : pr (fun a => G.card/(64*(q:ℝ)^2) ≤ X a) ≤
      pr (fun a : TryRow α q m j => enough q G (fullReport M C V G a)) := by
    apply pr_mono
    intro a ha
    rw [div_le_iff₀ den,mul_comm] at ha
    unfold enough
    unfold X Y at ha
    exact_mod_cast ha
  apply le_trans _ cmp
  have hp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hp
  rw [show (G.card:ℝ)*(1/(32*(q:ℝ)^2)) =
    G.card/(64*(q:ℝ)^2)+(G.card:ℝ)*(1/(64*(q:ℝ)^2)) by ring] at hlow
  linarith only [hlow,tail]

end BatchMI.Efficient
#print axioms BatchMI.Efficient.enough_rate
