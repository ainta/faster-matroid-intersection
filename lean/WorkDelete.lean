import WorkExclusion

/-!
# Deletion from one group

Cap work for each exclusion experiment, then make independent copies
concurrently. Use one whole successful report. No union of the reports
from different masks is required.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α A : Type*} [LinearOrder α] [Fintype α] {K : Rank α → Prop}
  {C V G : Finset α} {q m j d p : ℕ} [NeZero q]

def Deletes (q : ℕ) (C V G : Finset α) (M : Rank α) (D : Finset α) :=
  D ⊆ G ∧ Safe M C V D ∧ enough q G D

def preferred {n : ℕ} (q : ℕ) (G : Finset α) (y : Fin n → Finset α) :=
  if h : ∃ i, enough q G (y i) then y h.choose else ∅

def repeats (q : ℕ) := 128*q^2*q

omit [Fintype α] in
theorem repeat_delete [Fintype A] [Nonempty A] (g : A → Rank α → Finset α)
    (h : ∀ a, Learns K (g a) (fun _ => d) (fun _ => p))
    (hs : ∀ M, K M → ∀ a, g a M ⊆ G ∧ Safe M C V (g a M))
    (hp : ∀ M, K M → 1/(↑(128*q^2 : ℕ) : ℝ) ≤ pr (fun a => enough q G (g a M))) :
    Trial K (Deletes q C V G) d (repeats q * p) (gap q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  apply Trial.ofSeeds (fun (z : Fin (repeats q) → A) M => ∃ i, enough q G (g (z i) M))
  · intro M hM
    simp only [not_exists]
    exact miss_many _ (by positivity) (hp M hM) q
  · intro z
    have all := learns_all (f := fun i => g (z i)) (P := fun _ _ => p) fun i => h (z i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at all
    apply all.change (preferred q G) (fun _ hx => hx.1)
    · rintro M ⟨hM,he⟩ _ rfl
      rw [preferred,dif_pos he]
      exact ⟨(hs M hM _).1,(hs M hM _).2,he.choose_spec⟩
    all_goals intros; exact le_rfl

def attemptWork (q : ℕ) := listWork q * (128*q^2*((q+1)*(2+16*q*8388608)))
def deleteWork (q : ℕ) := repeats q * attemptWork q
def deleteDepth (q : ℕ) := (q+1)*(q+2*greedyRate q)

variable [NeZero m]

omit [LinearOrder α] [Fintype α] [NeZero q] in
theorem deletion_bounds (hj : j ≤ q) (hu : 2^j ≤ 2*(4*q*price m)) {n : ℕ} (hn : n ≤ m^2) :
    (j+1)*listDepth q m ≤ deleteDepth q*m ∧
    listWork q*(128*q^2 * allowance n j) ≤ attemptWork q*m^2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  constructor
  · rw [deleteDepth,Nat.mul_assoc,listDepth]
    apply Nat.mul_le_mul (Nat.succ_le_succ hj)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hm)
      (by nlinarith [Nat.mul_le_mul_left (greedyRate q) (show m+1 ≤ 2*m by omega)])
  · have he : 2*n+2^(j+1) ≤ (2+16*q*8388608)*m^2 := by
      unfold price at hu
      rw [pow_succ]
      nlinarith
    have hw : allowance n j ≤ (q+1)*((2+16*q*8388608)*m^2) :=
      Nat.mul_le_mul (Nat.succ_le_succ hj) he
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)).trans_eq
      (by unfold attemptWork; ring)

set_option synthInstance.maxSize 300 in
theorem delete_group (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hg : G ⊆ V) (hb : G.card ≤ m^2)
    (hf : ∀ M, K M → Cluster q m M C V G) :
    Trial K (Deletes q C V G) (deleteDepth q*m) (deleteWork q*m^2) (gap q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : 0 < price m := by unfold price; positivity
  obtain ⟨j,hj,hl,hu⟩ := dyadic (by positivity) room.trials
  choose g hg' hspec using fun i D => harvest (list_rejections room hc hd hg hb i D)
    (fun M _ => rejection_mono C V G M i D) (R := 128*q^2) (by positivity) j
  let out (a : TryRow α q m j) := g a.1 a.2.1 a.2.2
  rw [deleteWork,Nat.mul_assoc]
  apply repeat_delete out
  · rintro ⟨i,D,z⟩
    have hs := deletion_bounds hj hu ((card_filter_le G (fun x => D x = 0)).trans hb)
    exact (hg' i D z).bound (fun _ _ => hs.1) (fun _ _ => hs.2)
  · rintro M hM ⟨i,D,z⟩
    change g i D z M ⊆ G ∧ Safe M C V (g i D z M)
    rcases (hspec i D M hM).1 z with he|he
    · rw [he]
      exact ⟨sdiff_subset.trans (filter_subset _ _),report_safe hg i D j z⟩
    · rw [he]
      exact ⟨empty_subset _,safe_empty _ _ _⟩
  · intro M hM
    have error : pr (fun a : TryRow α q m j => out a M ≠ fullReport M C V G a) ≤
        1/(↑(128*q^2 : ℕ) : ℝ) := by
      rw [pr_prod]
      apply avg_le
      intro i
      rw [pr_prod]
      exact avg_le (fun D => (hspec i D M hM).2)
    have he : pr (fun a : TryRow α q m j => enough q G (fullReport M C V G a)) ≤
        pr (fun a : TryRow α q m j => enough q G (out a M)) +
        pr (fun a : TryRow α q m j => out a M ≠ fullReport M C V G a) := by
      apply pr_split
      intro a ha
      by_cases e : out a M = fullReport M C V G a
      · exact Or.inl (e.symm ▸ ha)
      · exact Or.inr e
    have hh := (enough_rate room hd (hf M hM) hl).trans he
    have eq : 1/(64*(q:ℝ)^2) = 2*(1/(↑(128*q^2 : ℕ) : ℝ)) := by push_cast; ring
    linarith only [error,eq,hh]

theorem delete_piece (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (y : Piece α) (hy : ∀ M, K M → PieceOK q m M C V y) :
    Trial K (Deletes q C V y.2) (deleteDepth q*m) (deleteWork q*m^2) (gap q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  rcases y with ⟨_|_,G⟩
  · by_cases h : ∃ M, K M
    · obtain ⟨M,hM⟩ := h
      have hs : G.card ≤ m^2 ∧ Cluster q m M C V G := (hy M hM).2.2
      exact delete_group room hc hd (hy M hM).1 hs.1
        fun M hM => (show G.card ≤ m^2 ∧ Cluster q m M C V G from (hy M hM).2.2).2
    · exact .pure ∅ (fun M hM => (h ⟨M,hM⟩).elim) (gap_pos q).le
  · exact .pure G (fun M hM => ⟨subset_rfl,(hy M hM).2.2,
      Nat.le_mul_of_pos_left _ (by positivity)⟩) (gap_pos q).le

end BatchMI.Efficient
#print axioms BatchMI.Efficient.delete_piece
