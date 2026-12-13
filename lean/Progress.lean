import Diagnostics

/-! Assemble the good event of one extraction and prove its safety. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {q m R : ℕ} [NeZero q]
    {M : Rank α} {C V G : Finset α}

abbrev Trials (α : Type*) (q m R : ℕ) := Fin (R^6) → Attempt α q m R
abbrev Samples (α : Type*) (q m R : ℕ) := Diagnostics α q m R × Trials α q m R

def deletions (M : Rank α) (C V G : Finset α) (a : Attempt α q m R) :=
  marked (sees M C V) G a

def Safe (M : Rank α) (C V D : Finset α) : Prop :=
  D ⊆ V ∧ M.r (C ∪ (V \ D)) = M.r (C ∪ V)

theorem delete_sub (a : Attempt α q m R) : deletions M C V G a ⊆ G :=
  filter_subset _ _

theorem delete_safe (M : Rank α) (C : Finset α) (h : G ⊆ V) (a : Attempt α q m R) :
    Safe M C V (deletions M C V G a) := by
  let D := deletions M C V G a
  have hd : D ⊆ V := (delete_sub a).trans h
  refine ⟨hd,?_⟩
  have bound : ∀ x ∈ D, ¬Jump M (C ∪ (V \ D)) x := by
    intro x hx hj
    obtain ⟨_,hx0,e,t,h1,h2⟩ := mem_filter.mp hx
    apply h2
    apply Jump.add _ h1
    apply hj.sub
    apply union_subset_union_right
    intro y hy
    have hp := (mem_erase.mp hy).2
    refine mem_sdiff.mpr ⟨(mem_filter.mp hp).1,?_⟩
    intro hm
    exact outside_row hp (mem_filter.mp hm).2.1
  have hh := flat_union bound
  rw [union_assoc,sdiff_union_of_subset hd] at hh
  exact hh.symm

variable [Fintype α] [NeZero m]

structure Budget (α : Type*) [Fintype α] (q R : ℕ) : Prop where
  floor : 64 ≤ R
  ground : Fintype.card α ≤ R
  masks : 8*q ≤ R
  volume : 2*R^10 < 2^q

theorem group_captured (hc : M.Indep C) (b : Budget α q R)
    (z : Diagnostics α q m R) (he : reliable M C V z)
    (ho : 1/2 ≤ chance q m (bad M C) V (64*m)) :
    Captured q m (bad M C) V (group M C V z) := by
  let G := group M C V z
  let uncovered (x : α) (r : Toss α q m) :=
    x ∈ V ∧ x ∉ G ∧ sees M C V x r
  have hpos : 0 < R := lt_of_lt_of_le (by decide) b.floor
  have one (x : α) : pr (uncovered x) ≤ 1/(16*(R:ℝ)) := by
    by_cases hx : x ∈ V ∧ x ∉ G
    · exact (pr_mono (fun _ h => h.2.2)).trans (he.1 x hx.1 hx.2)
    · have hm (r : Toss α q m) : ¬uncovered x r := fun h => hx ⟨h.1,h.2.1⟩
      simp only [pr,flag_no (hm _),avg_const]
      positivity
  have all := pr_exists (P := uncovered) one
  refine ⟨group_sub z,ho,?_⟩
  intro j hj
  apply le_trans _ (all.trans _)
  · apply pr_mono
    rintro r ⟨hg,hd⟩
    have hsub : arrives j (V \ G) r ⊆ arrives j V r := by
      intro i hi
      simp only [arrives,sample,mem_filter,mem_sdiff] at hi ⊢
      exact ⟨hi.1.1,hi.2⟩
    exact missed hc r hj (bad_mono M C hsub hd) hg
  · field_simp
    exact_mod_cast b.ground

def Ready (M : Rank α) (C V : Finset α) (z : Samples α q m R) : Prop :=
  (∃ i, large M C V (z.1 i)) ∨
  (Captured q m (bad M C) V (group M C V z.1) ∧
   ∃ t, enough q (group M C V z.1) (deletions M C V (group M C V z.1) (z.2 t)))

theorem ready_prob (hc : M.Indep C) (b : Budget α q R) (V : Finset α) :
    pr (fun z : Samples α q m R => ¬Ready M C V z) ≤ 4/(R:ℝ) := by
  classical
  have hp : 0 < R := lt_of_lt_of_le (by decide) b.floor
  by_cases ho : 1/2 ≤ chance q m (bad M C) V (64*m)
  · let fail (z : Samples α q m R) := ∀ t,
        ¬enough q (group M C V z.1) (deletions M C V (group M C V z.1) (z.2 t))
    let ok (z : Diagnostics α q m R) := reliable M C V z
    have h1 : pr (fun z : Samples α q m R => ¬ok z.1) ≤ 2/(R:ℝ) := by
      rw [pr_fst (fun z => ¬ok z)]
      exact diagnostics_ok M C V b.floor b.ground
    have h2 : pr (fun z : Samples α q m R => ok z.1 ∧ fail z) ≤ 1/(R:ℝ) := by
      apply pr_bad_joint ok fail (by positivity)
      intro z hz
      exact missing_marks (sees M C V) (group M C V z)
        (sees_ignore M C V) b.masks b.volume hz.2
    apply le_trans _ ((add_le_add h1 h2).trans _)
    · apply pr_split
      intro z hn
      by_cases h : ok z.1
      · exact .inr ⟨h,fun t ht => hn (.inr ⟨group_captured hc b _ h ho,t,ht⟩)⟩
      · exact .inl h
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · have h : pr (fun z : Samples α q m R => ∀ i, ¬large M C V (z.1 i)) ≤ 1/(R:ℝ) := by
      rw [pr_fst (fun z : Diagnostics α q m R => ∀ i, ¬large M C V (z i))]
      exact no_large M C V b.floor (lt_of_not_ge ho)
    exact (pr_mono (fun _ hn i hi => hn (.inl ⟨i,hi⟩))).trans
      (h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

end BatchMI.Finite

