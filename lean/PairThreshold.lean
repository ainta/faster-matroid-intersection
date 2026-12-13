import Repair

/-! # Fixed-background pair behavior

The assumption is a family of orders with a common chain of background
prefixes after the two moving labels are removed. Within this family either
the earlier of the two is always selected if exactly one is selected, or
each label is governed by its own threshold in the fixed background.
-/
namespace BatchMI.Smooth
open Finset
variable {α : Type*} [LinearOrder α]

theorem parallel_thresholds (M : Rank α) {S P : Finset α} {i j : α}
    (hi : Jump M S i) (hj : Jump M S j) (hd : ¬Jump M (insert i S) j)
    (hcomp : P ⊆ S ∨ S ⊆ P) : Jump M P i ↔ Jump M P j := by
  rcases hcomp with hs|hs
  · exact iff_of_true (hi.sub hs) (hj.sub hs)
  have h₁ := flat_eq hd
  have h₂ : M.r (insert j (insert i S)) = M.r (insert j S) := by
    have hu := M.unit S i
    have hl := M.mono (insert_subset_insert j (subset_insert i S))
    unfold Jump at hj
    omega
  have h₃ := spanning_union M (subset_insert j (insert i S)) h₁.symm P
  have h₄ := spanning_union M (insert_subset_insert j (subset_insert i S)) h₂.symm P
  rw [insert_union,insert_union,insert_union,union_eq_right.mpr hs] at h₃ h₄
  unfold Jump
  rw [h₃,h₄]

variable [Fintype α]

/-- Both distinguished labels removed from a prefix. -/
def bg (v : α → ℤ) (i j x : α) := (before v x).erase i |>.erase j

theorem bg_symm (v : α → ℤ) (i j x : α) : bg v i j x = bg v j i x := by
  exact erase_right_comm

theorem bg_at (v : α → ℤ) (i j : α) : bg v i j i = (before v i).erase j := by
  simp [bg]

theorem bg_sub (v : α → ℤ) (i j x : α) : bg v i j x ⊆ before v x :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem bg_before {v : α → ℤ} {i j : α} (h : i ∈ before v j) :
    bg v i j i = before v i := by
  have hn : j ∉ before v i := by
    intro he
    have h' : j ∈ before v j := prefix_before v j i h he
    simp at h'
  rw [bg_at,erase_eq_of_notMem hn]

theorem bg_after {v : α → ℤ} {i j : α} (h : i ∈ before v j) :
    before v j = insert i (bg v i j j) := by
  rw [bg_symm,bg_at,insert_erase h]

omit [Fintype α] in
theorem comparable_scores {i j : α} (hne : i ≠ j) (v : α → ℤ) :
    (v i < v j ∨ v i = v j ∧ i < j) ∨ (v j < v i ∨ v j = v i ∧ j < i) := by
  rcases lt_trichotomy (v i) (v j) with hh|hh|hh
  · exact .inl (.inl hh)
  · rcases hne.lt_or_gt with he|he
    · exact .inl (.inr ⟨hh,he⟩)
    exact .inr (.inr ⟨hh.symm,he⟩)
  exact .inr (.inl hh)

theorem member_jump (M : Rank α) (v : α → ℤ) (i : α) :
    i ∈ greedy M v ↔ Jump M (before v i) i := mem_greedy

theorem earlier_kept (M : Rank α) {v : α → ℤ} {i j : α} (h : i ∈ before v j)
    (he : Jump M (bg v i j i) i ↔ Jump M (bg v i j i) j)
    (hj : j ∈ greedy M v) : i ∈ greedy M v := by
  rw [bg_before h] at he
  rw [member_jump] at hj ⊢
  exact he.mpr (hj.sub (prefix_before v j i h))

theorem independent_kept (M : Rank α) (v : α → ℤ) {i j : α}
    {P : Finset α} (hp : ¬(Jump M P i ↔ Jump M P j))
    (hc : P ⊆ bg v i j i ∨ bg v i j i ⊆ P) :
    i ∈ greedy M v ↔ Jump M (bg v i j i) i := by
  rw [member_jump]
  refine ⟨fun h => h.sub (bg_sub _ _ _ _),fun h => ?_⟩
  by_cases hj : j ∈ before v i
  · have he := bg_after hj
    rw [bg_symm] at he
    rw [he]
    by_contra hn
    apply hp
    have hs : Jump M (bg v i j i) j := by
      by_contra h0
      apply hn
      unfold Jump at *
      rw [insert_comm,flat_eq h0]
      exact lt_of_lt_of_le h (M.mono (subset_insert j _))
    exact (parallel_thresholds M hs h hn hc).symm
  · rwa [bg_at,erase_eq_of_notMem hj] at h

/-- The family may contain all orders obtained by changing just i,j.
Then all sets in hchain are prefixes of the one remaining order. -/
theorem pair_dichotomy {Ω : Type*} (M : Rank α) (v : Ω → α → ℤ)
    {i j : α}
    (hchain : ∀ s t x y, bg (v s) i j x ⊆ bg (v t) i j y ∨
      bg (v t) i j y ⊆ bg (v s) i j x) :
    (∀ s, (i ∈ before (v s) j → j ∈ greedy M (v s) → i ∈ greedy M (v s)) ∧
          (j ∈ before (v s) i → i ∈ greedy M (v s) → j ∈ greedy M (v s))) ∨
    (∀ s, (i ∈ greedy M (v s) ↔ Jump M (bg (v s) i j i) i) ∧
          (j ∈ greedy M (v s) ↔ Jump M (bg (v s) i j j) j)) := by
  by_cases he : ∀ s x, Jump M (bg (v s) i j x) i ↔ Jump M (bg (v s) i j x) j
  · left
    intro s
    refine ⟨fun h => earlier_kept M h (he s i),fun h => earlier_kept M h ?_⟩
    rw [bg_symm]
    exact (he s j).symm
  right
  obtain ⟨t,hx⟩ := not_forall.mp he
  obtain ⟨x,ht⟩ := not_forall.mp hx
  intro s
  refine ⟨independent_kept M _ (i := i) (j := j) ht (hchain t s x i),?_⟩
  rw [bg_symm]
  apply independent_kept M _ (i := j) (j := i) (P := bg (v t) i j x) (fun h => ht h.symm)
  rw [bg_symm (v s)]
  exact hchain t s x j

end BatchMI.Smooth

#print axioms BatchMI.Smooth.pair_dichotomy

