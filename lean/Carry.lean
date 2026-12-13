import Progress
import Compose

/-! A phase either contracts a substantial independent set or removes
safely deletable elements from the disjoint groups it encounters. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α}
    {C V G D J : Finset α} {q u : ℕ}

theorem combine_delete (hg : G ⊆ V) (hd : D ⊆ G) (h : Safe M C V D)
    (hj : Safe M C (V \ G) J) : Safe M C V (D ∪ J) := by
  refine ⟨union_subset h.1 (hj.1.trans sdiff_subset),?_⟩
  have he := spanning_union M (union_subset_union_right sdiff_subset) hj.2 (G \ D)
  have h1 : ((V \ G) \ J) ∪ (G \ D) = V \ (D ∪ J) := by
    ext e
    have hG : e ∈ G → e ∈ V := @hg e
    have hD : e ∈ D → e ∈ G := @hd e
    have hJ : e ∈ J → e ∉ G := fun h => (mem_sdiff.mp (hj.1 h)).2
    simp only [mem_union,mem_sdiff]
    grind
  have h2 : (V \ G) ∪ (G \ D) = V \ D := by
    ext e
    have hG : e ∈ G → e ∈ V := @hg e
    have hD : e ∈ D → e ∈ G := @hd e
    simp only [mem_union,mem_sdiff]
    grind
  rw [union_assoc,h1,union_assoc,h2] at he
  exact he.trans h.2

abbrev Action (α : Type*) := Finset α ⊕ Finset α

def Phase (q u : ℕ) (M : Rank α) (C V : Finset α) : Action α → Prop
  | .inl I => I ⊆ V ∧ M.Indep (C ∪ I) ∧ u ≤ 4 * I.card
  | .inr D => Safe M C V D ∧ 2 * V.card ≤ u + 128*q^2*D.card

def carry (D : Finset α) : Action α → Action α
  | .inl I => .inl I
  | .inr J => .inr (D ∪ J)

theorem carry_phase (hg : G ⊆ V) (hd : D ⊆ G) (h : Safe M C V D)
    (he : enough q G D) (y : Action α) (hy : Phase q u M C (V \ G) y) :
    Phase q u M C V (carry D y) := by
  rcases y with I|J
  · exact ⟨hy.1.trans sdiff_subset,hy.2⟩
  refine ⟨combine_delete hg hd h hy.1,?_⟩
  have hj : Disjoint D J := by
    apply disjoint_left.mpr
    intro e hd' hj'
    exact (mem_sdiff.mp (hy.1.1 hj')).2 (hd hd')
  rw [card_union_of_disjoint hj,Nat.mul_add,← card_sdiff_add_card_eq_card hg]
  have l : 2*G.card ≤ 128*q^2*D.card :=
    (Nat.mul_le_mul_left 2 he).trans_eq (by ring)
  have hJ := hy.2
  omega

end BatchMI.Finite

