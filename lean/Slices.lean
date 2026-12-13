import Prefix
import Simulation

/-!
# Taking a bounded number of elements of a residual basis

A single pass uses only the fixed small basis oracle. It works even
when the residual rank exceeds its size parameter. In that case we
can contract the elements obtained and continue with the same oracle.
-/

namespace BatchMI.Smooth
open Finset

variable {α : Type*} [LinearOrder α] {k l : ℕ}
variable {K : World α → Prop} {i : Bool} {C U : Finset α}

structure Slice (M : Rank α) (C U : Finset α) (k : ℕ) (B : Finset α) : Prop where
  sub : B ⊆ U
  ind : M.Indep (C ∪ B)
  size : B.card ≤ k
  full : B.card < k → M.r (C ∪ B) = M.r (C ∪ U)

theorem Residual.slice {M : Rank α} {A B : Finset α}
    (h : BatchMI.Residual M C U A) (hb : B ⊆ A) (hs : B.card = min A.card k) :
    Slice M C U k B := by
  refine ⟨hb.trans h.sub,h.ind.subset (union_subset_union_right hb),by omega,?_⟩
  intro ht
  have he := eq_of_subset_of_card_le hb (by omega)
  rw [he,h.eq]

theorem ask_slice (hp : 1 ≤ 2^l)
    (hc : ∀ x, K x → (x i).M.Indep C)
    (hd : Disjoint C U) (hu : U.card ≤ 2*k) :
    (basisAccess α k).Solves (2^l)
      (fun x => Slice (x i).M C U k) 1 K := by
  classical
  choose cut hcut hs using
    (fun A : Finset α => exists_subset_card_eq (min_le_left A.card k))
  apply (ask_basis hp hc hd hu).map cut
  exact fun _ _ A h => Residual.slice h (hcut A) (hs A)

theorem merge_slice {M : Rank α} {A B V W Z : Finset α}
    (ha : Slice M C V k A) (hb : Slice M C W k B)
    (hz : Slice M C (A ∪ B) k Z) (hd : Disjoint C (V ∪ W)) :
    Slice M C (V ∪ W) k Z := by
  have hd' := hd.mono_right (union_subset_union ha.sub hb.sub)
  refine ⟨hz.sub.trans (union_subset_union ha.sub hb.sub),hz.ind,hz.size,?_⟩
  intro lt
  have he := hz.full lt
  have ha' := M.mono (union_subset_union_right (s:=C) (subset_union_left (s₁:=A) (s₂:=B)))
  have hb' := M.mono (union_subset_union_right (s:=C) (subset_union_right (s₁:=A) (s₂:=B)))
  rw [← he,hz.ind,ha.ind,card_union_of_disjoint (hd'.mono_right hz.sub),
    card_union_of_disjoint (hd'.mono_right subset_union_left)] at ha'
  rw [← he,hz.ind,hb.ind,card_union_of_disjoint (hd'.mono_right hz.sub),
    card_union_of_disjoint (hd'.mono_right subset_union_right)] at hb'
  exact (residual_merge ⟨ha.sub,ha.ind,ha.full (by omega)⟩
    ⟨hb.sub,hb.ind,hb.full (by omega)⟩ ⟨hz.sub,hz.ind,he⟩).eq

/-- The merge tree never asks a query on more than 2k live elements.
There is no hypothesis on the rank of the whole input. -/
theorem solve_slice (hk : 1 ≤ k) (hc : ∀ x, K x → (x i).M.Indep C)
    (hd : Disjoint C U) (hu : U.card ≤ 2^l) :
    (basisAccess α k).Solves (2^l)
      (fun x => Slice (x i).M C U k) (l+1) K := by
  induction l generalizing U with
  | zero =>
    apply ask_slice (by simp) hc hd
    rw [pow_zero] at hu
    omega
  | succ l ih =>
    obtain ⟨V,W,rfl,hv,hw⟩ := split_two U hu
    obtain ⟨hdv,hdw⟩ := disjoint_union_right.mp hd
    have both := (ih hdv hv).pair (ih hdw hw)
    rw [show 2^l + 2^l = 2^(l+1) by ring] at both
    rw [show l+1+1 = 1+(l+1) by omega]
    apply both.bind
    rintro ⟨A,B⟩
    let J := fun x => K x ∧ Slice (x i).M C V k A ∧ Slice (x i).M C W k B
    by_cases h : ∃ x, J x
    · obtain ⟨x,_,ha,hb⟩ := h
      have hdis := hd.mono_right (union_subset_union ha.sub hb.sub)
      have hsize : (A ∪ B).card ≤ 2*k := (card_union_le _ _).trans
        ((Nat.add_le_add ha.size hb.size).trans_eq (two_mul k).symm)
      apply (ask_slice (K:=J) (l:=l+1) (Nat.one_le_pow _ _ (by decide))
        (fun x hx => hc x hx.1) hdis hsize).map id
      exact fun _ hx _ hz => merge_slice hx.2.1 hx.2.2 hz hd
    exact Access.done ∅ fun x hx => (h ⟨x,hx⟩).elim

variable [Fintype α]

def Extend (M : Rank α) (P C : Finset α) (k : ℕ) (A : Finset α) :=
  A ⊆ P ∧ M.Indep A ∧
    (A.card < C.card + k → M.r P = A.card) ∧ A.card ≤ C.card + k

theorem extend_tree {P : Finset α} (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hs : C ⊆ P) (hc : ∀ x, K x → (x i).M.Indep C) :
    (basisAccess α k).Solves (2^l)
      (fun x => Extend (x i).M P C k) (l+1) K := by
  apply (solve_slice hk hc (disjoint_sdiff (s:=C) (t:=P))
    ((card_le_univ _).trans hn)).map (fun B => C ∪ B)
  intro x _ B h
  refine ⟨union_subset hs (h.sub.trans sdiff_subset),h.ind,?_⟩
  rw [card_union_of_disjoint (disjoint_sdiff.mono_right h.sub)]
  refine ⟨fun lt => ?_,Nat.add_le_add_left h.size _⟩
  have he := h.full (by omega)
  rwa [union_sdiff_of_subset hs,h.ind,card_union_of_disjoint
    (disjoint_sdiff.mono_right h.sub),eq_comm] at he

end BatchMI.Smooth
#print axioms BatchMI.Smooth.solve_slice
#print axioms BatchMI.Smooth.extend_tree
