import SparseOracle
import MathlibBridge

/-!
# Exact parallel matroid intersection as a decision-tree reduction

The three stages are an unrestricted basis layer for initialization, a
bounded number of small basis layers, and a bounded number of ordinary
yes/no independence layers. This file does not assume an independence
round bound for the basis primitive. That bound is supplied in the paper.
-/
namespace BatchMI
open Finset

variable {α : Type*} [LinearOrder α]

abbrev IQuery (α : Type*) := Bool × Finset α

def independenceAccess (α : Type*) [LinearOrder α] :
    Access (World α) (IQuery α) Prop where
  legal _ _ := True
  reply x q := (x q.1).M.Indep q.2

def SameGraph (S : Finset α) (a x : World α) :=
  ∀ (i : Bool) (T : Finset α) (e : α), (T = S ∨ ∃ v, T = S.erase v) →
    (Jump (a i).M T e ↔ Jump (x i).M T e)

theorem SameGraph.symm {S : Finset α} {a x : World α} (h : SameGraph S a x) :
    SameGraph S x a := fun i T e ht => (h i T e ht).symm

theorem SameGraph.walk {S V : Finset α} {a x : World α} {j : ℕ} {e : α}
    (h : SameGraph S a x)
    (hw : Walk (a false).M (a true).M S j e V) :
    Walk (x false).M (x true).M S j e V := by
  induction hw with
  | start hj => exact Walk.start ((h false _ _ (.inl rfl)).mp hj)
  | @step _ _ v _ _ _ hv hy h₁ h₂ ih =>
    exact Walk.step ih hv hy ((h true _ _ (.inr ⟨v,rfl⟩)).mp h₁)
      ((h false _ _ (.inr ⟨v,rfl⟩)).mp h₂)

theorem SameGraph.reach {S : Finset α} {a x : World α} {j : ℕ}
    (h : SameGraph S a x) (hr : ReachesSink (a false).M (a true).M S j) :
    ReachesSink (x false).M (x true).M S j := by
  obtain ⟨e,V,hw,hj⟩ := hr
  exact ⟨e,V,h.walk hw,(h true _ _ (.inl rfl)).mp hj⟩

theorem jump_iff {M : Rank α} {T : Finset α} {e : α} (hi : M.Indep T) :
    Jump M T e ↔ e ∉ T ∧ M.Indep (insert e T) := by
  refine ⟨fun h => ⟨h.out,h.add hi⟩,?_⟩
  rintro ⟨ho,he⟩
  unfold Jump
  rw [hi,he,card_insert_of_notMem ho]
  omega

variable [Fintype α]
def exchangeBatch (S : Finset α) : Finset (IQuery α) :=
  let U := insert S (univ.image (fun e => S.erase e))
  (univ ×ˢ (U ×ˢ univ)).image (fun p : Bool × Finset α × α => (p.1,insert p.2.2 p.2.1))

theorem exchange_card (S : Finset α) :
    (exchangeBatch S).card ≤ 2*((Fintype.card α+1)*Fintype.card α) := by
  let U := insert S (univ.image (fun e => S.erase e))
  have hu : U.card ≤ Fintype.card α+1 := by
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (card_le_univ _)) _
  apply card_image_le.trans
  simp only [card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)

theorem exchange_mem (S T : Finset α) (i : Bool) (e : α)
    (ht : T = S ∨ ∃ v, T = S.erase v) : (i,insert e T) ∈ exchangeBatch S := by
  refine mem_image.mpr ⟨(i,T,e),?_,rfl⟩
  simp only [mem_product,mem_univ,true_and,and_true,mem_insert,mem_image]
  exact ht.imp_right fun ⟨v,h⟩ => ⟨v,h.symm⟩

theorem exchange_graph {S : Finset α} {a x : World α} {g : ℕ}
    (ha : Near g a S) (hx : Near g x S)
    (he : ∀ q ∈ exchangeBatch S, (independenceAccess α).reply x q =
      (independenceAccess α).reply a q) : SameGraph S a x := by
  intro i T e ht
  have hs : T ⊆ S := by
    rcases ht with rfl|⟨v,rfl⟩
    · exact subset_rfl
    · exact erase_subset _ _
  have ia : (a i).M.Indep S := by
    cases i
    · exact ha.1
    · exact ha.2.1
  have ix : (x i).M.Indep S := by
    cases i
    · exact hx.1
    · exact hx.2.1
  have heq : (x i).M.Indep (insert e T) = (a i).M.Indep (insert e T) :=
    he _ (exchange_mem S T i e ht)
  rw [jump_iff (ia.subset hs),jump_iff (ix.subset hs),heq]

/-- Each graph can be built in one batch of ordinary independence queries.
The choice of shortest path works for every input with the same replies. -/
theorem finish_tree {S : Finset α} {K : World α → Prop} {g : ℕ}
    (hn : ∀ x, K x → Near g x S) :
    (independenceAccess α).Solves (2*((Fintype.card α+1)*Fintype.card α))
      (Near 0) (g+1) K := by
  classical
  induction g generalizing S K with
  | zero => exact Access.done S hn
  | succ g ih =>
    refine ⟨exchangeBatch S,exchange_card S,fun _ _ _ _ => trivial,?_⟩
    intro a ha
    let K' := (independenceAccess α).after K (exchangeBatch S) a
    have hgraph : ∀ x, K' x → SameGraph S a x :=
      fun x hx => exchange_graph (hn a ha) (hn x hx.1) hx.2
    by_cases hex : ∃ j, ReachesSink (a false).M (a true).M S j
    · obtain ⟨y,V,hw,hj⟩ := Nat.find_spec hex
      apply ih (S := insert y V)
      intro x hx
      obtain ⟨h1,h2,hgap⟩ := hn x hx.1
      have hs := hgraph x hx
      obtain ⟨hm,hk,hc⟩ := shortest_augment h1 h2 (hs.walk hw)
        ((hs true S y (.inl rfl)).mp hj) (fun i hi hr => Nat.find_min hex hi (hs.symm.reach hr))
      refine ⟨hm,hk,?_⟩
      intro J hj hk
      have := hgap J hj hk
      omega
    · apply Access.done S
      intro x hx
      obtain ⟨h1,h2,_⟩ := hn x hx.1
      refine ⟨h1,h2,?_⟩
      intro J hj hk
      exact no_path_optimal h1 h2
        (fun i hi => hex ⟨i,(hgraph x hx).symm.reach hi⟩) hj hk

/-- A staged reduction, with all widths (calls per batch) and depths
(number of batches) explicit. A basis query of parameter k exposes at
most 2k elements after the specified independent contraction.
Outputs survive arbitrary choices by the two fixed basis selectors. -/
def ParallelReduction (α : Type*) [LinearOrder α] [Fintype α] (m l : ℕ) : Prop :=
  let n := Fintype.card α
  ((basisAccess α n).Solves (4*n) (bothGoal (fun _ => 0)) 1 (fun _ => True)) ∧
  (∀ AB, (basisAccess α (m^3)).Solves (4*n*2^l) (Near (2*m^3))
    (2*m^2*(l+1)) (fun x => bothGoal (fun _ => 0) x AB)) ∧
  (∀ S, (independenceAccess α).Solves (2*((n+1)*n)) (Near 0) (2*m^3+1)
    (fun x => Near (2*m^3) x S))

theorem parallel_reduction {m l : ℕ} (hm : 0 < m) (hn : Fintype.card α ≤ m^4)
    (hl : Fintype.card α ≤ 2^l) : ParallelReduction α m l := by
  exact ⟨init_pair _,fun AB => auction_tree (AB := AB) (p := fun _ => 0) (t := 0)
    hm hn hl (2*m^2) (fun _ h => h) (fun _ _ => Run.start) (by simp),
    fun S => finish_tree (S := S) (fun _ h => h)⟩

/-- Every pair of Mathlib matroids has admissible devices, and any final
output certified for those devices is an optimum in the Mathlib sense. -/
theorem exact_reduction_mathlib (M N : Matroid α) {m l : ℕ} (hm : 0 < m)
    (hn : Fintype.card α ≤ m^4) (hl : Fintype.card α ≤ 2^l) :
    ParallelReduction α m l ∧
    (∃ x : World α, (x false).M = toRank M ∧ (x true).M = toRank N) ∧
    ∀ (x : World α) (S : Finset α), (x false).M = toRank M → (x true).M = toRank N →
      Near 0 x S → M.Indep (S : Set α) ∧ N.Indep (S : Set α) ∧
        (∀ J : Finset α, M.Indep (J : Set α) → N.Indep (J : Set α) → J.card ≤ S.card) := by
  refine ⟨parallel_reduction hm hn hl,?_,?_⟩
  · obtain ⟨A,ha⟩ := device_exists (toRank M)
    obtain ⟨B,hb⟩ := device_exists (toRank N)
    exact ⟨fun i => if i then B else A,ha,hb⟩
  · intro x S h1 h2 h
    unfold Near at h
    rw [h1,h2] at h
    exact ⟨(toRank_iff M S).mp h.1,(toRank_iff N S).mp h.2.1,fun J hj hk =>
        h.2.2 J ((toRank_iff M J).mpr hj) ((toRank_iff N J).mpr hk)⟩

end BatchMI

#print axioms BatchMI.finish_tree
#print axioms BatchMI.parallel_reduction
#print axioms BatchMI.exact_reduction_mathlib
