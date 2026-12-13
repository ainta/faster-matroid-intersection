import Dense
import Mean

/-!
# Parallel rank access

One query returns the natural rank of one tagged subset. A prescribed
greedy basis needs exactly one simultaneous layer of prefix queries.
Use a fixed such greedy choice to implement any basis decision tree.
-/

namespace BatchMI
open Finset

variable {α : Type*} [LinearOrder α]

def rankAccess (α : Type*) [LinearOrder α] : Access (World α) (IQuery α) ℕ where
  legal _ _ := True
  reply x q := (x q.1).M.r q.2

namespace Smooth
variable [Fintype α]

def priority (C U : Finset α) (a : α) : ℤ :=
  if a ∈ C then 0 else if a ∈ U then 1 else 2

theorem priority_contract (C U : Finset α) : IsPrefix (priority C U) C := by
  intro i hi j hj
  by_contra hn
  by_cases h : j ∈ U <;> simp [priority,hi,hn,h] at hj

theorem priority_union (C U : Finset α) : IsPrefix (priority C U) (C ∪ U) := by
  intro i hi j hj
  by_contra hn
  simp only [mem_union,not_or] at hn
  rcases mem_union.mp hi with ha|ha
  · simp [priority,ha,hn.1,hn.2] at hj
  by_cases hb : i ∈ C <;> simp [priority,ha,hb,hn.1,hn.2] at hj

def standard (M : Rank α) : Device α where
  M := M
  pick C U := greedy M (priority C U) ∩ U
  spec C U hi _ := by
    let G := greedy M (priority C U)
    have hC : G ∩ C = C := eq_of_subset_of_card_le inter_subset_right
      (hi.symm.trans (greedy_prefix M _ _ (priority_contract C U)).2).le
    obtain ⟨ha,hb⟩ := greedy_prefix M _ _ (priority_union C U)
    have he : C ∪ (G ∩ U) = G ∩ (C ∪ U) := by rw [inter_union_distrib_left,hC]
    refine ⟨inter_subset_right,?_,?_⟩
    · rw [he]
      exact ha
    rw [he,ha,hb]

def standardize (x : World α) : World α := fun i => standard (x i).M

theorem ranks_determine {x y : World α} {i : Bool} {w : α → ℤ}
    (h : ∀ e : α, (x i).M.r (before w e) = (y i).M.r (before w e) ∧
      (x i).M.r (insert e (before w e)) = (y i).M.r (insert e (before w e))) :
    greedy (x i).M w = greedy (y i).M w := by
  ext e
  simp [mem_greedy,(h e).1,(h e).2]

def prefixes (q : BasisQuery α) : Finset (IQuery α) :=
  let w := priority q.2.1 q.2.2
  (univ : Finset (α × Bool)).image fun z =>
    (q.1, if z.2 then insert z.1 (before w z.1) else before w z.1)

theorem prefixes_card (q : BasisQuery α) : (prefixes q).card ≤ Fintype.card α * 2 :=
  card_image_le.trans (by simp)

theorem prefixes_determine {x y : World α} (q : BasisQuery α)
    (h : ∀ r ∈ prefixes q, (rankAccess α).reply x r = (rankAccess α).reply y r) :
    readPick (standardize x) q = readPick (standardize y) q := by
  apply congrArg (fun G => G ∩ q.2.2)
    (ranks_determine (x:=x) (y:=y) (i:=q.1) (w:=priority q.2.1 q.2.2) _)
  intro e
  exact ⟨h _ (mem_image_of_mem _ (mem_univ (e,false))),
    h _ (mem_image_of_mem _ (mem_univ (e,true)))⟩

/-- All basis calls of one parallel layer are changed to a single rank
layer. The tie rules are consistent over the whole tree. -/
theorem rank_simulation {β : Type*} {p d k : ℕ}
    {T : World α → β → Prop} {K : World α → Prop}
    (h : (basisAccess α k).Solves p T d K) :
    (rankAccess α).Solves (p * (Fintype.card α * 2))
      (fun x => T (standardize x)) d (fun x => K (standardize x)) := by
  induction d generalizing K with
  | zero =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun x hx => hb _ hx⟩
  | succ d ih =>
    obtain ⟨F,hf,_,ht⟩ := h
    refine ⟨F.biUnion prefixes,?_,fun _ _ _ _ => trivial,?_⟩
    · exact (card_biUnion_le_card_mul F prefixes _ (fun q _ => prefixes_card q)).trans
        (Nat.mul_le_mul_right _ hf)
    intro a ha
    apply (ih (ht (standardize a) ha)).restrict
    intro x hx
    exact ⟨hx.1,fun q hq => prefixes_determine q (fun r hr =>
      hx.2 r (mem_biUnion.mpr ⟨q,hq,hr⟩))⟩

end Smooth
end BatchMI
#print axioms BatchMI.Smooth.rank_simulation
