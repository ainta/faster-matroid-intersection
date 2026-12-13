import DecisionTree

/-!
# Finite-seed probability and adaptive composition

A bounded trial is a uniform finite choice of a decision tree. For each input
at most a specified fraction of the seeds may be outside the success event.
We use natural-number counts only. The events occur in the specifications.
The trees still have to use a common query batch on their entire good domain.
A separate lemma below extends such partial trees to all input histories when
the underlying oracle is always legal.
-/

namespace BatchMI
open Finset
universe u v w z z'

open scoped Classical in
noncomputable def penalty (D : ℕ) (P : Prop) : ℕ := if P then 0 else D

@[simp] theorem penalty_yes {D : ℕ} {P : Prop} (h : P) : penalty D P = 0 :=
  if_pos h

theorem penalty_no {D : ℕ} {P : Prop} (h : ¬P) : penalty D P = D :=
  if_neg h

theorem union_count {ι : Type*} [Fintype ι] {D s : ℕ}
    {G : ι → Fin s → Prop} (h : ∀ i, ∑ z, penalty D (G i z) ≤ s) :
    ∑ z, penalty D (∀ i, G i z) ≤ Fintype.card ι * s := by
  classical
  calc
    _ ≤ ∑ z, ∑ i, penalty D (G i z) := by
      apply sum_le_sum
      intro z _
      by_cases ha : ∀ i, G i z
      · simp [ha]
      obtain ⟨i,hi⟩ := not_forall.mp ha
      rw [penalty_no ha]
      apply le_trans (penalty_no (D := D) hi).symm.le
      exact single_le_sum (f := fun j => penalty D (G j z)) (fun j _ => Nat.zero_le _)
        (mem_univ i)
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun i _ => h i)).trans (by simp)

namespace Access
variable {Ω : Type u} {Q : Type v} {A : Type w} {β : Type z} {γ : Type z'}
variable (O : Access Ω Q A)

/-- Select a uniform seed in Fin s. For every input in K the probability
of being outside the corresponding success event is at most error / D,
for positive s and D. There is no need to observe the event in the tree. -/
def Trial (D s error width depth : ℕ) (R : Ω → β → Prop) (K : Ω → Prop) : Prop :=
  ∃ G : Fin s → Ω → Prop,
    (∀ x, K x → ∑ i, penalty D (G i x) ≤ error * s) ∧
    ∀ i, O.Solves width R depth (fun x => K x ∧ G i x)

variable {O} {D a b s t p q d e : ℕ} {K : Ω → Prop}
    {S : Ω → γ → Prop} {R : Ω → β → Prop}

theorem Trial.weaken (h : O.Trial D s a p d R K)
    (hp : p ≤ q) (hd : d ≤ e) : O.Trial D s a q e R K := by
  obtain ⟨G,hg,hr⟩ := h
  exact ⟨G,hg,fun i => (hr i).mono (fun _ h => h) hp hd⟩

theorem Trial.finish (h : O.Trial D s a p d R K)
    (g : ∀ y, O.Solves p S e (fun x => K x ∧ R x y)) :
    O.Trial D s a p (e+d) S K := by
  obtain ⟨G,hg,hr⟩ := h
  refine ⟨G,hg,fun i => (hr i).bind ?_⟩
  intro y
  exact (g y).restrict (fun x h => ⟨h.1.1,h.2⟩)

/-- The second tree may depend on the first reply. Its seed is fresh.
The multiplication of the numbers of seeds is only a counting device. -/
theorem trial_chain
    (G : Fin s → Ω → Prop) (out : Fin s → Ω → β) (next : β → Ω → Prop)
    (hg : ∀ x, K x → ∑ i, penalty D (G i x) ≤ a * s)
    (ho : ∀ i, O.Solves p (fun x y => y = out i x) d (fun x => K x ∧ G i x))
    (hn : ∀ i x, K x → G i x → next (out i x) x)
    (hr : ∀ y, O.Trial D t b p e S (next y)) :
    O.Trial D (s*t) (a+b) p (e+d) S K := by
  classical
  unfold Trial at hr
  choose F hf ht using hr
  let E : Fin s × Fin t ≃ Fin (s*t) := Fintype.equivFinOfCardEq (by simp)
  let good (i : Fin s) (j : Fin t) (x : Ω) := G i x ∧ F (out i x) j x
  refine ⟨fun w x => good (E.symm w).1 (E.symm w).2 x,?_,?_⟩
  · intro x hx
    rw [← E.sum_comp,Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    calc
      _ ≤ ∑ i, (penalty D (G i x) * t + b*t) := by
        apply sum_le_sum
        intro i _
        by_cases gi : G i x
        · simpa [good,gi] using hf (out i x) x (hn i x hx gi)
        · simp [good,gi,penalty,Nat.mul_comm t D]
      _ ≤ _ := by
        rw [sum_add_distrib]
        have hs : ∀ U : Finset (Fin s), ∑ i ∈ U, penalty D (G i x) * t =
            (∑ i ∈ U, penalty D (G i x)) * t := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp
          | insert i U hi ih => simp only [sum_insert hi,ih,Nat.add_mul]
        rw [hs]
        simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        calc
          _ ≤ (a*s)*t + s*(b*t) := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hg x hx)) _
          _ = _ := by ring
  · intro w
    let i := (E.symm w).1
    let j := (E.symm w).2
    have first := (ho i).restrict (K' := fun x => K x ∧ good i j x)
      (fun x hx => ⟨hx.1,hx.2.1⟩)
    apply first.bind
    intro y
    apply (ht y j).restrict
    intro x hx
    obtain ⟨⟨hk,gi,fi⟩,rfl⟩ := hx
    exact ⟨hn i x hk gi,fi⟩

/-- Unique intermediate results allow two independently randomized
stages to be composed without inspecting the first success event. -/
theorem Trial.chain (h : O.Trial D s a p d R K) (f : Ω → β)
    (uniq : ∀ x y, R x y ↔ y = f x)
    (g : ∀ y, O.Trial D t b p e S (fun x => K x ∧ R x y)) :
    O.Trial D (s*t) (a+b) p (e+d) S K := by
  obtain ⟨G,hg,ht⟩ := h
  refine trial_chain G (fun _ => f) _ hg ?_ ?_ g
  · intro i
    exact (ht i).map id (fun x _ y hy => (uniq x y).mp hy)
  · exact fun _ x hx _ => ⟨hx,(uniq x _).mpr rfl⟩

/-- Totalize a partial tree. With an always-legal oracle, histories outside
the promised domain can take any continuation until verification. -/
theorem Solves.extend [Nonempty β] (h : O.Solves p R d K)
    (hl : ∀ x q, O.legal x q) :
    O.Solves p (fun x y => K x → R x y) d (fun _ => True) := by
  classical
  induction d generalizing K with
  | zero =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun x _ => hb x⟩
  | succ d ih =>
    obtain ⟨F,hF,_,ht⟩ := h
    refine ⟨F,hF,fun x _ q _ => hl x q,?_⟩
    intro a _
    by_cases ex : ∃ x, O.after K F a x
    · obtain ⟨x,hx⟩ := ex
      have sol := (ih (ht x hx.1)).restrict
        (K' := O.after (fun _ => True) F a) (fun _ _ => trivial)
      apply sol.map id
      intro y hy b hb hk
      exact hb ⟨hk,fun q hq => (hy.2 q hq).trans (hx.2 q hq).symm⟩
    · exact done (Classical.arbitrary β) (fun x hx hk =>
        (ex ⟨x, hk, hx.2⟩).elim)

end Access
end BatchMI
#print axioms BatchMI.Access.trial_chain
#print axioms BatchMI.Access.Solves.extend
