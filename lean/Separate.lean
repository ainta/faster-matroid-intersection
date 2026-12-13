import Pattern

/-! # Conditioning a low score on a revealed winner

A deletion event D implies a decision A on a block. Its dependence
on that block factors through A. Further conditioning on D cannot
reduce the probability of the block-local event B given A.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores
open scoped Classical

namespace Product
variable {α S : Type*} [DecidableEq α] [Fintype α] [Fintype S] [Nonempty S]

def localTo (J : Finset α) (A : (α → S) → Prop) :=
  ∀ x y, (∀ i ∈ J, x i = y i) → (A x ↔ A y)

theorem conditional (J : Finset α) (A B D : (α → S) → Prop) {a : ℝ}
    (hA : localTo J A) (hB : localTo J B)
    (hD : ∀ o, D o → A o)
    (hl : ∀ x y, (∀ k, k ∉ J → x k = y k) → A x → D y → D x)
    (h : a*pr A ≤ pr (fun o => A o ∧ B o)) :
    a*pr D ≤ pr (fun o => D o ∧ B o) := by
  let E := fun x : α → S => ∃ y, (∀ k, k ∉ J → x k = y k) ∧ D y
  have he : ∀ x y : α → S, (∀ k, k ∉ J → x k = y k) → (E x ↔ E y) := by
    intro x y eq
    constructor
    · rintro ⟨o,ho,hd⟩; exact ⟨o,fun k hk => (eq k hk).symm.trans (ho k hk),hd⟩
    rintro ⟨o,ho,hd⟩; exact ⟨o,fun k hk => (eq k hk).trans (ho k hk),hd⟩
  have hd : ∀ x, D x ↔ A x ∧ E x := by
    intro x
    exact ⟨fun d => ⟨hD x d,x,fun _ _ => rfl,d⟩,fun ⟨hx,y,hy,dy⟩ => hl x y hy hx dy⟩
  have hdb : ∀ x, D x ∧ B x ↔ (A x ∧ B x) ∧ E x := by
    intro x; rw [hd]; tauto
  rw [pr_congr hd,pr_congr hdb,pr_separated J A E hA he,
    pr_separated J _ E (fun x y hxy => and_congr (hA x y hxy) (hB x y hxy)) he,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pr_nonneg _)

end Product

namespace Rule
variable {α S : Type*} [LinearOrder α] [Fintype α]
variable {R : Rule α} {T : Finset α} {i j : α}
variable (z : α → S → ℝ)

theorem depends {o u : α → S} (hi : o i = u i) (hj : o (R.pair.mate i) = u (R.pair.mate i)) :
    R.decision z i o ↔ R.decision z i u := by
  unfold decision
  split
  · rfl
  simp only [beats,higher,independent_noise,hi,hj]

theorem local_pair {o u : α → S} (hi : o i = u i)
    (hj : o (R.pair.mate i) = u (R.pair.mate i)) :
    i ∈ R.pred z o ↔ i ∈ R.pred z u := by
  rw [mem_pred,mem_pred]
  exact depends z hi hj

theorem isolate (R : Rule α) {o u : α → S}
    (hc : ∀ k, k ∉ ({i,R.pair.mate i} : Finset α) → o k = u k)
    (ho : i ∈ R.pred z o) (hu : i ∈ R.pred z u) :
    R.pred z o = R.pred z u := by
  ext k
  by_cases hk : k = i
  · subst k; exact iff_of_true ho hu
  by_cases hl : k = R.pair.mate i
  · subst k
    exact iff_of_false
      (fun h => ((R.consistent z o).2 i hk).mp ho h)
      (fun h => ((R.consistent z u).2 i hk).mp hu h)
  apply local_pair
  · exact hc _ (by simp [hk,hl])
  have hne : R.pair.mate k ≠ i := fun e => hl
    ((R.pair.inv k).symm.trans (congrArg R.pair.mate e))
  exact hc _ (by simp [hne, show R.pair.mate k ≠ R.pair.mate i from
    fun he => hk (R.pair.twice.injective he)])

theorem isolate_high (R : Rule α) (hT : R.respects T) (hx : i ∈ R.others T)
    {o u : α → S} (hc : ∀ k, k ∉ ({i,R.pair.mate i} : Finset α) → o k = u k)
    (hp : i ∈ R.pred z o) {k : α} (hk : k ∈ R.others T \ R.pred z o) :
    o k = u k := by
  apply hc
  rw [mem_insert,mem_singleton]
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hk
  rintro (h|h)
  · exact hb (h.symm ▸ hp)
  exact (mem_others.mp ha).2 (h.symm ▸ mate_in hT hx)

end Rule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Product.conditional
#print axioms BatchMI.Smooth.Rule.isolate
