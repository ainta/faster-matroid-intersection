import RunStage

/-!
# Failure probability of an adaptive accelerated stage

Use a union bound for the simultaneous updates. For the recursive
call we average over the current row first. Conditioning on the cost
or on any of the stored future bases is unnecessary.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Filter Logistic BatchMI.Finite
open scoped Classical

variable {S : Type*} [Fintype S] [Nonempty S] {T : ℕ} {r : ℝ}

theorem tail_conditional (P : S → (Fin T → S) → Prop)
    (h : ∀ y, pr (P y) ≤ r) :
    pr (fun x : Fin (T+1) → S => P (x 0) (Fin.tail x)) ≤ r := by
  rw [← pr_equiv (Fin.consEquiv (fun _ => S)),pr_prod]
  apply avg_le
  intro y
  simpa only [show ⇑(Fin.consEquiv (fun _ : Fin (T+1) => S)) =
    (fun p => Fin.cons p.1 p.2) from rfl,Fin.cons_zero,Fin.tail_cons] using h y

theorem head_after_tail (P : (Fin T → S) → S → Prop)
    (h : ∀ y, pr (P y) ≤ r) :
    pr (fun x : Fin (T+1) → S => P (Fin.tail x) (x 0)) ≤ r := by
  rw [← pr_equiv (Fin.consEquiv (fun _ => S)),← pr_equiv (Equiv.prodComm _ _),pr_prod]
  apply avg_le
  intro y
  change pr (fun z => P (Fin.tail (Fin.cons (α:=fun _ : Fin (T+1) => S) z y))
    (Fin.cons (α:=fun _ : Fin (T+1) => S) z y 0)) ≤ r
  simpa only [Fin.cons_zero,Fin.tail_cons] using h y

omit [Nonempty S] in
theorem pr_failure {P Q : S → Prop} {a b : ℝ}
    (hp : pr (fun x => ¬P x) ≤ a) (hq : pr (fun x => ¬Q x) ≤ b) :
    pr (fun x => ¬(P x ∧ Q x)) ≤ a+b := by
  simp only [not_and_or]
  exact (pr_or _ _).trans (add_le_add hp hq)

namespace Stage
variable {α : Type*} [Fintype α] [LinearOrder α] (E : Stage α) (m : Contest α)

def runFailure (n T M L : ℕ) (ε : ℝ) :=
  T*(moveFailure T M L + sampleFailure n M ε)

theorem runFailure_nn (n T M L : ℕ) (ε : ℝ) : 0 ≤ runFailure n T M L ε := by
  unfold runFailure sampleFailure moveFailure; positivity

theorem runFailure_step (n T M L : ℕ) (ε : ℝ) :
    moveFailure (T+1) M L + (sampleFailure n M ε + runFailure n T M L ε) ≤
      runFailure n (T+1) M L ε := by
  have h : moveFailure T M L ≤ moveFailure (T+1) M L := by unfold moveFailure; gcongr; omega
  unfold runFailure
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T)]

theorem run_failure (T M L : ℕ) [NeZero M] {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α ≤ k^2)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (q : State α) (old : α → ℝ) :
    ∀ᶠ N in fine, pr (fun x : Rows α T M N => ¬ E.good m k L ε q old x) ≤
      runFailure (Fintype.card α) T M L ε := by
  induction T generalizing q old with
  | zero =>
    apply Eventually.of_forall
    intro N
    simp [good,pr,runFailure]
  | succ T ih =>
    filter_upwards [E.affordable_tail m q old L (T+1) M hk hn,E.gradient_tail m q M he hu,
      eventually_all.mpr (fun z : Seen α M => ih (E.advance q z) (E.mix q))] with N hc hg hr
    simp only [good]
    apply le_trans _ (runFailure_step _ _ _ _ _)
    apply pr_failure hc
    apply pr_failure
    · rw [pr_eval (0 : Fin (T+1)) (fun row => ¬ E.accurate m q (E.readRow m q row) ε)]
      exact hg
    exact tail_conditional (fun y x =>
      ¬ E.good m k L ε (E.advance q (E.readRow m q y)) (E.mix q) x)
      (fun y => hr (E.readRow m q y))

end Stage
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Stage.run_failure
