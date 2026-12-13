import MoveBudget

/-!
# A finite accelerated stage

Rows are consumed in order. The state transition reads only the
current row. The separately defined pass count can inspect the sizes
of all updates, but has no effect on the trajectory.
-/
noncomputable section
namespace BatchMI.Smooth.Stage
open Finset Filter Logistic BatchMI.Finite
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (E : Stage α) (m : Contest α)
variable {M N T : ℕ} (k L : ℕ) (ε : ℝ)

def run : {T : ℕ} → State α → Rows α T M N → State α
  | 0, q, _ => q
  | _+1, q, x => run (E.advance q (E.readRow m q (x 0))) (Fin.tail x)

def effort : {T : ℕ} → State α → (α → ℝ) → Rows α T M N → ℕ
  | 0, _, _, _ => 0
  | _+1, q, old, x => passes k (E.largest m q old x) +
      effort (E.advance q (E.readRow m q (x 0))) (E.mix q) (Fin.tail x)

def good : {T : ℕ} → State α → (α → ℝ) → Rows α T M N → Prop
  | 0, _, _, _ => True
  | _+1, q, old, x => E.affordable m q old k L x ∧
      E.accurate m q (E.readRow m q (x 0)) ε ∧
      good (E.advance q (E.readRow m q (x 0))) (E.mix q) (Fin.tail x)

def result (x : Rows α T M N) := (E.run m E.start x).1
def time (x : Rows α T M N) :=
  passes k (Fintype.card α) + E.effort m k E.start E.a x
def valid (x : Rows α T M N) := E.good m k L ε E.start E.a x

/-- All possible final states, with no dependence on the quantile grid. -/
def outcomes (M : ℕ) : ℕ → State α → Set (State α)
  | 0, q => {q}
  | T+1, q => ⋃ z : Seen α M, outcomes M T (E.advance q z)

omit [LinearOrder α] in
theorem outcomes_finite (M T : ℕ) (q : State α) : (E.outcomes M T q).Finite := by
  induction T generalizing q with
  | zero => exact Set.finite_singleton _
  | succ T ih =>
    rw [outcomes]
    exact Set.finite_iUnion fun _ => ih _

theorem run_mem (q : State α) (x : Rows α T M N) :
    E.run m q x ∈ E.outcomes M T q := by
  induction T generalizing q with
  | zero => exact rfl
  | succ T ih =>
    rw [run,outcomes]
    exact Set.mem_iUnion.mpr ⟨_,ih _ _⟩

def varianceBound (n : ℕ) (ε : ℝ) := (n:ℝ)*ε^2

theorem run_bounds (q : State α) (old : α → ℝ) (x : Rows α T M N)
    (hx : E.good m k L ε q old x) :
    let z := varianceBound (Fintype.card α) ε
    E.pot m (E.run m q x) ≤ (1-E.t/2)^T * E.pot m q + (1-(1-E.t/2)^T)*(4*z/E.t^2) ∧
    (k:ℝ)^2*E.effort m k q old x ≤ T*base k L +
      E.coeff * (E.credit m q old + T*(3*((2/E.t)*z))) := by
  intro z
  have ht := E.ht
  induction T generalizing q old with
  | zero =>
    simp only [run,effort,pow_zero,one_mul,Nat.cast_zero,zero_mul,mul_zero,zero_add,add_zero,sub_self]
    exact ⟨le_rfl,mul_nonneg E.coeff_nn (E.credit_pos _ _ _)⟩
  | succ T ih =>
    rw [good] at hx
    let y := E.readRow m q (x 0)
    let q' := E.advance q y
    have he : E.pot m q' ≤ (1-E.t/2)*E.pot m q + (2/E.t)*z ∧
        E.cost m q old + E.credit m q' (E.mix q) ≤ E.credit m q old + 3*((2/E.t)*z) :=
      E.progress m q (E.gradient q y) hx.2.1 old
    obtain ⟨hp,hc⟩ := ih q' (E.mix q) (Fin.tail x) hx.2.2
    rw [run,effort]
    constructor
    · apply hp.trans
      have hr : 0 ≤ 1-E.t/2 := by linarith [E.ht']
      have hw : (2/E.t)*z = E.t/2*(4*z/E.t^2) := by field_simp; ring
      apply (add_le_add (mul_le_mul_of_nonneg_left he.1 (pow_nonneg hr T)) le_rfl).trans_eq
      rw [pow_succ _ T,hw]
      ring
    rw [Nat.cast_add,mul_add,Nat.cast_succ]
    have ha := hx.1
    unfold affordable at ha
    apply (add_le_add ha hc).trans
    linarith only [mul_le_mul_of_nonneg_left he.2 E.coeff_nn]

end BatchMI.Smooth.Stage
#print axioms BatchMI.Smooth.Stage.run_bounds
