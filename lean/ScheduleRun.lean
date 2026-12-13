import PhaseBounds

/-!
# Composing all the stages

In an array of j+1 seeds the tail runs the first j stages. The head
is fresh for the last stage. The set of possible centers after any
fixed number of stages is finite independently of grid resolution.
-/
noncomputable section
namespace BatchMI.Smooth.Schedule
open Finset Filter Logistic Split Stage BatchMI.Finite
open scoped Classical

variable (P : Schedule) {α : Type*} [Fintype α] [LinearOrder α]

abbrev Stack (α : Type*) (j N : ℕ) := Fin j → Rows α P.T P.M N

variable (w : α → ℝ) (m : Contest α) {N j l p : ℕ}

def solve : {j : ℕ} → P.Stack α j N → α → ℝ
  | 0, _ => 0
  | j+1, x => (P.phase w (solve (Fin.tail x)) j).result m (x 0)

def work : {j : ℕ} → P.Stack α j N → ℕ
  | 0, _ => 0
  | j+1, x => work (Fin.tail x) +
      (P.phase w (P.solve w m (Fin.tail x)) j).time m P.k (x 0)

def valid : {j : ℕ} → P.Stack α j N → Prop
  | 0, _ => True
  | j+1, x => valid (Fin.tail x) ∧
      (P.phase w (P.solve w m (Fin.tail x)) j).valid m P.k P.L P.ε (x 0)

def centers : ℕ → Set (α → ℝ)
  | 0 => {0}
  | j+1 => ⋃ a ∈ centers j, Prod.fst '' (P.phase w a j).outcomes P.M P.T (P.phase w a j).start

omit [LinearOrder α] in
theorem finite_centers (j : ℕ) : (P.centers w j).Finite := by
  induction j with
  | zero => exact Set.finite_singleton _
  | succ j ih =>
    rw [centers]
    exact ih.biUnion fun a _ => ((P.phase w a j).outcomes_finite _ _ _).image _

theorem solve_mem (x : P.Stack α j N) : P.solve w m x ∈ P.centers w j := by
  induction j with
  | zero => exact rfl
  | succ j ih =>
    rw [centers,solve]
    exact Set.mem_iUnion₂.mpr ⟨_,ih (Fin.tail x),_,
      (P.phase w _ j).run_mem m _ (x 0),rfl⟩

theorem run_bounds (hf : P.Fits (Fintype.card α)) (hm : Shared m) (hw : Cube w)
    (hj : j ≤ P.J+1) (x : P.Stack α j N) (hv : P.valid w m x) :
    P.Close w m (P.solve w m x) j ∧ P.work w m x ≤ j * P.perStage (Fintype.card α) := by
  induction j with
  | zero => simp [solve,work,Close,center,error]
  | succ j ih =>
    rw [valid] at hv
    obtain ⟨ha,hc⟩ := ih (by omega) (Fin.tail x) hv.1
    rw [solve,work,Nat.succ_mul]
    exact ⟨P.next_close w _ j m hf hm hw (by omega) ha _ hv.2,
      Nat.add_le_add hc (P.phase_time w _ j m hf hm hw (by omega) ha _ hv.2)⟩

theorem can_solve {K : World α → Prop} (x : P.Stack α j N) (hk : 1 ≤ P.k)
    (hn : Fintype.card α ≤ 2^l) (hp : P.width (Fintype.card α) l ≤ p) :
    Can P.k l p K (fun a => P.solve w (input a) x) (fun a => P.work w (input a) x) := by
  induction j with
  | zero => exact Can.pure 0 (fun _ _ => by rw [solve])
  | succ j ih =>
    have hw : batchWidth (Fintype.card α) (2 * (P.T*P.M)) l ≤ p :=
      (batchWidth_mono (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_succ P.T)))).trans hp
    simp only [solve,work]
    exact (ih (Fin.tail x)).bind
      (fun a b => (P.phase w a j).result (input b) (x 0))
      (fun a b => (P.phase w a j).time (input b) P.k (x 0))
      (fun a => (P.phase w a j).can_stage (x 0) hk hn hw)

theorem solve_failure (hf : P.Fits (Fintype.card α)) (j : ℕ) :
    ∀ᶠ N in fine, pr (fun x : P.Stack α j N => ¬ P.valid w m x) ≤
      j * runFailure (Fintype.card α) P.T P.M P.L P.ε := by
  let : NeZero P.M := ⟨Nat.ne_of_gt hf.rows⟩
  induction j with
  | zero =>
    apply Eventually.of_forall
    intro N
    simp [valid,pr]
  | succ j ih =>
    have hh := (P.finite_centers w j).eventually_all.mpr fun a _ =>
      (P.phase w a j).run_failure m P.T P.M P.L hf.pass hf.concentration
        hf.tolerance (by linarith [hf.small]) (P.phase w a j).start a
    filter_upwards [ih,hh] with N hN hall
    rw [Nat.cast_succ,add_mul,one_mul]
    simp only [valid]
    apply pr_failure
    · exact tail_conditional (fun (_ : Rows α P.T P.M N) y => ¬ P.valid w m y)
        (fun _ => hN)
    exact head_after_tail (fun y z =>
      ¬ (P.phase w (P.solve w m y) j).valid m P.k P.L P.ε z)
      (fun y => hall _ (P.solve_mem w m y))

end BatchMI.Smooth.Schedule
#print axioms BatchMI.Smooth.Schedule.solve_failure
#print axioms BatchMI.Smooth.Schedule.can_solve
