import Response

/-! # Trace bound including all warm-start corrections

The price derivative is fed the previous stage's derivative as its
moving center. These theorems are algebraic. The only analytic input to
the trace estimate in the paper is the first-order equation and the
one-dimensional integral of the diagonal derivative.
-/
noncomputable section
namespace BatchMI.Smooth.Network
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (A B : Network α)

def energy (u : α → ℝ) := (∑ i, ∑ j, A.w i j * (u i - u j)^2) / 2

theorem energy_eq (u : α → ℝ) : A.energy u = ∑ j, u j * A.lap u j := by
  have h := A.green_identity u u
  simp only [mul_assoc,← pow_two] at h
  unfold energy
  linarith

theorem energy_nonneg (u : α → ℝ) : 0 ≤ A.energy u :=
  div_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
    mul_nonneg (A.pos i j) (sq_nonneg _)))) (by norm_num)

theorem reg_adjoint (τ : ℝ) (u v : α → ℝ) :
    (∑ i, u i * A.reg τ v i) = ∑ i, v i * A.reg τ u i := by
  simp only [reg_apply,mul_add,sum_add_distrib]
  rw [A.adjoint u v]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem price_energy {τ : ℝ} (ht : 0 < τ) (j : α) :
    let p := A.price B ht j
    let y := fun i => unit j i - p i
    A.energy y + B.energy p + τ*∑ i, (p i)^2 = A.lap y j := by
  intro p y
  have hi (i : α) : A.lap y i = B.lap p i + τ*p i := by
    unfold y
    rw [lap_sub]
    unfold p
    linarith [A.price_eq B ht j i]
  rw [energy_eq,energy_eq,← eval_unit j (A.lap y),mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hi]
  change (unit j i - p i) * _ + _ + _ = _
  ring

theorem correct_entry {τ : ℝ} (ht : 0 < τ) (j : α) (v : α → ℝ) :
    A.lap (fun i => unit j i - A.price B ht j i) j =
    A.lap (fun i => unit j i - A.response B ht j v i) j +
      ∑ i, A.price B ht j i * (τ*v i) := by
  let K := A.plus B
  let u := K.solve ht (fun i => τ*v i)
  have h : (∑ i, A.price B ht j i * (τ*v i)) = A.lap u j := by
    have ha := K.reg_adjoint τ (A.price B ht j) u
    have hb : K.reg τ u = fun i => τ*v i := K.solve_eq ht _
    have hc : K.reg τ (A.price B ht j) = A.lap (unit j) := K.solve_eq ht _
    rw [hb,hc] at ha
    exact ha.trans ((A.adjoint u (unit j)).trans (eval_unit _ _))
  have hm : (fun i => unit j i - A.response B ht j v i) =
      fun i => (unit j i - A.price B ht j i) - u i := by
    funext i
    rw [response_split,Pi.add_apply]
    change _ - (_ + u i) = _
    ring
  rw [h,hm, A.lap_sub (fun i => unit j i - A.price B ht j i) u j]
  ring

theorem correction_row {τ m : ℝ} (ht : 0 < τ) (hm : 0 ≤ m)
    (hd : ∀ i, (A.plus B).degree i ≤ 1)
    (v : α → α → ℝ) (hv : ∀ j i, |v j i| ≤ m) (i : α) :
    ∑ j, A.price B ht j i * (τ*v j i) ≤
    m*Real.sqrt (8*τ*Real.log (Fintype.card α + 1)) := by
  let d := ∑ j, |A.price B ht j i|
  have hn : 0 ≤ d := sum_nonneg fun _ _ => abs_nonneg _
  have hx : τ*d ≤ Real.sqrt (8*τ*Real.log (Fintype.card α + 1)) := by
    rw [Real.le_sqrt (mul_nonneg ht.le hn)
      (mul_nonneg (by positivity) (Real.log_nonneg (by simp)))]
    have hp : τ*d^2 ≤ 8*Real.log (Fintype.card α + 1) := A.price_row B ht hd i
    nlinarith [mul_le_mul_of_nonneg_left hp ht.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx hm)
  unfold d
  simp only [mul_sum]
  apply sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos ht]
  calc
    _ ≤ |A.price B ht j i| * (τ*m) := by gcongr; exact hv j i
    _ = _ := by ring

def tangent {τ : ℝ} (ht : 0 < τ) (j i : α) := unit j i - A.price B ht j i

def deriv {τ : ℝ} (ht : 0 < τ) (v : α → α → ℝ) (j : α) :=
  A.lap (fun i => unit j i - A.response B ht j (v j) i) j

theorem trace_energy {τ m : ℝ} (ht : 0 < τ) (hm : 0 ≤ m)
    (hd : ∀ i, (A.plus B).degree i ≤ 1)
    (v : α → α → ℝ) (hv : ∀ j i, |v j i| ≤ m) :
    (∑ j, (A.energy (A.tangent B ht j) + B.energy (A.price B ht j))) ≤
    (∑ j, A.deriv B ht v j) +
    Fintype.card α * (m*Real.sqrt (8*τ*Real.log (Fintype.card α + 1))) := by
  have h : (∑ j, ∑ i, A.price B ht j i * (τ*v j i)) ≤
      Fintype.card α * (m*Real.sqrt (8*τ*Real.log (Fintype.card α + 1))) := by
    rw [sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => A.correction_row B ht hm hd v hv i)
  apply le_trans _ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have he : A.energy (A.tangent B ht j) + B.energy (A.price B ht j) +
      τ*∑ i, (A.price B ht j i)^2 = A.lap (A.tangent B ht j) j :=
    A.price_energy B ht j
  have hh : A.lap (A.tangent B ht j) j = A.deriv B ht v j +
      ∑ i, A.price B ht j i * (τ*v j i) := A.correct_entry B ht j (v j)
  rw [← hh,← he]
  exact le_add_of_nonneg_right (mul_nonneg ht.le (sum_nonneg fun _ _ => sq_nonneg _))

/-- The zero initial center is followed by t price updates.
The two matrix indices are the column and the row, in that order. -/
def carry (A B : ℕ → Network α) {τ : ℝ} (ht : 0 < τ) : ℕ → α → α → ℝ
  | 0 => fun _ _ => 0
  | t+1 => fun j => (A t).response (B t) ht j (carry A B ht t j)

theorem carry_le (A B : ℕ → Network α) {τ : ℝ} (ht : 0 < τ) (t : ℕ) :
    ∀ j i, |carry A B ht t j i| ≤ t := by
  induction t with
  | zero => simp [carry]
  | succ t ih =>
    intro j i
    rw [carry,Nat.cast_succ,add_comm]
    exact (A t).response_max (B t) ht j (ih j) i

theorem multiscale_trace (A B : ℕ → Network α) {τ : ℝ} (ht : 0 < τ) (m : ℕ)
    (hd : ∀ i, ((A m).plus (B m)).degree i ≤ 1) :
    (∑ j, ((A m).energy ((A m).tangent (B m) ht j) +
           (B m).energy ((A m).price (B m) ht j))) ≤
    (∑ j, (A m).deriv (B m) ht (carry A B ht m) j) +
    Fintype.card α * (m*Real.sqrt (8*τ*Real.log (Fintype.card α + 1))) :=
  (A m).trace_energy (B m) ht (by positivity) hd _ (carry_le A B ht m)

end BatchMI.Smooth.Network

#print axioms BatchMI.Smooth.Network.multiscale_trace

