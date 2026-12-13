import SigmoidSteps

/-!
# Single-coordinate redraws as conditional variances
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset BatchMI.Finite Product
open scoped Classical

variable {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S] [Nonempty S]

omit [DecidableEq α] in
theorem avg_abs_bound {f : S → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |avg f| ≤ b := by
  have hl := avg_mono fun i => (abs_le.mp (h i)).1
  rw [avg_const] at hl
  exact abs_le.mpr ⟨hl,avg_le fun i => (abs_le.mp (h i)).2⟩

theorem expose (i : α) (f : (α → S) → ℝ) :
    avg f = avg (fun o : α → S => avg (fun t => f (Function.update o i t))) := by
  let e := Function.Involutive.toPerm _ (switchAt_inv (A:=S) i)
  have hh := avg_equiv e (fun a : S × (α → S) => f a.2)
  rw [avg_prod,avg_prod] at hh
  simp only [avg_const] at hh
  exact hh.symm.trans (avg_comm fun t (o : α → S) => f (Function.update o i t))

theorem avg_coord (i : α) (f : S → ℝ) : avg (fun o : α → S => f (o i)) = avg f := by
  rw [expose i]
  simp

def condProb (P : (α → S) → Prop) (i : α) (o : α → S) :=
  pr (fun t => P (Function.update o i t))

theorem prob_total (P : (α → S) → Prop) (i : α) :
    pr P = avg (condProb P i) := expose i _

omit [DecidableEq α] in
theorem two_bits (P : S → Prop) :
    (avg fun u => avg fun v => (flag (P u) - flag (P v))^2) / 2 = varBit (pr P) := by
  have eq (u v) : (flag (P u) - flag (P v))^2 =
      flag (P u) + flag (P v) - 2 * (flag (P u) * flag (P v)) := by
    by_cases a : P u <;> by_cases b : P v <;> norm_num [a,b]
  simp only [eq,avg_sub,avg_add,avg_mul,avg_mul',avg_const,varBit,pr]
  ring

theorem redraw_eq (P : (α → S) → Prop) (i : α) :
    Product.cost (fun o => flag (P o)) {i} = avg (fun o => varBit (condProb P i o)) := by
  have patch_eq (o r : α → S) :
      patch {i} o r = Function.update o i (r i) := by
    funext j
    by_cases h : j=i <;> simp [patch,h]
  let F := fun o : α → S =>
    avg fun t => (flag (P o) - flag (P (Function.update o i t)))^2
  have eq (o : α → S) :
      avg (fun r : α → S => (flag (P o) - flag (P (patch {i} o r)))^2) = F o := by
    simp only [patch_eq]
    exact avg_coord i (fun t => (flag (P o)-flag (P (Function.update o i t)))^2)
  rw [Product.cost,avg_prod]
  simp only [eq]
  rw [expose i F,div_eq_mul_inv,← avg_mul']
  apply avg_congr
  intro o
  rw [← div_eq_mul_inv]
  simp only [F,Function.update_idem]
  exact two_bits (fun t => P (Function.update o i t))

theorem redraw_le (P : (α → S) → Prop) (i : α) :
    Product.cost (fun o => flag (P o)) {i} ≤ varBit (pr P) := by
  rw [redraw_eq]
  let p := pr P
  have h (o) : varBit (condProb P i o) ≤
      (1 - 2*p)*condProb P i o + p^2 := by
    unfold varBit
    linarith only [sq_nonneg (condProb P i o - p)]
  apply (avg_mono h).trans
  rw [avg_add,avg_mul,avg_const,← prob_total]
  unfold varBit p
  exact le_of_eq (by ring)

omit [Nonempty S] in
theorem redraw_nn (P : (α → S) → Prop) (i : α) :
    0 ≤ Product.cost (fun o => flag (P o)) {i} :=
  div_nonneg (avg_nonneg fun _ => sq_nonneg _) (by norm_num)

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.redraw_eq
#print axioms BatchMI.Smooth.Logistic.redraw_le
