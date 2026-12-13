import Green
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Solving the price sensitivity equations and controlling their entries -/
noncomputable section
namespace BatchMI.Smooth.Network
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (A B : Network α)

theorem lap_add (u v : α → ℝ) (i : α) :
    A.lap (fun j => u j + v j) i = A.lap u i + A.lap v i := by
  unfold lap
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem lap_sub (u v : α → ℝ) (i : α) :
    A.lap (fun j => u j - v j) i = A.lap u i - A.lap v i := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem lap_smul (t : ℝ) (u : α → ℝ) (i : α) :
    A.lap (fun j => t*u j) i = t*A.lap u i := by
  unfold lap
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem adjoint (u v : α → ℝ) :
    ∑ i, u i * A.lap v i = ∑ i, v i * A.lap u i := by
  have h : (∑ i, ∑ j, A.w i j * (u i-u j) * (v i-v j)) =
      ∑ i, ∑ j, A.w i j * (v i-v j) * (u i-u j) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [A.green_identity, A.green_identity] at h
  linarith

def plus : Network α where
  w i j := A.w i j + B.w i j
  sym i j := by rw [A.sym i j, B.sym i j]
  pos i j := add_nonneg (A.pos _ _) (B.pos _ _)

theorem lap_plus (u : α → ℝ) (i : α) :
    (A.plus B).lap u i = A.lap u i + B.lap u i := by
  simp only [plus,lap,add_mul,sum_add_distrib]

omit [Fintype α] in
theorem sub_plus (i j : α) : A.w i j ≤ (A.plus B).w i j :=
  le_add_of_nonneg_right (B.pos i j)

def reg (τ : ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun u i := A.lap u i + τ*u i
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    have h : A.lap (u+v) i = A.lap u i + A.lap v i := A.lap_add u v i
    rw [h]
    ring
  map_smul' t u := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    have h : A.lap (t • u) i = t*A.lap u i := A.lap_smul t u i
    rw [h]
    ring

theorem reg_apply (τ : ℝ) (u : α → ℝ) (i : α) :
    A.reg τ u i = A.lap u i + τ*u i := rfl

theorem reg_nonneg {u : α → ℝ} {τ : ℝ} (ht : 0 < τ) (hu : ∀ i, 0 ≤ A.reg τ u i) :
    ∀ i, 0 ≤ u i := by
  intro i
  obtain ⟨x,hx,hmin⟩ := univ.exists_min_image u ⟨i,mem_univ i⟩
  have hl : A.lap u x ≤ 0 := sum_nonpos (fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (A.pos x j) (sub_nonpos.mpr (hmin j hj)))
  have hp : 0 ≤ τ*u x := by linarith [hu x, A.reg_apply τ u x]
  exact (nonneg_of_mul_nonneg_right hp ht).trans (hmin i (mem_univ i))

theorem reg_inj {τ : ℝ} (ht : 0 < τ) : Function.Injective (A.reg τ) := by
  intro u v h
  have h1 : ∀ i, 0 ≤ A.reg τ (u-v) i := by rw [map_sub,h,sub_self]; simp
  have h2 : ∀ i, 0 ≤ A.reg τ (v-u) i := by rw [map_sub,h,sub_self]; simp
  funext i
  exact le_antisymm (sub_nonneg.mp (A.reg_nonneg ht h2 i)) (sub_nonneg.mp (A.reg_nonneg ht h1 i))

theorem solve_exists {τ : ℝ} (ht : 0 < τ) (b : α → ℝ) : ∃ z, A.reg τ z = b :=
  LinearMap.surjective_of_injective (A.reg_inj ht) b

def solve {τ : ℝ} (ht : 0 < τ) (b : α → ℝ) : α → ℝ :=
  Classical.choose (A.solve_exists ht b)

theorem solve_eq {τ : ℝ} (ht : 0 < τ) (b : α → ℝ) :
    A.reg τ (A.solve ht b) = b := Classical.choose_spec (A.solve_exists ht b)

def unit (i j : α) := flag (i=j)

def column {τ : ℝ} (ht : 0 < τ) (i : α) : α → ℝ := A.solve ht (unit i)

theorem column_eq {τ : ℝ} (ht : 0 < τ) (i : α) :
    A.Column τ i (A.column ht i) := fun j => congrFun (A.solve_eq ht (unit i)) j

theorem column_solve {τ : ℝ} (ht : 0 < τ) (i : α) (b : α → ℝ) :
    A.solve ht b i = ∑ j, b j * A.column ht i j := by
  let z := A.solve ht b
  change z i = _
  have h := A.eval_column (A.column_eq ht i) z
  rw [← h,A.adjoint z]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have q : A.lap z j + τ*z j = b j := congrFun (A.solve_eq ht b) j
  rw [← q]
  ring

theorem eval_unit (i : α) (b : α → ℝ) : ∑ j, unit i j * b j = b i := by
  have he (j) : unit i j * b j = if i=j then b j else 0 := by
    by_cases h : i=j <;> simp [h,unit]
  exact (sum_congr rfl fun j _ => he j).trans (Fintype.sum_ite_eq _ _)

/-- The jth column of the response, without the varying center. -/
def price {τ : ℝ} (ht : 0 < τ) (j : α) :=
  (A.plus B).solve ht (A.lap (unit j))

theorem price_eq {τ : ℝ} (ht : 0 < τ) (j k : α) :
    A.lap (A.price B ht j) k + B.lap (A.price B ht j) k + τ*A.price B ht j k =
    A.lap (unit j) k := by
  rw [← lap_plus]
  exact congrFun ((A.plus B).solve_eq ht (A.lap (unit j))) k

theorem price_entry {τ : ℝ} (ht : 0 < τ) (j i : α) :
    A.price B ht j i = A.lap ((A.plus B).column ht i) j := by
  rw [price,column_solve]
  let v := (A.plus B).column ht i
  have h : ∑ k, A.lap (unit j) k * v k = ∑ k, v k * A.lap (unit j) k :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  exact h.trans ((A.adjoint v (unit j)).trans (eval_unit _ _))

theorem price_max {τ : ℝ} (ht : 0 < τ) (j i : α) :
    |A.price B ht j i| ≤ 1 := by
  rw [price_entry]
  exact (A.plus B).column_entry A (A.sub_plus B) ht ((A.plus B).column_eq ht i) j

theorem price_row {τ : ℝ} (ht : 0 < τ) (hd : ∀ i, (A.plus B).degree i ≤ 1) (i : α) :
    τ * (∑ j, |A.price B ht j i|)^2 ≤ 8*Real.log (Fintype.card α + 1) := by
  simp only [price_entry]
  exact (A.plus B).column_row A (A.sub_plus B) hd ht ((A.plus B).column_eq ht i)

/-- Effect of a moving center on one price column. -/
def response {τ : ℝ} (ht : 0 < τ) (j : α) (v : α → ℝ) :=
  (A.plus B).solve ht (fun i => A.lap (unit j) i + τ*v i)

theorem response_split {τ : ℝ} (ht : 0 < τ) (j : α) (v : α → ℝ) :
    A.response B ht j v = A.price B ht j + (A.plus B).solve ht (fun i => τ * v i) := by
  apply (A.plus B).reg_inj ht
  rw [response,price,map_add,solve_eq,solve_eq,solve_eq]
  rfl

theorem response_max {τ : ℝ} (ht : 0 < τ) (j : α) {v : α → ℝ}
    {m : ℝ} (hm : ∀ i, |v i| ≤ m) (i : α) :
    |A.response B ht j v i| ≤ 1 + m := by
  let K := A.plus B
  let z := K.column ht i
  have hp : ∀ x, 0 ≤ z x := K.column_nn ht (K.column_eq ht i)
  have ht' : ∑ x, τ*z x = 1 := K.column_total (K.column_eq ht i)
  rw [A.response_split, Pi.add_apply]
  apply (abs_add_le _ _).trans
  apply add_le_add (A.price_max B ht j i)
  rw [column_solve]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, (τ*z x)*m := by
      apply sum_le_sum
      intro x _
      change |τ*v x*z x| ≤ _
      rw [mul_right_comm,abs_mul,abs_of_nonneg (mul_nonneg ht.le (hp _))]
      exact mul_le_mul_of_nonneg_left (hm x) (mul_nonneg ht.le (hp _))
    _ = m := by rw [← sum_mul,ht',one_mul]

end BatchMI.Smooth.Network
#print axioms BatchMI.Smooth.Network.response_max
#print axioms BatchMI.Smooth.Network.price_row

