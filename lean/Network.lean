import Repair
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Bounds on one column of a regularized inverse Laplacian

All computations are finite sums. The equations define the column, so this
file does not depend on any choice of a matrix inversion algorithm. -/

noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

structure Network (α : Type*) where
  w : α → α → ℝ
  sym : ∀ x y, w x y = w y x
  pos : ∀ x y, 0 ≤ w x y

namespace Network
variable {α : Type*} [Fintype α] (A : Network α)

def lap (u : α → ℝ) (i : α) : ℝ := ∑ j, A.w i j * (u i - u j)
def degree (i : α) : ℝ := ∑ j, A.w i j

theorem lap_neg (u : α → ℝ) (i : α) :
    A.lap (fun j => -u j) i = -A.lap u i := by
  unfold lap
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem lap_total (u : α → ℝ) : ∑ i, A.lap u i = 0 := by
  have h : ∑ i, A.lap u i = -∑ i, A.lap u i := by
    unfold lap
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [A.sym j i]
    ring
  linarith

theorem green_identity (u f : α → ℝ) :
    ∑ i, ∑ j, A.w i j * (u i - u j) * (f i - f j) =
      2*∑ i, f i * A.lap u i := by
  have h : ∑ i, ∑ j, A.w i j * (u i - u j) * f j = -∑ i, f i * A.lap u i := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [lap,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [A.sym j i]
    ring
  simp only [mul_sub (A.w _ _ * (_ - _)),sum_sub_distrib]
  rw [h]
  have h' : ∑ i, ∑ j, A.w i j * (u i - u j) * f i = ∑ i, f i * A.lap u i := by
    simp only [lap,mul_sum,mul_comm]
  rw [h']
  ring

theorem cut (u f : α → ℝ) :
    ∑ i, f i * A.lap u i =
    ∑ i, ∑ j, A.w i j * (u i - u j) * (f i * (1 - f j)) := by
  have h : ∑ i, ∑ j, A.w i j * (u i - u j) * (f i * f j) = 0 := by
    let C := fun i j => A.w i j * (u i - u j) * (f i * f j)
    have h' : ∑ i, ∑ j, C i j = -∑ i, ∑ j, C i j := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      unfold C
      rw [A.sym j i]
      ring
    change ∑ i, ∑ j, C i j = 0
    linarith
  simp only [mul_sub (f _) 1, mul_one, mul_sub (A.w _ _ * (_ - _)), sum_sub_distrib]
  rw [h,sub_zero]
  apply sum_congr rfl
  intro i _
  simp only [lap,mul_sum,mul_comm]

/-- If every upper level cut carries at most one unit of total flow,
the net outflow on any subnetwork at a single vertex is at most one. -/
theorem subflow_upper (B : Network α) (hw : ∀ i j, B.w i j ≤ A.w i j)
    (u : α → ℝ) (h : ∀ f : α → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
                     ∑ i, f i * A.lap u i ≤ 1) (x : α) :
    B.lap u x ≤ 1 := by
  let f := fun i => flag (u x ≤ u i)
  have hc := h f (fun i => flag_nonneg _) (fun i => flag_le _)
  rw [A.cut u f] at hc
  let g := fun i j => A.w i j * (u i - u j) * (f i * (1-f j))
  have hn : ∀ i j, 0 ≤ g i j := by
    intro i j
    by_cases hi : u x ≤ u i
    · by_cases hj : u x ≤ u j
      · simp [g,f,hj]
      have hz := mul_nonneg (A.pos i j) (sub_nonneg.mpr ((lt_of_not_ge hj).le.trans hi))
      simpa [g,f,hi,hj] using hz
    simp [g,f,hi]
  have he : B.lap u x ≤ ∑ j, g x j := by
    apply sum_le_sum
    intro j _
    by_cases hj : u x ≤ u j
    · simpa [g,f,hj] using mul_nonpos_of_nonneg_of_nonpos (B.pos x j) (sub_nonpos.mpr hj)
    simpa [g,f,hj] using mul_le_mul_of_nonneg_right (hw x j) (sub_nonneg.mpr (lt_of_not_ge hj).le)
  exact he.trans ((single_le_sum (f := fun i => ∑ j, g i j)
    (fun i _ => sum_nonneg (fun j _ => hn i j)) (mem_univ x)).trans hc)

def Column (τ : ℝ) (i : α) (u : α → ℝ) :=
  ∀ j, A.lap u j + τ*u j = flag (i = j)

theorem column_nn {τ : ℝ} (ht : 0 < τ) {i : α} {u : α → ℝ} (h : A.Column τ i u) :
    ∀ j, 0 ≤ u j := by
  obtain ⟨x,hx,hmin⟩ := univ.exists_min_image u ⟨i,mem_univ i⟩
  have hl : A.lap u x ≤ 0 := sum_nonpos (fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (A.pos x j) (sub_nonpos.mpr (hmin j hj)))
  have hp : 0 ≤ τ*u x := by linarith [h x,flag_nonneg (i=x)]
  exact fun j => (nonneg_of_mul_nonneg_right hp ht).trans (hmin j (mem_univ j))

theorem eval_column {τ : ℝ} {i : α} {u : α → ℝ} (h : A.Column τ i u) (f : α → ℝ) :
    (∑ j, f j * A.lap u j) + ∑ j, f j * (τ*u j) = f i := by
  rw [← sum_add_distrib]
  have ht : ∀ j, f j * A.lap u j + f j * (τ*u j) = if i=j then f j else 0 := by
    intro j
    rw [← mul_add,h j]
    by_cases he : i = j <;> simp [he]
  exact (sum_congr rfl fun j _ => ht j).trans (Fintype.sum_ite_eq i f)

theorem column_total {τ : ℝ} {i : α} {u : α → ℝ} (h : A.Column τ i u) :
    ∑ j, τ*u j = 1 := by simpa [A.lap_total] using A.eval_column h (fun _ => 1)

theorem column_entry (B : Network α) (hw : ∀ i j, B.w i j ≤ A.w i j)
    {τ : ℝ} (ht : 0 < τ) {i : α} {u : α → ℝ} (h : A.Column τ i u) (j : α) :
    |B.lap u j| ≤ 1 := by
  have hn := A.column_nn ht h
  rw [abs_le]
  constructor
  · suffices hh : B.lap (fun x => -u x) j ≤ 1 by rwa [B.lap_neg,neg_le] at hh
    apply A.subflow_upper B hw
    intro f hf hf'
    have hc : ∑ k, f k * (τ*u k) ≤ 1 := by
      rw [← A.column_total h]
      exact sum_le_sum (fun k _ => mul_le_of_le_one_left (mul_nonneg ht.le (hn k)) (hf' k))
    simp only [A.lap_neg,mul_neg,sum_neg_distrib]
    linarith [A.eval_column h f,hf i]
  apply A.subflow_upper B hw
  intro f hf hf'
  have hc : 0 ≤ ∑ k, f k * (τ*u k) :=
    sum_nonneg (fun k _ => mul_nonneg (hf k) (mul_nonneg ht.le (hn k)))
  linarith [A.eval_column h f,hf' i]

end Network
end BatchMI.Smooth

