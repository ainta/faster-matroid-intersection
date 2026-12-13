import NoiseGraph

/-!
# Smoothness from the degree bound

In the normalization used here the degree is at most a quarter.
The upper bound we need on the Bregman divergence follows by two
ordinary mean value theorems along the chord between the scores.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset

variable {α : Type*} [Fintype α]

theorem Network.energy_upper (A : Network α) (h : ∀ i, A.degree i ≤ 1/4)
    (v : α → ℝ) : A.energy v ≤ Momentum.sq v / 2 := by
  have h₁ :
      ∑ i, ∑ j, A.w i j * (v i-v j)^2 ≤
      ∑ i, ∑ j, (A.w i j * (2*(v i)^2) + A.w i j * (2*(v j)^2)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v i+v j)]) (A.pos i j)
  have h₂ :
      ∑ i, ∑ j, A.w i j * (2*(v j)^2) = ∑ i, ∑ j, A.w i j * (2*(v i)^2) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [A.sym j i]
  simp only [sum_add_distrib,h₂] at h₁
  apply div_le_div_of_nonneg_right (h₁.trans _) (by norm_num)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  have hh : (∑ j, A.w i j) * (v i)^2 ≤ (1/4) * (v i)^2 :=
    mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  linarith

namespace Logistic
variable [LinearOrder α] (M : Rank α) {δ : ℝ}

def line (x v : α → ℝ) (t : ℝ) (i : α) := x i + t * v i

omit [Fintype α] [LinearOrder α] in
@[simp] theorem line_zero (x v : α → ℝ) : line x v 0 = x := by
  ext; simp [line]

omit [Fintype α] [LinearOrder α] in
theorem line_one (x y : α → ℝ) : line x (y-x) 1 = y := by
  ext; simp [line]

omit [Fintype α] [LinearOrder α] in
theorem line_velocity (x v : α → ℝ) (t : ℝ) : Velocity (line x v) v t := by
  intro i
  simpa only [line,one_mul] using ((hasDerivAt_id' t).mul_const (v i)).const_add (x i)

theorem D_upper (hd : 0 < δ) (x y : α → ℝ) :
    D M δ x y ≤ (Momentum.sq (y-x)/2)/δ := by
  let v := y-x
  obtain ⟨s,hs,he⟩ := segment (fun t => H_path M hd (line_velocity x v t)) 0 1
  obtain ⟨t,_,ht⟩ := segment (fun u => weighted_path M hd (line_velocity x v u)) 0 s
  simp only [sub_zero,abs_one] at hs he ht
  simp only [line_zero,v,line_one,mul_one] at he ht
  let hg := graph M hd (line x v t)
  have hu := hg.energy_upper (graph_quarter M hd _) v
  have hx : D M δ x y = hg.energy v / δ * s := by
    unfold D
    rw [he,← ht]
    simp only [Pi.sub_apply,mul_comm]
  rw [hx]
  exact (mul_le_of_le_one_right (div_nonneg (hg.energy_nonneg v) hd.le)
    ((le_abs_self _).trans hs)).trans (div_le_div_of_nonneg_right hu hd.le)

theorem prob_lip (hd : 0 < δ) (x y : α → ℝ) {r : ℝ}
    (hr : ∀ j, |y j-x j| ≤ r) (i : α) :
    |prob M δ y i - prob M δ x i| ≤ r/δ := by
  let v := y-x
  obtain ⟨s,_,he⟩ := segment (fun t => prob_path M hd (line_velocity x v t) i) 0 1
  simp only [line_zero,v,line_one,sub_zero,mul_one] at he
  let A := graph M hd (line x v s)
  have ha : |A.lap v i| ≤ r := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, A.w i j * (r+r) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (A.pos _ _)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hr i) (hr j)))
          (A.pos _ _)
      _ = A.degree i * (r+r) := by rw [← sum_mul]; rfl
      _ ≤ r := by
        have hr' := (abs_nonneg _).trans (hr i)
        have hh : A.degree i ≤ 1/4 := graph_quarter M hd _ i
        nlinarith
  rw [he,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right ha hd.le

end Logistic
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Logistic.D_upper
#print axioms BatchMI.Smooth.Logistic.prob_lip
