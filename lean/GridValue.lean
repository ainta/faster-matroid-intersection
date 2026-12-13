import GridLimit

/-! # The objective, the supporting inequality and the noise-scale bound -/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite Scores
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (M : Rank α)

def peak (x : α → ℝ) := score x (chosen M x)

theorem peak_lip (x y : α → ℝ) :
    |peak M x - peak M y| ≤ ∑ i, |x i - y i| := by
  have one (u v : α → ℝ) : peak M u - peak M v ≤ ∑ i, |u i - v i| := by
    apply le_trans (sub_le_sub_left
      (optimum M v (greedy_indep M (order u)) (greedy_size M _)) (peak M u))
    change score u (chosen M u) - score v (chosen M u) ≤ _
    unfold score
    rw [← sum_sub_distrib]
    exact (sum_le_sum fun _ _ => le_abs_self _).trans
      (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  apply abs_sub_le_iff.mpr
  exact ⟨one x y,by simpa only [abs_sub_comm (y _) (x _)] using one y x⟩

def gridValue (N : ℕ) (δ : ℝ) (x : α → ℝ) :=
  value M (Law.uniform _) (disturb N δ) x

theorem grid_avg (N : ℕ) (δ : ℝ) (x : α → ℝ) :
    gridValue M N δ x = avg (fun o => peak M (x + disturb N δ o)) :=
  Law.uniform_mean _

theorem avg_abs_le {S : Type*} [Fintype S] (f : S → ℝ) :
    |avg f| ≤ avg (fun s => |f s|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card S))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem grid_scale (N : ℕ) (δ ε : ℝ) (x : α → ℝ) :
    |gridValue M N δ x - gridValue M N ε x| ≤ 2 * Fintype.card α * |δ-ε| := by
  rw [grid_avg,grid_avg,← avg_sub]
  apply (avg_abs_le _).trans
  apply (avg_mono fun o => peak_lip M (x+disturb N δ o) (x+disturb N ε o)).trans
  have he (i : α) : avg (fun o : α → Draw N =>
      |(x+disturb N δ o) i - (x+disturb N ε o) i|) ≤ |δ-ε| * 2 := by
    simp only [Pi.add_apply,disturb,add_sub_add_left_eq_sub,← sub_mul,abs_mul,avg_mul]
    rw [avg_coord i (fun t : Draw N => |noise t|)]
    exact mul_le_mul_of_nonneg_left (first_moment N) (abs_nonneg _)
  rw [avg_sum]
  apply (sum_le_sum (s:=univ) (fun i _ => he i)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem grid_exact (N : ℕ) (x : α → ℝ) : gridValue M N 0 x = peak M x := by
  have h (o : α → Draw N) : x + disturb N 0 o = x := by ext; simp [disturb]
  simp only [grid_avg,h,avg_const]

def H (δ : ℝ) (x : α → ℝ) := limUnder fine fun N => gridValue M N δ x

theorem to_H (δ : ℝ) (x : α → ℝ) :
    Tendsto (fun N => gridValue M N δ x) fine (𝓝 (H M δ x)) := by
  let a := 2 * (Fintype.card α:ℝ) * |δ|
  apply limit_of_bounds (a:=peak M x-a) (b:=peak M x+a)
  intro N
  have h := grid_scale M N δ 0 x
  rw [grid_exact,sub_zero,abs_le] at h
  unfold a
  constructor <;> linarith

theorem H_scale (δ ε : ℝ) (x : α → ℝ) :
    |H M δ x - H M ε x| ≤ 2 * Fintype.card α * |δ-ε| :=
  le_of_tendsto ((to_H M δ x).sub (to_H M ε x)).abs
    (Eventually.of_forall fun N => grid_scale M N δ ε x)

@[simp] theorem H_zero (x : α → ℝ) : H M 0 x = peak M x := by
  apply tendsto_nhds_unique (to_H M 0 x)
  simpa only [grid_exact] using (tendsto_const_nhds (x:=peak M x) (f:=fine))

theorem H_lip (δ : ℝ) (x y : α → ℝ) :
    |H M δ x - H M δ y| ≤ ∑ i, |x i - y i| := by
  apply le_of_tendsto ((to_H M δ x).sub (to_H M δ y)).abs
  apply Eventually.of_forall
  intro N
  rw [grid_avg,grid_avg,← avg_sub]
  apply avg_abs_bound
  intro o
  simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using
    peak_lip M (x+disturb N δ o) (y+disturb N δ o)

def D (δ : ℝ) (x y : α → ℝ) :=
  H M δ y - H M δ x - ∑ i, (y i-x i)*prob M δ x i

theorem to_loss (δ : ℝ) (x y : α → ℝ) :
    Tendsto (fun N => loss M (Law.uniform _) (disturb N δ) x y) fine (𝓝 (D M δ x y)) := by
  have hz (N : ℕ) (i : α) :
      inclusion M (Law.uniform _) (disturb N δ) x i = mass M N δ x i := Law.uniform_prob _
  simp only [loss,hz]
  exact ((to_H M δ y).sub (to_H M δ x)).sub
    (tendsto_finsetSum _ fun i _ => (to_prob M δ x i).const_mul (y i-x i))

theorem D_nn (δ : ℝ) (x y : α → ℝ) : 0 ≤ D M δ x y :=
  ge_of_tendsto (to_loss M δ x y) (Eventually.of_forall fun _ => Scores.monotone _ _ _ _ _)

theorem prob_coord (δ : ℝ) (x : α → ℝ) (i : α) (a : ℝ) :
    a * prob M δ x i ≤ H M δ (shift x i a) - H M δ x ∧
    H M δ (shift x i a) - H M δ x ≤ a * prob M δ (shift x i a) i := by
  have he (q : α → ℝ) :
      ∑ j, (shift x i a j-x j)*q j = a*q i := by
    rw [sum_eq_single i]
    · simp [shift]
    · intro j _ hj
      simp [shift,hj]
    simp
  have hl := D_nn M δ x (shift x i a)
  have hu := D_nn M δ (shift x i a) x
  unfold D at hl hu
  rw [he] at hl
  simp_rw [← neg_sub (shift x i a _) (x _),neg_mul,sum_neg_distrib,he] at hu
  constructor <;> linarith

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.H_scale
#print axioms BatchMI.Smooth.Logistic.D_nn
