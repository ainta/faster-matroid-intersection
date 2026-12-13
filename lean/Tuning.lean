import SmoothTrial
import Numerics

/-!
# Explicit parameters for the common-basis trial

For a power of two U = 2^l, the cutoff is 256 l. The sample count
is polynomial in U. Taking a large sample count lets us control
all marginal estimates, without a stochastic optimization argument.
-/
noncomputable section
namespace BatchMI.Smooth.Tuning
open Split Real BatchMI.Finite
open scoped Classical

def plan (J k L U : ℕ) : Schedule where
  J := J
  T := 2^J*L
  M := U^32
  L := L
  k := k
  ε := 1/(U:ℝ)^10
  ρ := 1/(U:ℝ)^4

structure Room (n J L U : ℕ) : Prop where
  large : 65536 ≤ U
  ground : n ≤ U
  stages : J+1 ≤ U
  height : 2^J ≤ U
  cutoff : 2 ≤ L
  short : L ≤ U
  tail : exp (-(L:ℝ)/4) ≤ 1/(U:ℝ)^64

variable {n J L U k l : ℕ}

theorem room (hl : 16 ≤ l) (hn : n ≤ 2^l) (hJ : J ≤ l) : Room n J (256*l) (2^l) := by
  have h := rows_bound hl
  refine ⟨base_two hl,hn,by omega,Nat.pow_le_pow_right (by decide) hJ,by omega,h,?_⟩
  push_cast
  rw [show -(256*(l:ℝ))/4 = -(((l:ℝ)*1)*(64:ℕ)) by push_cast; ring,exp_neg,one_div]
  apply inv_anti₀ (by positivity)
  rw [mul_comm (_ * (1:ℝ)),exp_nat_mul,exp_nat_mul]
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  gcongr

namespace Room
variable (R : Room n J L U)
include R

theorem big : (65536:ℝ) ≤ U := by exact_mod_cast R.large
theorem one : (1:ℝ) ≤ U := by linarith [R.big]
theorem pos : (0:ℝ) < U := zero_lt_one.trans_le R.one
theorem bound (a : ℕ) (ha : 1 ≤ a) : (U:ℝ) ≤ (U:ℝ)^a :=
  le_self_pow₀ R.one (Nat.ne_of_gt ha)

theorem n_le : (n:ℝ) ≤ U := by exact_mod_cast R.ground
theorem j_le : (J:ℝ)+1 ≤ U := by exact_mod_cast R.stages
theorem l_le : (L:ℝ) ≤ U := by exact_mod_cast R.short
theorem iterations : ((2^J*L:ℕ):ℝ) ≤ (U:ℝ)^2 := by
  rw [Nat.cast_mul,pow_two]
  exact mul_le_mul (by exact_mod_cast R.height) R.l_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem scale_lb : 1/(U:ℝ) ≤ scale J := by
  unfold scale
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast R.height)

theorem t_lb : 1/(2*(U:ℝ)) ≤ (plan J k L U).t := by
  change _ ≤ scale J/2
  rw [mul_comm (2:ℝ),← div_div]
  exact div_le_div_of_nonneg_right R.scale_lb (by norm_num)

theorem convergence :
    (1-(plan J k L U).t/2)^(plan J k L U).T ≤ 1/(U:ℝ)^64 := by
  let P := plan J k L U
  have he : (P.T:ℝ)*(-(P.t/2)) = -(L:ℝ)/4 := by
    simp only [P,Schedule.t,plan,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  apply le_trans _ R.tail
  rw [← he,exp_nat_mul]
  exact pow_le_pow_left₀ (show 0 ≤ 1-P.t/2 by linarith [P.t_small]) (one_sub_le_exp_neg _) _

theorem training_exp :
    exp (-((U^32:ℕ):ℝ)*(1/(U:ℝ)^10)^2/4) ≤ 1/(U:ℝ)^64 := by
  have hu := R.pos
  apply le_trans _ R.tail
  rw [exp_le_exp,Nat.cast_pow]
  have hh : (U:ℝ)^32*(1/(U:ℝ)^10)^2 = (U:ℝ)^12 := by field_simp
  linarith only [hh,R.l_le,R.bound 12 (by decide)]

theorem movement_exp : exp (1-(L:ℝ)/4) ≤ 4*(1/(U:ℝ)^64) := by
  rw [sub_eq_add_neg,← neg_div,exp_add]
  exact mul_le_mul Logistic.exp_one_bound R.tail (exp_pos _).le (by norm_num)

theorem extreme_exp : exp (-(L:ℝ)) ≤ 1/(U:ℝ)^64 :=
  le_trans (exp_le_exp.mpr (by linarith [show 0 ≤ (L:ℝ) by positivity])) R.tail

theorem epsilon_small : 1/(U:ℝ)^10 ≤ 1/8 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [R.big,R.bound 10 (by decide)])

theorem price_close : ((J:ℝ)+1)*(1/(U:ℝ)^4) ≤ scale J ∧
    (n:ℝ)*(((J:ℝ)+1)*(1/(U:ℝ)^4)) ≤ scale J := by
  have hu := R.pos
  have hh : (U:ℝ)*((U:ℝ)*(1/(U:ℝ)^4)) ≤ 1/(U:ℝ) := by
    field_simp
    exact R.one
  have hc : ((J:ℝ)+1)*(1/(U:ℝ)^4) ≤ (U:ℝ)*(1/(U:ℝ)^4) :=
    mul_le_mul_of_nonneg_right R.j_le (by positivity)
  constructor
  · exact hc.trans ((le_mul_of_one_le_left (by positivity) R.one).trans (hh.trans R.scale_lb))
  exact (mul_le_mul R.n_le hc (by positivity) hu.le).trans (hh.trans R.scale_lb)

theorem work : ((2^J*L:ℕ):ℝ)*(2/(plan J k L U).t)*(1/(U:ℝ)^10)^2 ≤ (scale J)^2 := by
  have hu := R.pos
  have ht := R.t_lb (k:=k)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) R.scale_lb 2)
  calc
    _ ≤ (U:ℝ)^2 * (2/(1/(2*U:ℝ))) * (1/(U:ℝ)^10)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul R.iterations
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht)
        (div_nonneg (by norm_num) (plan J k L U).t_pos.le) (by positivity)) (by positivity)
    _ ≤ _ := by field_simp; linarith [R.big,R.bound 15 (by decide)]

theorem accuracy :
    (1-(plan J k L U).t/2)^(plan J k L U).T * (20*((J:ℝ)+1)*n) +
      4*Stage.varianceBound n (1/(U:ℝ)^10)/(plan J k L U).t^2 ≤
      (plan J k L U).t^2/2*(1/(U:ℝ)^4)^2 := by
  let t := (plan J k L U).t
  have hu := R.pos
  have ht := R.t_lb (k:=k)
  have h₀ := pow_le_pow_left₀ (by positivity) ht 2
  have h₁ : (1-t/2)^(plan J k L U).T * (20*((J:ℝ)+1)*n) ≤
      1/(U:ℝ)^64 * (20*U*U) :=
    mul_le_mul R.convergence
      (mul_le_mul (mul_le_mul_of_nonneg_left R.j_le (by norm_num)) R.n_le
        (by positivity) (by positivity)) (by positivity) (by positivity)
  have h₂ : 4*Stage.varianceBound n (1/(U:ℝ)^10)/t^2 ≤
      4*(U*(1/(U:ℝ)^10)^2)/(1/(2*U:ℝ))^2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right R.n_le (by positivity)) (by norm_num)) (by positivity) h₀
  apply (add_le_add h₁ h₂).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₀
    (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
  rw [← add_halves ((1/(2*U:ℝ))^2/2*(1/(U:ℝ)^4)^2)]
  apply add_le_add
  · field_simp
    linarith [R.big,R.bound 52 (by decide)]
  field_simp
  linarith [R.big,R.bound 7 (by decide)]

end Room
end BatchMI.Smooth.Tuning
#print axioms BatchMI.Smooth.Tuning.Room.accuracy
