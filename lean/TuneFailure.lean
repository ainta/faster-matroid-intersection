import Tuning

/-! # Probability and accuracy budgets for explicit finite trials -/
noncomputable section
namespace BatchMI.Smooth.Tuning.Room
open Split Stage Real BatchMI.Finite

variable {n J L U k : ℕ} (R : Room n J L U)
include R

theorem rare : (n:ℝ)*(n+1:ℝ)*exp (-(L:ℝ)) ≤ 1 := by
  have hu := R.pos
  have hn : (n:ℝ)+1 ≤ 2*(U:ℝ) := by linarith [R.n_le,R.one]
  apply (mul_le_mul (mul_le_mul R.n_le hn (by positivity) hu.le) R.extreme_exp
    (exp_pos _).le (by positivity)).trans
  field_simp
  linarith [R.big,R.bound 62 (by decide)]

theorem training (k : ℕ) : (plan J k L U).trainFailure n ≤ 1/8 := by
  have hu := R.pos
  have hn : (n:ℝ)+2 ≤ 3*(U:ℝ) := by linarith [R.n_le,R.one]
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul R.n_le hn (by positivity) hu.le)
    (by norm_num : (0:ℝ) ≤ 8)
  apply (mul_le_mul hb R.training_exp (exp_pos _).le (by positivity)).trans
  field_simp
  linarith [R.big,R.bound 62 (by decide)]

theorem trials : ((J:ℝ)+1) * runFailure n (2^J*L) (U^32) L (1/(U:ℝ)^10) ≤ 1/8 := by
  have hu := R.pos
  have hh : moveFailure (2^J*L) (U^32) L ≤
      2*(U:ℝ)^2 * (U:ℝ)^32 * (4*(1/(U:ℝ)^64)) := by
    unfold moveFailure
    rw [Nat.cast_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left R.iterations (by norm_num)) (by positivity))
      R.movement_exp (exp_pos _).le (by positivity)
  have hg : sampleFailure n (U^32) (1/(U:ℝ)^10) ≤ 4*(U:ℝ)^34*(1/(U:ℝ)^64) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (R.n_le.trans (R.bound 34 (by decide)))
      (by norm_num)) R.training_exp (exp_pos _).le (by positivity)
  have hs : runFailure n (2^J*L) (U^32) L (1/(U:ℝ)^10) ≤
      (U:ℝ)^2 * (12*(U:ℝ)^34*(1/(U:ℝ)^64)) := by
    have hb := (add_le_add hh hg).trans_eq
      (show _ = 12*(U:ℝ)^34*(1/(U:ℝ)^64) by ring)
    exact mul_le_mul R.iterations hb (add_nonneg (moveFailure_nn _ _ _)
      (by unfold sampleFailure; positivity)) (by positivity)
  apply (mul_le_mul R.j_le hs (runFailure_nn _ _ _ _ _) hu.le).trans
  field_simp
  linarith [R.big,R.bound 27 (by decide)]

theorem fits (hk : 1 ≤ k) (hc : n ≤ k^2) (ham : n^2 ≤ 2^J*k^2) :
    (plan J k L U).Fits n := by
  have hu := R.pos
  have hu' : 0 < U := by exact_mod_cast hu
  refine ⟨hk,pow_pos hu' _,R.cutoff,hc,ham,?_,R.epsilon_small,?_,?_,?_,?_,
    R.work,R.accuracy,R.rare,R.trials,R.training _⟩
  · change 0 < 1/(U:ℝ)^10; positivity
  · change (n:ℝ)*(1/(U:ℝ)^10) ≤ 1
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact R.n_le.trans (R.bound _ (by decide))
  · change 0 ≤ 1/(U:ℝ)^4; positivity
  · simpa only [Schedule.error,plan,Nat.cast_succ] using R.price_close.1
  simpa only [Schedule.error,plan,Nat.cast_succ] using R.price_close.2

end BatchMI.Smooth.Tuning.Room
#print axioms BatchMI.Smooth.Tuning.Room.fits
