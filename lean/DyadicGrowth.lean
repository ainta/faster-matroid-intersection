import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dyadic parameters shared by intersection and single-matroid basis finding

For a positive integer a, take the smallest power of two s with s^a ≥ n+1.
The finite inequalities include n = 0. The asymptotic estimate applies to
any budget bounded by a monomial in s and the logarithmic cutoff.
-/
noncomputable section
namespace BatchMI.DyadicGrowth
open Filter Asymptotics

def index (a n : ℕ) := Nat.clog (2^a) (n+1)
def units (a n : ℕ) := 2^(index a n)
def levels (a n : ℕ) := 16 + a * index a n
def cutoff (a n : ℕ) := 256 * levels a n
def box (a n : ℕ) := 65536 * (2^a * (n+1))

variable {a n : ℕ}

theorem units_pos (a n : ℕ) : 0 < units a n := pow_pos (by decide : 0 < 2) _

theorem dyadic (ha : 0 < a) (n : ℕ) :
    n+1 ≤ (units a n)^a ∧ (units a n)^a ≤ 2^a * (n+1) := by
  have hb : 1 < 2^a := one_lt_pow₀ (by decide) ha.ne'
  unfold units index
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  refine ⟨Nat.le_pow_clog hb _,?_⟩
  by_cases ht : 1 < n+1
  · have hh := Nat.pow_pred_clog_lt_self hb ht
    have he := (Nat.succ_pred_eq_of_pos (Nat.clog_pos hb ht)).symm
    rw [he,pow_succ']
    exact Nat.mul_le_mul_left _ hh.le
  have hn : n = 0 := by omega
  subst n
  simpa using hb.le

theorem levels_lo (a n : ℕ) : 16 ≤ levels a n := Nat.le_add_right _ _

theorem levels_eq (a n : ℕ) : 2^(levels a n) = 65536*(units a n)^a := by
  unfold levels units
  rw [pow_add,← pow_mul,Nat.mul_comm a]
  rfl

theorem levels_cover (ha : 0 < a) (n : ℕ) : n ≤ 2^(levels a n) := by
  rw [levels_eq]
  exact ((Nat.le_succ n).trans (dyadic ha n).1).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem levels_width (ha : 0 < a) (n : ℕ) : 2^(levels a n) ≤ box a n := by
  rw [levels_eq]
  exact Nat.mul_le_mul_left _ (dyadic ha n).2

theorem units_envelope (ha : 0 < a) (hn : 2 ≤ n) :
    (units a n : ℝ)^a ≤ 2^(a+1) * (n:ℝ) := by
  have hh : (units a n)^a ≤ 2^(a+1) * n := by
    apply (dyadic ha n).2.trans
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast hh

theorem units_power (ha : 0 < a) (b : ℕ) (hn : 2 ≤ n) :
    (units a n : ℝ)^b ≤ ((2:ℝ)^(a+1))^b * (n:ℝ)^((b:ℝ)/a) := by
  have h₀ : 0 ≤ (n:ℝ) := by positivity
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  apply le_of_pow_le_pow_left₀ ha.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast h₀,div_mul_cancel₀ _ ha',Real.rpow_natCast,
    ← pow_mul,Nat.mul_comm b a,pow_mul,← pow_mul ((2:ℝ)^(a+1)),Nat.mul_comm b a,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (units_envelope ha hn).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) ha.ne') h₀)

def logCoeff (a : ℕ) := 256*((a:ℝ)+18)/Real.log 2

theorem cut_envelope (ha : 0 < a) (hn : 2 ≤ n) :
    (cutoff a n : ℝ) ≤ logCoeff a * Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h : (2:ℝ)^(levels a n) ≤ 2^(a+17) * (n:ℝ) := by
    have he : (2:ℝ)^(levels a n) = 65536 * (units a n : ℝ)^a := by exact_mod_cast levels_eq a n
    rw [he]
    apply (mul_le_mul_of_nonneg_left (units_envelope ha hn) (by norm_num : (0:ℝ) ≤ 65536)).trans_eq
    rw [show a+17=16+(a+1) by omega,pow_add _ 16,mul_assoc]
    norm_num
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul (by positivity) hn₀.ne',Real.log_pow] at hl
  apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  unfold cutoff logCoeff
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  push_cast at hl ⊢
  have hg := Real.log_le_log (by norm_num) hn'
  linarith only [hl,mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (a:ℝ)+17)]

theorem envelope_bigO {b q C : ℕ} {f : ℕ → ℕ} (ha : 0 < a)
    (h : ∀ n, f n ≤ C * (units a n)^b * (cutoff a n)^q) :
    (fun n => (f n:ℝ)) =O[atTop] fun n : ℕ => (n:ℝ)^((b:ℝ)/a) * (Real.log n)^q := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound ((C:ℝ)*((2:ℝ)^(a+1))^b*(logCoeff a)^q)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hc : 0 ≤ logCoeff a := by unfold logCoeff; positivity
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  have ht : (f n:ℝ) ≤ C * (units a n:ℝ)^b * (cutoff a n:ℝ)^q := by exact_mod_cast h n
  apply ht.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (units_power ha b hn) (Nat.cast_nonneg C))
    (pow_le_pow_left₀ (by positivity) (cut_envelope ha hn) q) (by positivity) (by positivity)).trans_eq
  rw [mul_pow]
  ring

end BatchMI.DyadicGrowth
#print axioms BatchMI.DyadicGrowth.envelope_bigO
