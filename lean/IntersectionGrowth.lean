import SevenEleven
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The two round bounds for exact unweighted matroid intersection

Each theorem includes polynomial bounds on the batch width and worst-case
total queries and a real Big-O bound on the expected and high-probability depth.
Every seed produces an optimal answer, including fallback branches.
-/
noncomputable section
namespace BatchMI
open Smooth Smooth.Tuning DyadicGrowth Asymptotics Filter
open Polynomial (X)
universe u
set_option exponentiation.threshold 320

theorem rank_time (n : ℕ) :
    rankRounds n + 1 ≤ 2^66 * (units 2 n)^1 * (cutoff 2 n)^5 := by
  have hl : 0 < cutoff 2 n := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (levels_lo _ _))
  have hh : 1 ≤ units 2 n * (cutoff 2 n)^5 := Nat.mul_pos (units_pos _ _) (pow_pos hl _)
  unfold rankRounds verifyDepth Tuning.depth lossLimit
  linarith only [hh]

theorem seven_time (n : ℕ) :
    sevenRounds n + 1 ≤ 2^66 * (units 11 n)^7 * (cutoff 11 n)^8 := by
  let L := cutoff 11 n
  let s := units 11 n
  have hl : 0 < L := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (levels_lo _ _))
  have hh : 1 ≤ s^7*L^8 := Nat.mul_pos (pow_pos (units_pos _ _) _) (pow_pos hl _)
  have he : s^7*L^5 ≤ s^7*L^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by decide))
  have hg : 256*(48*levels 11 n) = 48*L := by unfold L cutoff; ring
  unfold sevenRounds verifyDepth Tuning.depth lossLimit Finite.factor
  rw [hg]
  unfold L s at *
  linarith only [hh,he]

def rankMean (n : ℕ) := (rankRounds n:ℝ) + 1
def sevenMean (n : ℕ) := (sevenRounds n:ℝ) + 1

theorem rank_rounds_bigO :
    rankMean =O[atTop] fun n : ℕ => (n:ℝ)^((1:ℝ)/2) * (Real.log n)^5 := by
  unfold rankMean
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    envelope_bigO (f:=fun n => rankRounds n + 1) (a:=2) (by decide) rank_time

theorem seven_rounds_bigO :
    sevenMean =O[atTop] fun n : ℕ => (n:ℝ)^((7:ℝ)/11) * (Real.log n)^8 := by
  unfold sevenMean
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    envelope_bigO (f:=fun n => sevenRounds n + 1) (a:=11) (by decide) seven_time

def widthPoly (a d e c : ℕ) : Polynomial ℕ :=
  (4*(X+1)^c*(X+1))*(((65536*(2^a*(X+1)))^d)^e + (2*((X+1)*X)+2))

theorem rank_polynomial (n c : ℕ) :
    rankWidth n c = (widthPoly 2 42 1 c).eval n := by
  simp only [rankWidth,widthPoly,verifyWidth,box,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,pow_one]

theorem seven_polynomial (n c : ℕ) :
    sevenWidth n c = (widthPoly 11 48 310 c).eval n := by
  simp only [sevenWidth,widthPoly,verifyWidth,box,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]

/-- A coarse polynomial envelope for the full depth, including fallback.
This is only used to bound total queries. The round estimates above keep
the fractional powers and all logarithms. -/
private def fullDepthPoly (a b q : ℕ) : Polynomial ℕ :=
  2^66 * (2^a*(X+1))^b * (256*(65536*(2^a*(X+1))))^q + (X+1)

private theorem fullDepth_le {a b q n d : ℕ} (ha : 0 < a)
    (hd : d + 1 ≤ 2^66 * (units a n)^b * (cutoff a n)^q) :
    d + (n+1) ≤ (fullDepthPoly a b q).eval n := by
  have hu : units a n ≤ 2^a*(n+1) :=
    (Nat.le_self_pow ha.ne' _).trans (dyadic ha n).2
  have hl : cutoff a n ≤ 256 * (65536*(2^a*(n+1))) :=
    Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans (levels_width ha n))
  simp only [fullDepthPoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact Nat.add_le_add_right (((Nat.le_succ _).trans hd).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
      (Nat.pow_le_pow_left hl _))) _

theorem rank_total_polynomial (c : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, rankWidth n c * (rankRounds n + (n+1)) ≤ p.eval n := by
  refine ⟨widthPoly 2 42 1 c * fullDepthPoly 2 1 5,fun n => ?_⟩
  rw [Polynomial.eval_mul,rank_polynomial]
  exact Nat.mul_le_mul_left _ (fullDepth_le (by decide) (rank_time n))

theorem seven_total_polynomial (c : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, sevenWidth n c * (sevenRounds n + (n+1)) ≤ p.eval n := by
  refine ⟨widthPoly 11 48 310 c * fullDepthPoly 11 7 8,fun n => ?_⟩
  rw [Polynomial.eval_mul,seven_polynomial]
  exact Nat.mul_le_mul_left _ (fullDepth_le (by decide) (seven_time n))

/-- Exact intersection with polynomially many rank queries per round. -/
theorem parallel_rank_half (c : ℕ) (hc : 0 < c) :
    (∀ (α : Type u) [Fintype α], ∃ (s : ℕ) (alg : Fin s → RankTree α),
      RankLasVegas ((Fintype.card α+1)^c) (rankWidth (Fintype.card α) c)
        (rankRounds (Fintype.card α)) s alg) ∧
    (∃ p : Polynomial ℕ, ∀ n, rankWidth n c = p.eval n) ∧
    (∃ p : Polynomial ℕ, ∀ n, rankWidth n c * (rankRounds n + (n+1)) ≤ p.eval n) ∧
    (rankMean =O[atTop] fun n : ℕ => (n:ℝ)^((1:ℝ)/2) * (Real.log n)^5) :=
  ⟨fun α _ => rank_half α c hc,⟨_,fun n => rank_polynomial n c⟩,
    rank_total_polynomial c,rank_rounds_bigO⟩

/-- Exact intersection with polynomially many independence queries per round. -/
theorem parallel_seven_eleven (c : ℕ) (hc : 0 < c) :
    (∀ (α : Type u) [Fintype α], ∃ (s : ℕ) (alg : Fin s → OracleTree α),
      LasVegas ((Fintype.card α+1)^c) (sevenWidth (Fintype.card α) c)
        (sevenRounds (Fintype.card α)) s alg) ∧
    (∃ p : Polynomial ℕ, ∀ n, sevenWidth n c = p.eval n) ∧
    (∃ p : Polynomial ℕ, ∀ n, sevenWidth n c * (sevenRounds n + (n+1)) ≤ p.eval n) ∧
    (sevenMean =O[atTop] fun n : ℕ => (n:ℝ)^((7:ℝ)/11) * (Real.log n)^8) :=
  ⟨fun α _ => seven_eleven α c hc,⟨_,fun n => seven_polynomial n c⟩,
    seven_total_polynomial c,seven_rounds_bigO⟩

end BatchMI
#print axioms BatchMI.parallel_rank_half
#print axioms BatchMI.parallel_seven_eleven
