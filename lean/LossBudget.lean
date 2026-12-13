import TuneFailure

/-!
# The rounding loss is at most a logarithmic factor times n / h

The cutoff L dominates both the number of stages and the logarithm
of the ground size. An integer b upper bounds n / h and is at least 1.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Split Real Logistic

def lossLimit (b L : ℕ) := 2^64 * b * L^5

theorem allowance_bound {L : ℕ} {b : ℝ} (hl : 1 ≤ (L:ℝ)) (hb : 1 ≤ b) :
    Side.allowance (2^22*b*(L:ℝ)^3) (64*b*(L:ℝ)^2) 16 1 (frequency L) ≤
      2^64*b*(L:ℝ)^5 := by
  let x : ℝ := L
  have hx : 1 ≤ x := hl
  have hm : 1 ≤ b*x^2 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hx)
  have hu : 1 ≤ b*x^3 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hx)
  have hs : b*x^2 ≤ b*x^5 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide)) (by linarith)
  have ha : 16/(frequency L)^2+3 ≤ 2^35*x^2 := by
    have hh : 16/(frequency L)^2 = 16*(16384*(x+1))^2 := by
      simp only [frequency,x,one_div,inv_pow,div_inv_eq_mul]
    rw [hh]
    nlinarith only [hx,sq_nonneg (x-1)]
  have hi : 10*(2^22*b*x^3) + 4*16 + 4*1 ≤ 2^26*b*x^3 := by linarith only [hu]
  have hb' : 0 ≤ b := by linarith
  have hx' : 0 ≤ x := by linarith
  have he := mul_le_mul ha hi
    (by positivity : 0 ≤ 10*(2^22*b*x^3)+4*16+4*1) (by positivity)
  unfold Side.allowance
  unfold x at *
  linarith only [hm,hs,he]

namespace Schedule

variable {α : Type*} [Fintype α] (P : Schedule) {b : ℕ}

theorem loss_limit (hb : 1 ≤ b) (hn : Fintype.card α ≤ 2^P.J*b)
    (hj : P.J+1 ≤ P.L) (hlog : log ((Fintype.card α:ℝ)+1) ≤ P.L) :
    P.lossCap α ≤ lossLimit b P.L := by
  let n : ℝ := Fintype.card α
  let L : ℝ := P.L
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hj' : (P.J:ℝ)+1 ≤ L := by unfold L; exact_mod_cast hj
  have hL : 1 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) P.J]
  have hL' : 0 ≤ L := by linarith
  have hlog₀ : 0 ≤ log (n+1) := log_nonneg (by linarith)
  have hlog' : log (n+1) ≤ L := hlog
  have hn' : n*scale P.J ≤ b := by
    rw [scale,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (b:ℝ)]
    unfold n
    exact_mod_cast hn
  have hm : 1 ≤ (b:ℝ)*L^2 := one_le_mul_of_one_le_of_one_le hb' (one_le_pow₀ hL)
  have hl : (b:ℝ)*L ≤ b*L^2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (by positivity)
  have hp : (b:ℝ) ≤ b*L := le_mul_of_one_le_right (by positivity) hL
  have hd := scale_pos P.J
  have hs : sqrt (8*(4*P.t^2)*log (n+1)) ≤ 4*scale P.J*L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have he := hlog'.trans (le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0))
    unfold t
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (scale P.J)),
      mul_nonneg (sq_nonneg (scale P.J)) (sq_nonneg L)]
  have hc : correction α P.t P.J ≤ 4*b*L^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (show (P.J:ℝ) ≤ L by linarith) hs
      (sqrt_nonneg _) hL') hn₀).trans
    linarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg L)]
  have h₁ : P.traceCap α + 1 ≤ 64*b*L^2 := by
    unfold traceCap
    unfold n at *
    linarith only [hp,hl,hm,hc,hn']
  have h₂ : gapCap α P.t P.J ≤ 64*b*L^2 := by
    have he := mul_le_mul hj' hn' (mul_nonneg hn₀ hd.le) hL'
    unfold gapCap t
    unfold n at *
    linarith only [he,hl,hm]
  have h₃ : fitCost α (P.traceCap α+1) (gapCap α P.t P.J) ≤ 2^22*b*L^3 := by
    apply (fitCost_mono α h₁ h₂).trans
    unfold fitCost Frame.rate
    have he := mul_le_mul_of_nonneg_right hlog' (show 0 ≤ (b:ℝ)*L^2 by positivity)
    unfold n at *
    linarith only [he,show 0 ≤ (b:ℝ)*L^3 by positivity]
  apply (allowance_mono h₃ h₂ le_rfl le_rfl (a:=frequency P.L)).trans
  simpa only [lossLimit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,L] using
    allowance_bound (L:=P.L) hL hb'

end Schedule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Schedule.loss_limit
