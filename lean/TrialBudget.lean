import LossBudget

/-!
# Explicit resources for the common-basis approximation

Choose k and a power of two h with n² ≤ h k². With polynomial
batch width the depth is O(h log⁵ n) and the shortfall is
O((1+n/h) log⁵ n), measured in small basis rounds.
-/
noncomputable section
namespace BatchMI.Smooth.Tuning
open Split BatchMI.Finite

def depth (H L : ℕ) := 32768*H*L^5

variable {n J k L U l b : ℕ}

theorem pass_cap {H : ℕ} (hh : 1 ≤ H) (hk : 1 ≤ k) (h : n ≤ H*k) :
    passes k n ≤ 2*H := by
  have hu : n/k ≤ (H*k)/k := Nat.div_le_div_right h
  rw [Nat.mul_div_cancel _ hk] at hu
  unfold passes
  omega

theorem time_cap (hl : l+1 ≤ L) (hJ : J+1 ≤ L) (hk : 1 ≤ k) (h : n ≤ 2^J*k) :
    (l+1) * (plan J k L U).duration n ≤ depth (2^J) L := by
  let H : ℕ := 2^J
  have hh : 1 ≤ H := pow_pos (by decide : 0 < 2) _
  have hL : 0 < L := by omega
  have hp : passes k n ≤ 2*H := pass_cap hh hk h
  have hb : (plan J k L U).perStage n ≤ 16384*H*L^3 := by
    change passes k n + (H*L*(82+2*L^2)+8192*(J+1)*H) ≤ _
    have h₁ : H ≤ H*L^3 := Nat.le_mul_of_pos_right _ (pow_pos hL _)
    have h₂ : H*L ≤ H*L^3 := Nat.mul_le_mul_left H (Nat.le_self_pow (by decide) L)
    have h₃ : (J+1)*H ≤ H*L^3 := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ hJ).trans h₂
    linarith only [hp,h₁,h₂,h₃]
  have hu : (plan J k L U).duration n ≤ 32768*H*L^4 := by
    have h₄ : H ≤ H*L^4 := Nat.le_mul_of_pos_right _ (pow_pos hL _)
    have hb' := Nat.mul_le_mul hJ hb
    change (J+1)*(plan J k L U).perStage n + (passes k n+passes k n) ≤ _
    linarith only [hp,hb',h₄]
  exact (Nat.mul_le_mul hl hu).trans_eq (by unfold H depth; ring)

theorem width_cap (R : Room n J L U) (he : 2^l = U) :
    (plan J k L U).width n l ≤ U^40 := by
  have hu : 65536 ≤ U := R.large
  have hp : 0 < U := by omega
  have hi : 2^J*L ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul R.height R.short
  have hc : 2^J*L+1 ≤ 2*U^2 := by have := pow_pos hp 2; omega
  change 2*((2^J*L+1)*U^32)*(n*2)*2^l ≤ _
  rw [he]
  calc
    _ ≤ 2*((2*U^2)*U^32)*(U*2)*U := by gcongr; exact R.ground
    _ = 8*U^36 := by ring
    _ ≤ U^4*U^36 := Nat.mul_le_mul_right _ ((by omega : 8 ≤ U).trans (Nat.le_self_pow (by decide) U))
    _ = _ := by ring

theorem log_bound (hl : 16 ≤ l) (hn : n ≤ 2^l) :
    Real.log ((n:ℝ)+1) ≤ ((256*l:ℕ):ℝ) := by
  have hg : (n:ℝ)+1 ≤ 2^(l+1) := by
    have h : n+1 ≤ 2^(l+1) := by rw [pow_succ]; have := base_two hl; omega
    exact_mod_cast h
  have he : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (Real.log_le_log (by positivity) hg).trans
  rw [Real.log_pow]
  push_cast
  have hl' : (16:ℝ) ≤ l := by exact_mod_cast hl
  linarith only [hl',mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (l:ℝ)+1)]

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem trial (hl : 16 ≤ l) (hn : Fintype.card α ≤ 2^l) (hJ : J ≤ l)
    (hk : 1 ≤ k) (hc : Fintype.card α ≤ k^2)
    (ham : Fintype.card α ^ 2 ≤ 2^J*k^2)
    (hb : 1 ≤ b) (hg : Fintype.card α ≤ 2^J*b) :
    Promise α k ((2^l)^40) (depth (2^J) (256*l)) (lossLimit b (256*l)) := by
  have hL : l+1 ≤ 256*l := by omega
  have hj : J+1 ≤ 256*l := by omega
  have hu : Fintype.card α ≤ 2^J*k := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact ham.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  let P := plan J k (256*l) (2^l)
  have R := room hl hn hJ
  have hs := P.promise (R.fits hk hc ham) hn (P.loss_limit hb hg hj (log_bound hl hn))
  exact hs.weaken (width_cap R rfl) (time_cap hL hj hk hu) le_rfl

end BatchMI.Smooth.Tuning
#print axioms BatchMI.Smooth.Tuning.trial
