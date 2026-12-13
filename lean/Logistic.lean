import SwapEnergy
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite logistic noise

The logistic law is useful here because the slope of its CDF equals
the variance of the corresponding threshold bit. We work with finite
equiprobable quantiles. All threshold estimates allow either tie rule.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset BatchMI.Finite Real
open scoped Classical

abbrev Draw (N : ℕ) := Fin (N+1)
def mesh (N : ℕ) : ℝ := 1 / ((N:ℝ)+1)
def size (N : ℕ) : ℝ := (N:ℝ)+2

variable {N : ℕ}

def pos (i : Draw N) : ℝ := (i.val:ℝ)+1
def noise (i : Draw N) : ℝ := log (pos i) - log (pos i.rev)

theorem mesh_pos (N : ℕ) : 0 < mesh N := by unfold mesh; positivity
theorem size_pos (N : ℕ) : 0 < size N := by unfold size; positivity
theorem pos_pos (i : Draw N) : 0 < pos i := by unfold pos; positivity

theorem rev_add (i : Draw N) : pos i + pos i.rev = size N := by
  have h : i.val + 1 + (i.rev.val + 1) = N + 2 := by rw [Fin.val_rev]; omega
  unfold pos size
  exact_mod_cast h

@[simp] theorem rev_noise (i : Draw N) : noise i.rev = -noise i := by
  simp [noise]

theorem grid (i : Draw N) : sigmoid (noise i) = pos i / size N := by
  have hi := pos_pos i
  have hj := pos_pos i.rev
  rw [sigmoid_def,noise,neg_sub,exp_sub,exp_log hj,exp_log hi,← rev_add i]
  field_simp

theorem upper (N : ℕ) (z : ℝ) :
    pr (fun t : Draw N => noise t ≤ z) ≤ sigmoid z + mesh N := by
  let D := univ.filter (fun t : Draw N => noise t ≤ z)
  have hD : (D.card:ℝ) ≤ sigmoid z * size N := by
    rcases D.eq_empty_or_nonempty with h|h
    · simp only [h,card_empty,Nat.cast_zero]
      exact mul_nonneg (sigmoid_nonneg z) (size_pos _).le
    obtain ⟨i,hi,hmax⟩ := D.exists_max_image Fin.val h
    have h₁ : D.card ≤ i.val + 1 := by
      rw [← card_range (i.val+1)]
      exact card_le_card_of_injOn Fin.val
        (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hmax j hj)))
        (Fin.val_injective.injOn)
    have h₂ := sigmoid_le (mem_filter.mp hi).2
    rw [grid,div_le_iff₀ (size_pos _)] at h₂
    apply le_trans _ h₂
    unfold pos
    exact_mod_cast h₁
  rw [pr_def,Fintype.card_fin,Nat.cast_succ]
  change (D.card:ℝ)/((N:ℝ)+1) ≤ _
  unfold mesh
  rw [div_le_iff₀ (by positivity),add_mul,one_div_mul_cancel (by positivity)]
  unfold size at hD
  linarith [sigmoid_le_one z]

theorem lower (N : ℕ) (z : ℝ) :
    sigmoid z - mesh N ≤ pr (fun t : Draw N => noise t < z) := by
  have h := upper N (-z)
  rw [← pr_equiv (Fin.revPerm (n:=N+1)),sigmoid_neg] at h
  have eq : (fun t : Draw N => noise (Fin.revPerm t) ≤ -z) =
      fun t => ¬noise t < z := by
    funext t
    change (noise t.rev ≤ -z) = _
    simp
  rw [eq,pr_not] at h
  linarith

theorem cdf {P : Draw N → Prop} {z : ℝ} (hl : ∀ t, noise t < z → P t)
    (hu : ∀ t, P t → noise t ≤ z) :
    |pr P - sigmoid z| ≤ mesh N := by
  have h₁ := (lower N z).trans (pr_mono hl)
  have h₂ := (pr_mono hu).trans (upper N z)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem log_step (x : ℝ) (hx : 0 ≤ x) :
    (x+1)*log (x+2) - x*log (x+1) ≤ log (x+1) + 1 := by
  have h := log_le_sub_one_of_pos (show 0 < (x+2)/(x+1) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ x+1 by linarith)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at he
  linarith

theorem log_mean (N : ℕ) :
    log (size N) - avg (fun i : Draw N => log (pos i)) ≤ 1 := by
  let f := fun i : ℕ => (i:ℝ) * log (i+1)
  have h (i : ℕ) : f (i+1) - f i ≤ log ((i:ℝ)+1) + 1 := by
    simpa only [f,Nat.cast_succ,add_assoc,one_add_one_eq_two] using
      log_step i (Nat.cast_nonneg _)
  have hh := sum_le_sum (s:=range (N+1)) fun i _ => h i
  rw [sum_range_sub,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun i => log ((i:ℝ)+1))] at hh
  simp only [f,Nat.cast_succ,Nat.cast_zero,zero_mul,sub_zero,mul_one,
    add_assoc,one_add_one_eq_two] at hh
  unfold avg pos size
  rw [Fintype.card_fin,Nat.cast_succ]
  have hw : 0 < (N:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_right _ hw
  rw [sub_mul,div_mul_cancel₀ _ hw.ne']
  linarith

theorem first_moment (N : ℕ) : avg (fun i : Draw N => |noise i|) ≤ 2 := by
  have hh (i : Draw N) :
      |noise i| ≤ (log (size N) - log (pos i)) + (log (size N) - log (pos i.rev)) := by
    have hi := log_le_log (pos_pos i) (show pos i ≤ size N by
      linarith [rev_add i,pos_pos i.rev])
    have hj := log_le_log (pos_pos i.rev) (show pos i.rev ≤ size N by
      linarith [rev_add i,pos_pos i])
    unfold noise
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := avg_mono hh
  have he : avg (fun i : Draw N => log (pos i.rev)) = avg (fun i : Draw N => log (pos i)) :=
    avg_equiv Fin.revPerm (fun i : Draw N => log (pos i))
  rw [avg_add,avg_sub,avg_sub,avg_const,he] at h
  linarith only [h,log_mean N]

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.cdf
#print axioms BatchMI.Smooth.Logistic.first_moment
