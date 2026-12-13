import Stability
import Trace

/-!
# The exact trajectory at the dyadic noise scales

At each stage the previous optimizer becomes the center of the
quadratic. This file bounds its objective drop and squared imbalance,
and identifies the derivative that enters the multiscale trace bound.
-/
noncomputable section
namespace BatchMI.Smooth.Split
open Finset Logistic Scores
open scoped Classical

def scale (i : ℕ) : ℝ := 1/2^i

@[simp] theorem scale_zero : scale 0 = 1 := by simp [scale]
theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity
theorem scale_step (i : ℕ) : scale i = 2 * scale (i+1) := by
  rw [scale,scale,pow_succ]
  field_simp

theorem scale_le {i j : ℕ} (h : i ≤ j) : scale j ≤ scale i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem scale_small (i : ℕ) : scale i ≤ 1 := (scale_le (Nat.zero_le i)).trans_eq scale_zero

abbrev Cube {α : Type*} (w : α → ℝ) := ∀ i, 0 ≤ w i ∧ w i ≤ 1

variable {α : Type*} [Fintype α] [LinearOrder α] (m : Contest α) (w : α → ℝ)

theorem G_scale (δ ε : ℝ) (p : α → ℝ) :
    |G m δ w p - G m ε w p| ≤ 4 * Fintype.card α * |δ-ε| := by
  unfold G
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  exact (add_le_add (H_scale _ _ _ _) (H_scale _ _ _ _)).trans_eq (by ring)

theorem G_lip (δ : ℝ) (p q : α → ℝ) :
    |G m δ w p - G m δ w q| ≤ 2 * ∑ i, |p i-q i| := by
  unfold G
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have h (i : α) : |(w-p) i-(w-q) i| = |p i-q i| := by
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [h,two_mul] using add_le_add (H_lip (m false) δ (w-p) (w-q)) (H_lip (m true) δ p q)

theorem G_start (hw : Cube w) : G m 0 w 0 ≤ Fintype.card α := by
  simp only [G,H_zero,sub_zero,peak,score,Pi.zero_apply,sum_const_zero,add_zero]
  apply (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => (hw i).2)).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_univ _

theorem G_floor (hm : Shared m) (hw : Cube w) (p : α → ℝ) : 0 ≤ G m 0 w p := by
  obtain ⟨A,hA⟩ := hm
  simp only [G,H_zero,peak]
  apply le_trans _ (add_le_add (optimum _ _ (hA false).1 (hA false).2)
    (optimum _ _ (hA true).1 (hA true).2))
  unfold score
  rw [← sum_add_distrib]
  simp only [Pi.sub_apply,sub_add_cancel]
  exact sum_nonneg fun i _ => (hw i).1

theorem G_first (hm : Shared m) (hw : Cube w) (p : α → ℝ) :
    G m 1 w 0 - G m 1 w p ≤ 9 * Fintype.card α := by
  have h (q) := abs_le.mp (G_scale m w 1 0 q)
  simp only [sub_zero,abs_one,mul_one] at h
  linarith only [h 0,h p,G_start m w hw,G_floor m w hm hw p]

def center (t : ℝ) (w : α → ℝ) : ℕ → α → ℝ
  | 0 => 0
  | i+1 => price m (scale i) t w (center t w i)

def mismatch (t : ℝ) (w : α → ℝ) : ℕ → α → ℝ
  | 0 => 0
  | i+1 => gap m (scale i) w (center m t w (i+1))

variable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)

include ht ht' in
theorem exact_path (hm : Shared m) (hw : Cube w) (i : ℕ) :
    Momentum.sq (gap m (scale i) w (center m t w (i+1))) ≤
        32*((i:ℝ)+1)*Fintype.card α*(4*t^2) ∧
    G m (scale i) w (center m t w i) - G m (scale i) w (center m t w (i+1)) ≤
        32*((i:ℝ)+1)*Fintype.card α*scale i := by
  have h := Stages.path (T:=i) (N:=4*Fintype.card α) (τ:=4*t^2) (by positivity)
    (by positivity) (center m t w) (mismatch m t w) (fun j => G m (scale j) w)
    (fun j => 4*t^2 / scale j) scale (fun j _ => div_pos (by positivity) (scale_pos j))
    (fun j _ => div_mul_cancel₀ _ (scale_pos j).ne') scale_zero rfl
    (fun j _ => first_order m w (center m t w j) (scale_pos j) ht ht')
    (fun j _ => supports m w (center m t w (j+1)) (scale j))
    (by rw [scale_zero,center]; linarith only [G_first m w hm hw (center m t w 1)])
    (fun j _ q => by
      apply (G_scale m w _ _ q).trans
      rw [show scale (j+1) - scale j = -scale (j+1) by linarith only [scale_step j],
        abs_neg,abs_of_pos (scale_pos _)]
      linarith [mul_nonneg (show 0 ≤ (Fintype.card α:ℝ) by positivity) (scale_pos (j+1)).le])
  rw [mismatch] at h
  exact ⟨h.1.trans_eq (by ring),h.2.trans_eq (by ring)⟩

def left (t : ℝ) (w : α → ℝ) (i : ℕ) :=
  graph (m false) (scale_pos i) (w-center m t w (i+1))
def right (t : ℝ) (w : α → ℝ) (i : ℕ) :=
  graph (m true) (scale_pos i) (center m t w (i+1))

include ht ht' in
theorem center_continuous (i : ℕ) : Continuous (fun x => center m t x i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih => exact price_continuous m (scale_pos _) ht ht' continuous_id ih

include ht ht' in
theorem left_continuous (i : ℕ) : Network.ContinuousWeights (fun x => left m t x i) :=
  fun k l => (cont_graph (m false) (scale_pos i) k l).comp
    (continuous_id.sub (center_continuous m ht ht' (i+1)))

include ht ht' in
theorem right_continuous (i : ℕ) : Network.ContinuousWeights (fun x => right m t x i) :=
  fun k l => (cont_graph (m true) (scale_pos i) k l).comp (center_continuous m ht ht' (i+1))

theorem tau_pos : 0 < t → 0 < 4*t^2 := fun h => by positivity

def motion (ht : 0 < t) (w : α → ℝ) :=
  Network.carry (left m t w) (right m t w) (tau_pos ht)

include ht' in
theorem motion_continuous (i : ℕ) (j : α) :
    Continuous (fun x => motion m ht x i j) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    exact (left_continuous m ht ht' i).response (right_continuous m ht ht' i)
      (tau_pos ht) j ih

include ht' in
theorem center_velocity {x : ℝ → α → ℝ} {s : ℝ} {j : α}
    (hx : Velocity x (Network.unit j) s) (i : ℕ) :
    Velocity (fun z => center m t (x z) i) (motion m ht (x s) i j) s := by
  induction i with
  | zero => exact fun k => hasDerivAt_const s 0
  | succ i ih => exact price_velocity m (scale_pos _) ht ht' hx ih

def diagonal (ht : 0 < t) (i : ℕ) (w : α → ℝ) (j : α) :=
  (left m t w i).deriv (right m t w i) (tau_pos ht) (motion m ht w i) j

def out (t : ℝ) (i : ℕ) (w : α → ℝ) (j : α) :=
  prob (m false) (scale i) (w-center m t w (i+1)) j

include ht' in
theorem diagonal_continuous (i : ℕ) (j : α) :
    Continuous (fun x => diagonal m ht i x j) := by
  have hc (k : α) : Continuous (fun x => Network.unit j k - motion m ht x (i+1) j k) :=
    continuous_const.sub ((continuous_apply k).comp (motion_continuous m ht ht' _ _))
  exact continuous_finsetSum _ fun k _ =>
    (left_continuous m ht ht' i j k).mul ((hc j).sub (hc k))

omit [Fintype α] in
theorem shift_velocity (j : α) (s : ℝ) :
    Velocity (shift w j) (Network.unit j) s := by
  intro k
  by_cases h : k=j
  · subst k
    simpa [shift,Network.unit] using (hasDerivAt_id' s).const_add (w j)
  simp only [shift,Function.update_of_ne h,Network.unit]
  simpa [Ne.symm h] using hasDerivAt_const s (w k)

include ht' in
theorem diagonal_derivative (i : ℕ) (j : α) (s : ℝ) :
    HasDerivAt (fun z => out m t i (shift w j z) j)
      (diagonal m ht i (shift w j s) j / scale i) s := by
  have hv := shift_velocity w j s
  have hp := center_velocity m ht ht' hv (i+1)
  exact prob_path (m false) (scale_pos i)
    (x:=fun z => shift w j z - center m t (shift w j z) (i+1))
    (v:=fun k => Network.unit j k - motion m ht (shift w j s) (i+1) j k)
    (fun k => (hv k).sub (hp k)) j

end BatchMI.Smooth.Split
#print axioms BatchMI.Smooth.Split.exact_path
#print axioms BatchMI.Smooth.Split.diagonal_derivative
