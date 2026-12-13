import Curvature
import PriceStages
import CommonTrial

/-!
# The two-sided price objective

All optimization inequalities use the normalization δ/4. The quadratic
has curvature t², so τ = 4t² in the linear response equations. The
two divergences are retained separately for later movement estimates.
-/
noncomputable section
namespace BatchMI.Smooth.Split
open Finset Logistic
open Momentum (ip radius divergence)

variable {α : Type*} [Fintype α] [LinearOrder α] (m : Contest α)
variable {δ t : ℝ} (w a p : α → ℝ)

/-- Unregularized objective. -/
def G (δ : ℝ) (w p : α → ℝ) := H (m false) δ (w-p) + H (m true) δ p

def gap (δ : ℝ) (w p : α → ℝ) := prob (m false) δ (w-p) - prob (m true) δ p

def F (δ t : ℝ) (w a p : α → ℝ) := (δ/4)*G m δ w p + radius t p a

def residual (δ t : ℝ) (w a p : α → ℝ) (i : α) :=
  4*t^2*(p i-a i) - δ*gap m δ w p i

def grad (δ t : ℝ) (w a p : α → ℝ) (i : α) := residual m δ t w a p i / 4

def losses (δ : ℝ) (w p q : α → ℝ) := D (m false) δ (w-p) (w-q) + D (m true) δ p q

theorem losses_pos (δ : ℝ) (q : α → ℝ) : 0 ≤ losses m δ w p q :=
  add_nonneg (D_nn _ _ _ _) (D_nn _ _ _ _)

theorem gap_bound (δ : ℝ) (i : α) :
    -1 ≤ gap m δ w p i ∧ gap m δ w p i ≤ 1 := by
  simp only [gap,Pi.sub_apply]
  constructor <;> linarith [prob_range (m false) δ (w-p) i,prob_range (m true) δ p i]

theorem losses_eq (δ : ℝ) (q : α → ℝ) :
    losses m δ w p q = G m δ w q - G m δ w p + ip (gap m δ w p) (q-p) := by
  have he : ip (gap m δ w p) (q-p) =
      -(∑ i, ((w-q) i-(w-p) i)*prob (m false) δ (w-p) i) -
       ∑ i, (q i-p i)*prob (m true) δ p i := by
    unfold ip
    rw [← sum_neg_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [gap,Pi.sub_apply]
    ring
  rw [he]
  unfold losses D G
  ring

theorem supports (δ : ℝ) : Stages.Supports (G m δ w) p (gap m δ w p) := by
  intro q
  linarith only [losses_pos m w p δ q,losses_eq m w p δ q]

theorem div_eq (δ t : ℝ) (q : α → ℝ) :
    divergence (F m δ t w a) q p (grad m δ t w a p) =
      (δ/4)*losses m δ w p q + radius t q p := by
  have he : radius t q a - radius t p a - ip (grad m δ t w a p) (q-p) =
      δ/4 * ip (gap m δ w p) (q-p) + radius t q p := by
    unfold radius ip
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [grad,residual,Pi.sub_apply]
    ring
  rw [losses_eq]
  unfold divergence F
  linarith only [he]

omit [LinearOrder α] in
theorem radius_eq (t : ℝ) (q : α → ℝ) :
    radius t q p = t^2/2 * Momentum.sq (q-p) := by
  unfold radius Momentum.sq
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem lower (hd : 0 < δ) (t : ℝ) (q : α → ℝ) :
    F m δ t w a p + ip (grad m δ t w a p) (q-p) + radius t q p ≤ F m δ t w a q := by
  have h := div_eq m w a p δ t q
  unfold divergence at h
  linarith only [h,mul_nonneg (show 0 ≤ δ/4 by positivity) (losses_pos m w p δ q)]

theorem upper (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (q : α → ℝ) :
    F m δ t w a q ≤ F m δ t w a p + ip (grad m δ t w a p) (q-p) +
      3/8*Momentum.sq (q-p) := by
  have he : Momentum.sq ((w-q)-(w-p)) = Momentum.sq (q-p) := by
    unfold Momentum.sq
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  have hb := add_le_add (D_upper (m false) hd (w-p) (w-q)) (D_upper (m true) hd p q)
  rw [he,← add_div,add_halves] at hb
  have hh : δ/4 * losses m δ w p q ≤ Momentum.sq (q-p)/4 := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ/4)).trans_eq
    field_simp
  have h := div_eq m w a p δ t q
  rw [radius_eq] at h
  unfold divergence at h
  have hs : t^2/2 ≤ 1/8 := by nlinarith
  linarith only [h,hh,mul_le_mul_of_nonneg_right hs (Momentum.sq_nn (q-p))]

theorem continuous_F (δ t : ℝ) : Continuous (F m δ t w a) := by
  have hf : Continuous (G m δ w) :=
    ((continuous_H _ _).comp (continuous_const.sub continuous_id)).add (continuous_H _ _)
  have hr : Continuous (fun p => radius t p a) := by unfold radius; fun_prop
  exact (hf.const_mul _).add hr

theorem continuous_residual (δ t : ℝ) (hd : 0 < δ) (i : α) :
    Continuous (fun z : (α → ℝ) × (α → ℝ) × (α → ℝ) =>
      residual m δ t z.1 z.2.1 z.2.2 i) := by
  have hp := (H_gradient (m false) hd).2 i
  have hq := (H_gradient (m true) hd).2 i
  exact (Continuous.const_mul (by fun_prop :
    Continuous (fun z : (α → ℝ) × (α → ℝ) × (α → ℝ) => z.2.2 i - z.2.1 i)) _).sub
      (((hp.comp (continuous_fst.sub continuous_snd.snd)).sub
        (hq.comp continuous_snd.snd)).const_mul _)

end BatchMI.Smooth.Split
#print axioms BatchMI.Smooth.Split.div_eq
#print axioms BatchMI.Smooth.Split.upper
