import Repair

/-! # One accelerated update for an inexact gradient

Divide the objective by S, so the lower curvature is t² (t = α)
and the upper curvature is at most 3/4. The computation uses finite
sums of real scalars. The two nonnegative savings control the movement
of the samples in addition to giving the contraction.
-/

noncomputable section
namespace BatchMI.Smooth.Momentum
open Finset

variable {ι : Type*} [Fintype ι]

def sq (d : ι → ℝ) := ∑ i, d i ^ 2
def ip (d u : ι → ℝ) := ∑ i, d i * u i

theorem sq_nn (d : ι → ℝ) : 0 ≤ sq d := sum_nonneg (fun _ _ => sq_nonneg _)

def offset (t v y p d : ℝ) := t*((1-t)*v+t*y-p)-d

theorem component (t u v y p d : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hy : (1+t)*y = u+t*v) :
    (offset t v y p d)^2/2 ≤
        (1-t)*((t*(v-p))^2/2)+t*((t*(p-y))^2/2)
        +t*(d*(p-y))+(1-t)*(d*(u-y))+d^2/2 := by
  have hu : u = (1+t)*y-t*v := by linarith
  rw [hu]
  unfold offset
  have hs := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (t*(v-y)))
  linarith only [hs]

theorem perturb (t a e : ℝ) :
    t*((a-e)^2/2) ≤ t*(1+t/2)*(a^2/2) + (1+t/2)*e^2 := by
  linarith only [sq_nonneg (t*a+2*e)]

theorem gradient_scalar (d g : ℝ) :
    -d*g + 3/8*g^2 + g^2/8 = (g-d)^2/2 - d^2/2 := by ring

def radius (t : ℝ) (u p : ι → ℝ) := ∑ i, (t*(u i - p i))^2/2
def intermediate (t : ℝ) (v y p d : ι → ℝ) := ∑ i, (offset t (v i) (y i) (p i) (d i))^2/2
def divergence (f : (ι → ℝ) → ℝ) (u y d : ι → ℝ) :=
  f u - f y - ip d (u-y)
def potential (f : (ι → ℝ) → ℝ) (t : ℝ) (p u v : ι → ℝ) :=
  f u - f p + radius t v p

theorem radius_nn (t : ℝ) (u p : ι → ℝ) : 0 ≤ radius t u p :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

theorem potential_nn (f : (ι → ℝ) → ℝ) (t : ℝ) (p u v : ι → ℝ) (hp : f p ≤ f u) :
    0 ≤ potential f t p u v := add_nonneg (sub_nonneg.mpr hp) (radius_nn _ _ _)

theorem sum_div (g : ι → ℝ) (r : ℝ) : (∑ i, g i)/r = ∑ i, g i / r := by
  simp only [div_eq_mul_inv, sum_mul]

theorem energy_step (t : ℝ) (u v y p d : ι → ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hy : ∀ i, (1+t)*y i = u i+t*v i) :
    intermediate t v y p d ≤ (1-t)*radius t v p + t*radius t p y +
      t*ip d (p-y) + (1-t)*ip d (u-y)+sq d/2 := by
  unfold intermediate radius ip sq
  simp only [mul_sum,sum_div,← sum_add_distrib,Pi.sub_apply]
  exact sum_le_sum fun i _ => component t (u i) (v i) (y i) (p i) (d i) ht ht' (hy i)

theorem error_step (t : ℝ) (v v' y p d g : ι → ℝ)
    (hv : ∀ i, t*v' i = t*((1-t)*v i+t*y i)-g i) :
    t*radius t v' p ≤ t*(1+t/2)*intermediate t v y p d + (1+t/2)*sq (g-d) := by
  unfold radius intermediate sq
  simp only [mul_sum,← sum_add_distrib,Pi.sub_apply]
  apply sum_le_sum
  intro i _
  have hx : t*(v' i-p i) = offset t (v i) (y i) (p i) (d i)-(g i-d i) := by
    unfold offset
    linarith only [hv i]
  rw [hx]
  exact perturb _ _ _

theorem gradient_step (d g : ι → ℝ) :
    -ip d g + 3/8*sq g + sq g/8 = sq (g-d)/2 - sq d/2 := by
  unfold ip sq
  simp only [mul_sum,sum_div,← sum_neg_distrib,← sum_add_distrib,← sum_sub_distrib,Pi.sub_apply]
  apply sum_congr rfl
  intro i _
  rw [← neg_mul]
  exact gradient_scalar _ _

/-- The exact price minimizer is p. The extrapolation is y, the
old points are u and v, and their replacements are u' and v'. -/
structure Update (f : (ι → ℝ) → ℝ) (t : ℝ) (p u v y d g u' v' : ι → ℝ) : Prop where
  scale_pos : 0 < t
  scale_max : t ≤ 1/2
  mix : ∀ i, (1+t)*y i = u i+t*v i
  first : u' = y-g
  second : ∀ i, t*v' i = t*((1-t)*v i+t*y i)-g i
  optimum : ∀ x, f p ≤ f x
  lower : ∀ x, f y + ip d (x-y) + radius t x y ≤ f x
  upper : ∀ x, f x ≤ f y + ip d (x-y) + 3/8*sq (x-y)

variable {f : (ι → ℝ) → ℝ} {t : ℝ} {p u v y d g u' v' : ι → ℝ}

def saved (f : (ι → ℝ) → ℝ) (t : ℝ) (u y d g : ι → ℝ) :=
  (1-t)*divergence f u y d + sq g/8

theorem Update.div_nn (h : Update f t p u v y d g u' v') (x : ι → ℝ) :
    0 ≤ divergence f x y d := by
  unfold divergence
  linarith [h.lower x,radius_nn t x y]

theorem Update.norm_eq (h : Update f t p u v y d g u' v') :
    sq (u'-y) = sq g ∧ ip d (u'-y) = -ip d g := by
  have he : u'-y = -g := by rw [h.first]; abel
  simp only [he,sq,ip,Pi.neg_apply,neg_sq,mul_neg,sum_neg_distrib,and_self]

theorem Update.inter (h : Update f t p u v y d g u' v') :
    f u' - f p + intermediate t v y p d + saved f t u y d g ≤
      (1-t)*potential f t p u v + sq (g-d)/2 := by
  have hx := h.upper u'
  rw [h.norm_eq.1,h.norm_eq.2] at hx
  have hstep := energy_step t u v y p d h.scale_pos.le (by linarith [h.scale_max]) h.mix
  have hp := mul_le_mul_of_nonneg_left (h.lower p) h.scale_pos.le
  unfold potential saved divergence
  linarith only [hx,hstep,hp,gradient_step d g]


theorem absorb (A P V B E t : ℝ)
    (h : A + B ≤ (1-t)*P+E/2)
    (he : t*V ≤ t*(1+t/2)*B+(1+t/2)*E)
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hn : 0 ≤ E) :
    A + V ≤ (1-t/2)*P+(2/t)*E := by
  have h1 : t*(1+t/2)*(1-t) ≤ t*(1-t/2) := by
    nlinarith [mul_nonneg ht.le (sq_nonneg t)]
  have h2 : t*(1+t/2)/2+(1+t/2) ≤ 2 := by nlinarith
  have h3 : 0 ≤ t*(1+t/2) := by positivity
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add t ((1-t/2)*P),← mul_assoc t (2/t),show t*(2/t)=2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left h h3,he, mul_le_mul_of_nonneg_right h1 hp,
    mul_le_mul_of_nonneg_right h2 hn,mul_nonneg (sq_nonneg t) ha]

theorem Update.contraction (h : Update f t p u v y d g u' v') :
    potential f t p u' v' + saved f t u y d g ≤
    (1-t/2)*potential f t p u v + (2/t)*sq (g-d) := by
  have hx : 0 ≤ f u' - f p + saved f t u y d g := by
    unfold saved
    exact add_nonneg (sub_nonneg.mpr (h.optimum _))
      (add_nonneg (mul_nonneg (by linarith [h.scale_max]) (h.div_nn _))
        (div_nonneg (sq_nn g) (by norm_num)))
  have hi : f u'-f p + saved f t u y d g + intermediate t v y p d ≤
     (1-t)*potential f t p u v + sq (g-d)/2 := by
    linarith only [h.inter]
  have hb := absorb _ _ _ _ _ _ hi (error_step t v v' y p d g h.second)
    h.scale_pos h.scale_max hx (potential_nn _ _ _ _ _ (h.optimum _)) (sq_nn _)
  unfold potential at hb ⊢
  linarith only [hb]

theorem Update.saved_nonneg (h : Update f t p u v y d g u' v') :
    0 ≤ saved f t u y d g := by
  unfold saved
  exact add_nonneg (mul_nonneg (by linarith [h.scale_max]) (h.div_nn _))
    (div_nonneg (sq_nn _) (by norm_num))

theorem Update.motion (h : Update f t p u v y d g u' v') :
    divergence f u y d + divergence f u' y d ≤ 3 * saved f t u y d g := by
  have hx := h.upper u'
  rw [h.norm_eq.1] at hx
  have he : divergence f u' y d ≤ 3/8*sq g := by
    unfold divergence
    linarith only [hx]
  unfold saved
  nlinarith [h.div_nn u,h.scale_max]

theorem run {r T : ℕ} {z : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (hz : 0 ≤ z) (u v y d g : ℕ → ι → ℝ)
    (ho : ∀ x, f p ≤ f x)
    (hs : ∀ i < T, Update f t p (u i) (v i) (y i) (d i) (g i) (u (i+1)) (v (i+1)))
    (he : ∀ i < T, sq (g i-d i) ≤ z)
    (hr : r ≤ T) :
    let P := fun i => potential f t p (u i) (v i)
    (P r ≤ (1-t/2)^r*P 0+4*z/t^2) ∧
    (P r + ∑ i ∈ range r, saved f t (u i) (y i) (d i) (g i) ≤ P 0 + r*((2/t)*z)) := by
  intro P
  induction r with
  | zero =>
    simp only [pow_zero,one_mul, range_zero,sum_empty, Nat.cast_zero,zero_mul,add_zero]
    exact ⟨le_add_of_nonneg_right (by positivity),le_rfl⟩
  | succ r ih =>
    have hru : r < T := by omega
    obtain ⟨hi,hj⟩ := ih hru.le
    have hp : 0 ≤ 1-t/2 := by linarith
    have hstep : P (r+1) + saved f t (u r) (y r) (d r) (g r) ≤
        (1-t/2)*P r + (2/t)*z := (hs r hru).contraction.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (he r hru) (by positivity)))
    constructor
    · rw [pow_succ]
      have heq : (1-t/2)*(4*z/t^2)+(2/t)*z = 4*z/t^2 := by field_simp; ring
      linarith only [mul_le_mul_of_nonneg_left hi hp,(hs r hru).saved_nonneg,hstep,heq]
    rw [sum_range_succ,Nat.cast_succ]
    have hpn : 0 ≤ P r := potential_nn _ _ _ _ _ (ho _)
    linarith only [hj,hstep,mul_nonneg ht.le hpn]

end BatchMI.Smooth.Momentum

#print axioms BatchMI.Smooth.Momentum.Update.contraction
#print axioms BatchMI.Smooth.Momentum.Update.motion
#print axioms BatchMI.Smooth.Momentum.run

