import Endpoint

/-! # A two-sided entropy bound without an additive constant

Use natural logarithms and multiply each row entropy by its degree. The
exponential potential from low-cost paths is between one and the number
of labels. Pairing the two inequalities costs just the degree differences
times a logarithm. In particular no stationary distribution is required.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset
open scoped Classical

variable {α : Type*} [Fintype α]
def entropy (A : Network α) :=
  ∑ i, ∑ j, A.w i j * Real.log (A.degree i/A.w i j)

namespace Frame

theorem log_cost {x d u v c : ℝ}
    (hx : 0 ≤ x) (hxd : x ≤ d) (hu : 0 < u) (hv : 0 < v) :
    x*Real.log (d/x) ≤ c*x + x*Real.log u - x*Real.log v +
      d/u*(Real.exp (-c)*v) - x := by
  by_cases h : 0 < x
  · have hd := h.trans_le hxd
    have ht := Real.log_le_sub_one_of_pos
      (show 0 < d/u*(Real.exp (-c)*v)/x by positivity)
    rw [Real.log_div (by positivity) h.ne',
      Real.log_mul (by positivity) (by positivity),Real.log_div hd.ne' hu.ne',
      Real.log_mul (Real.exp_pos _).ne' hv.ne',Real.log_exp] at ht
    have ha := mul_le_mul_of_nonneg_right ht hx
    rw [sub_mul _ 1,div_mul_cancel₀ _ h.ne',one_mul] at ha
    rw [Real.log_div hd.ne' h.ne']
    linarith
  have he := le_antisymm (not_lt.mp h) hx
  have hd := hx.trans hxd
  rw [he]
  simp only [zero_mul,mul_zero,add_zero,zero_add,sub_zero]
  positivity

variable (E : Frame α)

def phi (s : Bool) (i : α) := Real.log (E.total (rate α) s i)

theorem phi_lower (s : Bool) (i : α) : 0 ≤ E.phi s i :=
  Real.log_nonneg (E.total_lower _ _ _)

theorem phi_upper (s : Bool) (i : α) : E.phi s i ≤ Real.log ((Fintype.card α:ℝ)+1) := by
  have : Nonempty α := ⟨i⟩
  exact Real.log_le_log (E.total_pos _ _ _) ((E.total_upper _ rate_pos s i).trans
    (le_add_of_nonneg_right zero_le_one))

theorem row_bound (A : Network α) (s : Bool) (i : α) :
    ∑ j, A.w i j * Real.log (A.degree i/A.w i j) ≤
      rate α * ∑ j, A.w i j * E.fare s i j
      + A.degree i*E.phi s i - ∑ j, A.w i j*E.phi (!s) j := by
  let Q := E.total (rate α)
  have ht : 0 ≤ A.degree i := sum_nonneg (fun j _ => A.pos i j)
  have h₀ (j : α) : A.w i j ≤ A.degree i :=
    single_le_sum (f:=A.w i) (fun k _ => A.pos i k) (mem_univ j)
  have h (j : α) : A.w i j * Real.log (A.degree i/A.w i j) ≤
      rate α*(A.w i j * E.fare s i j) + A.w i j*E.phi s i - A.w i j*E.phi (!s) j +
      A.degree i/Q s i * (Real.exp (-rate α*E.fare s i j)*Q (!s) j) - A.w i j := by
    rw [neg_mul]
    exact (log_cost (c:=rate α*E.fare s i j) (A.pos i j) (h₀ j)
      (E.total_pos (rate α) s i) (E.total_pos (rate α) (!s) j)).trans_eq
      (by unfold phi Q; ring)
  have hh : A.degree i/Q s i * ∑ j, Real.exp (-rate α*E.fare s i j)*Q (!s) j ≤
      A.degree i :=
    (mul_le_mul_of_nonneg_left (E.potential s i)
      (div_nonneg ht (E.total_pos _ s i).le)).trans_eq
      (div_mul_cancel₀ (A.degree i) (E.total_pos _ s i).ne')
  apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  unfold Network.degree at hh ⊢
  linarith only [hh]

theorem whole_bound (A : Network α) (hz : ∀ i, A.w i i = 0) (s : Bool) :
    entropy A ≤ 2*rate α * charge A (E.distance s) +
      ∑ i, A.degree i * (E.phi s i - E.phi (!s) i) := by
  have he : ∑ i, ∑ j, A.w i j*E.phi (!s) j = ∑ i, A.degree i * E.phi (!s) i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Network.degree,sum_mul]
    exact sum_congr rfl (fun j _ => by rw [A.sym j i])
  have hd (i j : α) : A.w i j * E.fare s i j = A.w i j * E.distance s i j := by
    by_cases h : i=j
    · simp [h,hz]
    simp [fare,h]
  apply (sum_le_sum (s:=univ) (fun i _ => E.row_bound A s i)).trans_eq
  simp only [hd,charge,sum_sub_distrib,sum_add_distrib,he,← mul_sum,
    mul_sub (A.degree _) _ _]
  ring

theorem entropy_bound (A B : Network α) (ha : ∀ i, A.w i i = 0) (hb : ∀ i, B.w i i = 0) :
    entropy A + entropy B ≤
      32*Real.log ((Fintype.card α:ℝ)+1) *
        (charge A (E.distance false) + charge B (E.distance true)) +
      Real.log ((Fintype.card α:ℝ)+1) * ∑ i, |A.degree i - B.degree i| := by
  have hh (i : α) :
      A.degree i*(E.phi false i-E.phi true i)+B.degree i*(E.phi true i-E.phi false i) ≤
      Real.log ((Fintype.card α:ℝ)+1)*|A.degree i-B.degree i| := by
    have hp : |E.phi false i - E.phi true i| ≤ Real.log ((Fintype.card α:ℝ)+1) := by
      rw [abs_le]
      constructor <;> linarith [E.phi_lower false i,E.phi_lower true i,
        E.phi_upper false i,E.phi_upper true i]
    calc
      _ = (E.phi false i-E.phi true i)*(A.degree i-B.degree i) := by ring
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have hi := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum] at hi
  have hl := E.whole_bound A ha false
  have hr := E.whole_bound B hb true
  simp only [rate,Bool.not_true,Bool.not_false] at hl hr
  linarith only [hl,hr,hi]

end Frame
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Frame.entropy_bound

