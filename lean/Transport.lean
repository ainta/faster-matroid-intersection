import BumpBound

/-! # Matching the degrees to the actual bit variances

The assumption is a variance bound for every scalar test function on
the labels. The new graph satisfies the degree equalities exactly, has
zero diagonal, and its cost in the given geometry is at most 16 times
the old cost. The result holds for any finite law on bit vectors.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical
variable {Ω α : Type*} [Fintype Ω] [Fintype α]

namespace Law
variable (P : Law Ω)

theorem times (c : ℝ) (f : Ω → ℝ) :
    P.mean (fun o => c*f o) = c*P.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem minus (f g : Ω → ℝ) :
    P.mean (fun o => f o - g o) = P.mean f - P.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem commute (f : Ω → α → ℝ) :
    P.mean (fun o => ∑ i, f o i) = ∑ i, P.mean (fun o => f o i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

def variance (f : Ω → ℝ) := P.mean (fun o => (f o)^2) - (P.mean f)^2

theorem two_copies (f : Ω → ℝ) :
    P.mean (fun o => P.mean (fun t => (f o-f t)^2)) = 2*P.variance f := by
  have h (o : Ω) : P.mean (fun t => (f o-f t)^2) =
      (f o)^2 - (2*P.mean f)*f o + P.mean (fun t => (f t)^2) := by
    simp only [sub_sq,P.add,P.minus,P.times,P.const]
    ring
  simp only [h,P.add,P.minus,P.times,P.const,variance]
  ring

theorem bits {f : Ω → ℝ} (hf : ∀ o, f o = 0 ∨ f o = 1) :
    P.variance f = P.mean f * (1-P.mean f) := by
  have h : (fun o => (f o)^2) = f := by
    funext o
    rcases hf o with h | h <;> simp [h]
  rw [variance,h]
  ring
end Law

theorem variance_test (G : Geometry α) (A : Network α) (P : Law Ω) (X : Ω → α → ℝ)
    (hx : ∀ o i, X o i = 0 ∨ X o i = 1)
    (hv : ∀ f : α → ℝ, P.variance (fun o => ∑ i, f i * X o i) ≤ 2*A.energy f) :
    ∀ p : α → ℝ, ∀ β : ℝ, 0 ≤ β → G.feasible p β →
      ∑ i, p i * (P.mean (fun o => X o i) * (1-P.mean (fun o => X o i))) ≤
        β * (16 * charge A G.cost) := by
  intro p β hb hf
  let F := fun i o => ∑ j, G.bump p β i j * X o j
  have h (o t : Ω) :
      ∑ j, p j * (X o j-X t j)^2 ≤ ∑ i, (F i o-F i t)^2 := by
    have hd (j : α) : |X o j - X t j| = 0 ∨ |X o j - X t j| = 1 := by
      rcases hx o j with h|h <;> rcases hx t j with e|e <;> simp [h,e]
    have he (j : α) : (X o j - X t j)^2 = |X o j - X t j| := by
      rw [← sq_abs]
      rcases hd j with h|h <;> simp [h]
    simp only [he,F]
    simpa only [mul_sub,sum_sub_distrib] using
      G.pointwise (v:=fun j => X o j-X t j) hb hf hd
  have h₁ := P.mono fun o => P.mono (fun t => h o t)
  simp only [P.commute,P.times,P.two_copies] at h₁
  have h₂ : ∑ j, p j * (P.mean (fun o => X o j)*(1-P.mean (fun o => X o j))) ≤
        ∑ i, P.variance (F i) := by
    have he (j : α) : p j * (2*P.variance (fun o => X o j)) =
        2 * (p j * (P.mean (fun o => X o j)*(1-P.mean (fun o => X o j)))) := by
      rw [P.bits (fun o => hx o j)]
      ring
    simp only [he,← mul_sum] at h₁
    linarith
  apply h₂.trans
  calc
    _ ≤ ∑ i, 2*A.energy (G.bump p β i) := sum_le_sum (fun i _ => hv _)
    _ ≤ 2*(8*β*charge A G.cost) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (G.sum_energy A hb hf) (by norm_num)
    _ = _ := by ring

theorem transport (G : Geometry α) (A : Network α) (P : Law Ω) (X : Ω → α → ℝ)
    (hx : ∀ o i, X o i = 0 ∨ X o i = 1)
    (hv : ∀ f : α → ℝ, P.variance (fun o => ∑ i, f i * X o i) ≤ 2*A.energy f) :
    ∃ B : Network α, (∀ i, B.w i i = 0) ∧
      (∀ i, B.degree i = P.mean (fun o => X o i) * (1-P.mean (fun o => X o i))) ∧
      charge B G.cost ≤ 16*charge A G.cost := by
  apply transport_duality G.cost_pos G.cost_sym
  exact variance_test G A P X hx hv

end BatchMI.Smooth
#print axioms BatchMI.Smooth.transport

#print axioms BatchMI.Smooth.variance_test
