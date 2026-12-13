import Coordinate

/-! # Symmetry by taking the two differences around a rectangle -/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α]
variable {F : (α → ℝ) → ℝ} {G : (α → ℝ) → α → ℝ}
variable {A : (α → ℝ) → α → α → ℝ}

def rect (F : (α → ℝ) → ℝ) (x : α → ℝ) (i j : α) (h : ℝ) :=
  F (shift (shift x i h) j h) - F (shift x i h) - (F (shift x j h) - F x)

theorem rect_eq (hf : Partials F G) (hg : ∀ i, Partials (fun x => G x i) (fun x => A x i))
    (x : α → ℝ) (i j : α) (h : ℝ) :
    ∃ a b : ℝ, |a| ≤ |h| ∧ |b| ≤ |h| ∧
      rect F x i j h = A (shift (shift x i a) j b) i j * h^2 := by
  have h₁ (t : ℝ) := (hf.at_shift (shift x j h) i t).sub (hf.at_shift x i t)
  obtain ⟨a,ha,he⟩ := segment h₁ 0 h
  obtain ⟨b,hb,hd⟩ := segment ((hg i).at_shift (shift x i a) j) 0 h
  simp only [Pi.sub_apply,sub_zero,shift_zero] at ha he hb hd
  rw [shift_comm x j i h h,shift_comm x j i h a,hd] at he
  exact ⟨a,b,ha,hb,he.trans (by ring)⟩

theorem rect_limit (hf : Partials F G) (hg : ∀ i, Partials (fun x => G x i) (fun x => A x i))
    (ha : ∀ i j, Continuous (fun x => A x i j))
    (x : α → ℝ) (i j : α) :
    Tendsto (fun h => rect F x i j h / h^2) (𝓝[≠] (0:ℝ)) (𝓝 (A x i j)) := by
  choose a b h₁ h₂ he using rect_eq hf hg x i j
  have hz : Tendsto (fun t : ℝ => t) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := shift_limit j (shift_limit i (tendsto_const_nhds (x:=x)) (abs_small hz h₁))
    (abs_small hz h₂)
  apply (((ha i j).tendsto x).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  simp only [Function.comp_apply,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hh)]

theorem mixed_symm (hf : Partials F G) (hg : ∀ i, Partials (fun x => G x i) (fun x => A x i))
    (ha : ∀ i j, Continuous (fun x => A x i j)) (x : α → ℝ) (i j : α) :
    A x i j = A x j i := by
  apply tendsto_nhds_unique (rect_limit hf hg ha x i j)
  apply (rect_limit hf hg ha x j i).congr'
  apply Eventually.of_forall
  intro h
  dsimp only [rect]
  rw [shift_comm x j i]
  ring

variable [Fintype α] (M : Rank α) {δ : ℝ}

theorem continuous_H (δ : ℝ) : Continuous (H M δ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : Tendsto (fun y : α → ℝ => ∑ i, |y i - x i|) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : α → ℝ => ∑ i, |y i - x i|) by fun_prop).tendsto x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by
    rw [Real.dist_eq]; exact H_lip M δ y x) h

theorem mass_shift_bound (hd : 0 < δ) (x : α → ℝ) (i j : α) (a : ℝ) (ha : |a| ≤ 1) :
    |prob M δ (shift x j a) i - prob M δ x i| ≤ |a| * (1/δ^2 + 1/δ) := by
  let u := a/δ * signed M δ x i j
  have h₁ : |u| ≤ |a|/δ := by
    unfold u
    rw [abs_mul,abs_div,abs_of_pos hd]
    exact mul_le_of_le_one_right (by positivity) ((signed_bound M δ x i j).trans (by norm_num))
  have h₂ : (a/δ)^2 ≤ |a|/δ^2 := by
    rw [div_pow,← sq_abs a,sq]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ha) (sq_nonneg _)
  have h₃ := prob_step M x hd i j a
  have h₄ := abs_sub_le (prob M δ (shift x j a) i - prob M δ x i) u 0
  rw [sub_zero,sub_zero] at h₄
  exact h₄.trans ((add_le_add (h₃.trans h₂) h₁).trans_eq (by ring))

theorem H_gradient (hd : 0 < δ) :
    Partials (H M δ) (prob M δ) ∧ ∀ i, Continuous (fun x => prob M δ x i) := by
  apply partials_of_uniform (C:=1/δ^2+1/δ) (by positivity) (continuous_H M δ)
  intro x i a ha
  obtain ⟨hl,hu⟩ := prob_coord M δ x i a
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  apply (sub_le_sub hu (le_refl (a * prob M δ x i))).trans
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (mass_shift_bound M hd x i i a ha) (abs_nonneg _)).trans_eq
  rw [← mul_assoc,← sq,sq_abs,mul_comm]

theorem mass_gradient (hd : 0 < δ) (i : α) :
    Partials (fun x => prob M δ x i) (fun x j => signed M δ x i j / δ) ∧
    ∀ j, Continuous (fun x => signed M δ x i j / δ) := by
  apply partials_of_uniform (C:=1/δ^2) (by positivity) ((H_gradient M hd).2 i)
  intro x j a _
  rw [show a*(signed M δ x i j/δ) = a/δ*signed M δ x i j by ring]
  exact (prob_step M x hd i j a).trans_eq (by ring)

theorem signed_symm (hd : 0 < δ) (x : α → ℝ) (i j : α) :
    signed M δ x i j = signed M δ x j i := by
  apply (div_left_inj' hd.ne').mp
  exact mixed_symm (A:=fun x i j => signed M δ x i j / δ) (H_gradient M hd).1
    (fun k => (mass_gradient M hd k).1) (fun k => (mass_gradient M hd k).2) x i j

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.H_gradient
#print axioms BatchMI.Smooth.Logistic.signed_symm
