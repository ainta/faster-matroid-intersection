import GridValue

/-!
# From uniform one-coordinate estimates to differentiable paths

We only need real derivatives. A path can change all the scores at
once. Decompose a displacement into its coordinate increments and
apply the one-dimensional mean value theorem to each increment.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α]

@[simp] theorem shift_zero (x : α → ℝ) (i : α) : shift x i 0 = x := by
  simp [shift]

theorem shift_shift (x : α → ℝ) (i : α) (a b : ℝ) :
    shift (shift x i a) i b = shift x i (a+b) := by
  simp [shift,Function.update_idem,add_assoc]

theorem shift_comm (x : α → ℝ) (i j : α) (a b : ℝ) :
    shift (shift x i a) j b = shift (shift x j b) i a := by
  by_cases h : i=j
  · subst j; rw [shift_shift,shift_shift,add_comm]
  simp [shift,h,Ne.symm h,Function.update_comm h]

theorem continuous_shift (i : α) (a : ℝ) :
    Continuous (fun x : α → ℝ => shift x i a) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j
    simp only [shift,Function.update_self]
    fun_prop
  simp only [shift,Function.update_of_ne h]
  fun_prop

theorem shift_limit {X : Type*} {l : Filter X} {x : X → α → ℝ}
    {y : α → ℝ} {s : X → ℝ} (i : α) (h : Tendsto x l (𝓝 y))
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun t => shift (x t) i (s t)) l (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [shift,Function.update_self,add_zero] using
      (tendsto_pi_nhds.mp h i).add hs
  simp only [shift,Function.update_of_ne hji]
  exact tendsto_pi_nhds.mp h j

theorem abs_small {X : Type*} {l : Filter X} {f g : X → ℝ} (h : Tendsto g l (𝓝 0))
    (hf : ∀ x, |f x| ≤ |g x|) : Tendsto f l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) hf
    ((tendsto_zero_iff_abs_tendsto_zero _).mp h)

/-- Uniform error of first-order difference quotients gives both
continuity of the partials and the exact coordinate derivatives. -/
def Partials (F : (α → ℝ) → ℝ) (G : (α → ℝ) → α → ℝ) :=
  ∀ (x : α → ℝ) (i : α), HasDerivAt (fun a => F (shift x i a)) (G x i) 0

variable {F : (α → ℝ) → ℝ} {G : (α → ℝ) → α → ℝ}

theorem partials_of_uniform {C : ℝ} (hc : 0 < C) (hf : Continuous F)
    (he : ∀ (x : α → ℝ) (i : α) (a : ℝ), |a| ≤ 1 →
      |F (shift x i a) - F x - a * G x i| ≤ C*a^2) :
    Partials F G ∧ ∀ i, Continuous (fun x => G x i) := by
  have hh (x : α → ℝ) (i : α) (a : ℝ) (ha : a ≠ 0) (hs : |a| ≤ 1) :
      |(F (shift x i a) - F x)/a - G x i| ≤ C*|a| := by
    rw [div_sub' ha,abs_div,div_le_iff₀ (abs_pos.mpr ha),mul_assoc,
      ← sq,sq_abs]
    exact he x i a hs
  constructor
  · intro x i
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun a : ℝ => C*|a|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun a : ℝ => a) (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ht.abs.const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall (fun _ => dist_nonneg))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with a ha hb
    have hs : |a| ≤ 1 := by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp hb).le
    simpa only [Real.dist_eq,slope_def_field,shift_zero,sub_zero] using hh x i a ha hs
  intro i
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,h⟩ := Metric.mem_uniformity_dist.mp hu
  let a := min 1 (ε/(2*C))
  have ha : 0 < a := by unfold a; positivity
  have hs : |a| ≤ 1 := by rw [abs_of_pos ha]; exact min_le_left _ _
  refine ⟨fun x => (F (shift x i a) - F x)/a,
    ((hf.comp (continuous_shift i a)).sub hf).div_const a,fun x => h ?_⟩
  rw [dist_comm,Real.dist_eq]
  apply (hh x i a ha.ne' hs).trans_lt
  rw [abs_of_pos ha]
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
    (show a ≤ ε/(2*C) from min_le_right _ _)
  linarith

theorem Partials.at_shift (h : Partials F G) (x : α → ℝ) (i : α) (a : ℝ) :
    HasDerivAt (fun t => F (shift x i t)) (G (shift x i a) i) a := by
  have hh := h (shift x i a) i
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [zero_add,shift_shift,shift_zero,add_zero] using hh

theorem path_increment {u v : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt u d a)
    (g : ContinuousAt v a) :
    HasDerivAt (fun t => v t * (u t - u a)) (v a * d) a := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  apply (g.continuousWithinAt.tendsto.mul h).congr'
  apply Eventually.of_forall
  intro t
  simp [slope_def_field,mul_div_assoc]

variable [Fintype α]

theorem Partials.path (h : Partials F G) (hg : ∀ i, Continuous (fun x => G x i))
    {x : ℝ → α → ℝ} {a : ℝ} {v : α → ℝ}
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) a) :
    HasDerivAt (fun t => F (x t)) (∑ i, G (x a) i * v i) a := by
  let y (s : Finset α) (t : ℝ) := fun j => if j ∈ s then x t j else x a j
  have cy (s : Finset α) : Tendsto (y s) (𝓝 a) (𝓝 (x a)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j ∈ s
    · simpa only [y,if_pos hj] using (hx j).continuousAt.tendsto
    simp only [y,if_neg hj]
    exact tendsto_const_nhds
  suffices hs : ∀ s, HasDerivAt (fun t => F (y s t)) (∑ i ∈ s, G (x a) i * v i) a by
    simpa [y] using hs univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [y] using hasDerivAt_const a (F (x a))
  | @insert i s hi ih =>
    let b := fun t => x t i - x a i
    choose z hz he using fun t => segment (h.at_shift (y s t) i) 0 (b t)
    have hb : Tendsto b (𝓝 a) (𝓝 0) := by simpa [b] using (hx i).continuousAt.tendsto.sub_const (x a i)
    have hz' : Tendsto z (𝓝 a) (𝓝 0) := abs_small hb (fun t => by simpa using hz t)
    let r := fun t => G (shift (y s t) i (z t)) i
    have cr : ContinuousAt r a := by
      have eq : z a = 0 := (abs_nonpos_iff.mp (by simpa [b] using hz a))
      have hya : y s a = x a := by ext; simp [y]
      have hr : r a = G (x a) i := by simp [r,eq,hya]
      rw [ContinuousAt,hr]
      exact ((hg i).tendsto _).comp (shift_limit i (cy s) hz')
    have hd := (path_increment (hx i) cr).add ih
    have ra : r a = G (x a) i := tendsto_nhds_unique cr.tendsto
      (((hg i).tendsto _).comp (shift_limit i (cy s) hz'))
    rw [sum_insert hi,← ra]
    apply hd.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro t
    have eq : y (insert i s) t = shift (y s t) i (b t) := by
      ext j
      by_cases hj : j=i
      · subst j; simp [y,shift,b,hi]
      simp [y,shift,hj]
    have ht := he t
    rw [shift_zero,sub_zero] at ht
    simp only [Pi.add_apply,eq]
    exact sub_eq_iff_eq_add.mp ht

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.Partials.path
