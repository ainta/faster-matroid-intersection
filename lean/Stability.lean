import Price
import Response

/-!
# Continuity and first variations of the optimizing prices

A candidate displacement which solves the linearized equations makes
the residual vanish to first order. The same maximum principle used
for the optimizer transfers this estimate to the price itself.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Filter Topology Logistic
open scoped Classical

variable {α : Type*} [Fintype α]

theorem zero_of_residual {X : Type*} {l : Filter X} {f : X → ℝ} {R : X → α → ℝ}
    {τ : ℝ} (ht : 0 < τ) (hz : ∀ i, Tendsto (fun x => R x i) l (𝓝 0))
    (h : ∀ᶠ x in l, ∀ r, (∀ j, |R x j| ≤ τ*r) → |f x| ≤ r) :
    Tendsto f l (𝓝 0) := by
  have hh : Tendsto (fun x => (∑ j, |R x j|)/τ) l (𝓝 0) := by
    simpa only [abs_zero,sum_const_zero,zero_div] using
      (tendsto_finsetSum univ (fun j _ => (hz j).abs)).div_const τ
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ => abs_nonneg _))
  filter_upwards [h] with x hx
  apply hx
  intro j
  rw [mul_div_cancel₀ _ ht.ne']
  exact single_le_sum (f:=fun j => |R x j|) (fun _ _ => abs_nonneg _) (mem_univ j)

namespace Network

variable {τ : ℝ} (A : Network α)
theorem solve_err (ht : 0 < τ) (b u : α → ℝ) {r : ℝ}
    (h : ∀ i, |b i - A.reg τ u i| ≤ τ*r) (i : α) :
    |A.solve ht b i - u i| ≤ r := by
  let v := A.solve ht b - u
  have hv : A.reg τ v = b - A.reg τ u := by rw [show v = _ - u from rfl,map_sub,solve_eq]
  have c : A.reg τ (fun _ => r) = fun _ => τ*r := by ext; simp [reg_apply,lap]
  have h₁ : ∀ j, 0 ≤ A.reg τ ((fun _ => r)-v) j := by
    intro j
    rw [map_sub,c,hv, Pi.sub_apply, Pi.sub_apply]
    exact sub_nonneg.mpr (abs_le.mp (h j)).2
  have h₂ : ∀ j, 0 ≤ A.reg τ ((fun _ => r)+v) j := by
    intro j
    rw [map_add,c,hv, Pi.add_apply, Pi.sub_apply]
    linarith [(abs_le.mp (h j)).1]
  change |v i| ≤ _
  exact abs_le.mpr ⟨by
    have := A.reg_nonneg ht h₂ i
    simp only [Pi.add_apply] at this
    linarith, sub_nonneg.mp (A.reg_nonneg ht h₁ i)⟩

variable {X : Type*} [TopologicalSpace X] {K L : X → Network α}
    {v : X → α → ℝ}

def ContinuousWeights (K : X → Network α) :=
  ∀ i j, Continuous (fun x => (K x).w i j)

omit [Fintype α] in
theorem ContinuousWeights.plus (ha : ContinuousWeights K) (hb : ContinuousWeights L) :
    ContinuousWeights (fun x => (K x).plus (L x)) :=
  fun i j => (ha i j).add (hb i j)

theorem ContinuousWeights.lap (ha : ContinuousWeights K) (u : α → ℝ) (i : α) :
    Continuous (fun x => (K x).lap u i) :=
  continuous_finsetSum _ fun j _ => (ha i j).mul_const _

theorem ContinuousWeights.solve (ha : ContinuousWeights K) (ht : 0 < τ)
    (hv : Continuous v) : Continuous (fun x => (K x).solve ht (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro i
  let u := (K a).solve ht (v a)
  let R := fun x => v x - (K x).reg τ u
  have hh (j) : Tendsto (fun x => R x j) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun x => R x j) := ((continuous_apply j).comp hv).sub
      ((ha.lap u j).add continuous_const)
    have hz : R a = 0 := by simp [R,u,solve_eq]
    simpa only [hz,Pi.zero_apply] using hc.tendsto a
  rw [← tendsto_sub_nhds_zero_iff]
  exact zero_of_residual ht hh (Eventually.of_forall (fun x _ h =>
    (K x).solve_err ht (v x) u h i))

theorem ContinuousWeights.response (ha : ContinuousWeights K) (hb : ContinuousWeights L)
    (ht : 0 < τ) (j : α) (hv : Continuous v) :
    Continuous (fun x => (K x).response (L x) ht j (v x)) :=
  (ha.plus hb).solve ht (continuous_pi (fun i =>
    (ha.lap (unit j) i).add (((continuous_apply i).comp hv).const_mul _)))

theorem response_eq (B : Network α) (ht : 0 < τ) (j : α) (u : α → ℝ) (i : α) :
    A.lap (A.response B ht j u) i + B.lap (A.response B ht j u) i +
        τ * A.response B ht j u i = A.lap (unit j) i + τ*u i := by
  rw [← lap_plus]
  exact congrFun ((A.plus B).solve_eq ht (fun k => A.lap (unit j) k + τ*u k)) i

end Network

namespace Split
variable [LinearOrder α] (m : Contest α) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2)
include hd ht ht'

theorem price_continuous {X : Type*} [TopologicalSpace X] {w a : X → α → ℝ}
    (hw : Continuous w) (ha : Continuous a) :
    Continuous (fun x => price m δ t (w x) (a x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro i
  let p := price m δ t (w x) (a x)
  have hh (j) : Tendsto (fun z => residual m δ t (w z) (a z) p j) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z => residual m δ t (w z) (a z) p j) :=
      (continuous_residual m δ t hd j).comp (hw.prodMk (ha.prodMk continuous_const))
    have hz : residual m δ t (w x) (a x) p = 0 := root m _ _ hd ht ht'
    simpa only [hz,Pi.zero_apply] using hc.tendsto x
  rw [← tendsto_sub_nhds_zero_iff]
  exact zero_of_residual (τ:=4*t^2) (by positivity) hh (Eventually.of_forall
    (fun z _ h => by rw [abs_sub_comm]; exact price_error m _ _ hd ht ht' p h i))

variable {w a : ℝ → α → ℝ} {v : α → ℝ} {s : ℝ} {j : α}

theorem price_velocity (hw : Velocity w (Network.unit j) s) (ha : Velocity a v s) :
    let p := price m δ t (w s) (a s)
    let A := graph (m false) hd (w s - p)
    let B := graph (m true) hd p
    Velocity (fun z => price m δ t (w z) (a z))
      (A.response B (τ:=4*t^2) (by positivity) j v) s := by
  intro p A B
  have hτ : 0 < 4*t^2 := by positivity
  let u := A.response B hτ j v
  let b := fun z i => p i + (z-s) * u i
  have hb : b s = p := by ext; simp [b]
  have hv : Velocity b u s := by
    intro i
    simpa only [one_mul] using (((hasDerivAt_id' s).sub_const s).mul_const (u i)).const_add (p i)
  let R := fun z => residual m δ t (w z) (a z) (b z)
  have hz : R s = 0 := by unfold R; rw [hb]; exact root m _ _ hd ht ht'
  have hr (i) : HasDerivAt (fun z => R z i) 0 s := by
    have hl : Velocity (fun z => w z - b z) (fun k => Network.unit j k - u k) s :=
      fun k => (hw k).sub (hv k)
    have hl' := prob_path (m false) hd hl i
    have hr' := prob_path (m true) hd hv i
    rw [hb,Network.lap_sub] at hl'
    rw [hb] at hr'
    have he : 4*t^2 * (u i - v i) -
        δ*((A.lap (Network.unit j) i - A.lap u i) / δ - B.lap u i / δ) = 0 := by
      rw [← sub_div,mul_div_cancel₀ _ hd.ne']
      have h : A.lap u i + B.lap u i + 4*t^2*u i =
          A.lap (Network.unit j) i + 4*t^2*v i := A.response_eq B hτ j v i
      linarith
    rw [← he]
    exact (((hv i).sub (ha i)).const_mul _).sub ((hl'.sub hr').const_mul _)
  intro i
  rw [hasDerivAt_iff_tendsto_slope,← tendsto_sub_nhds_zero_iff]
  apply zero_of_residual hτ (R:=fun z k => slope (fun x => R x k) s z)
    (fun k => (hr k).tendsto_slope)
  filter_upwards [self_mem_nhdsWithin] with z hne
  intro r h
  have hh (k) : |R z k| ≤ 4*t^2*(r*|z-s|) := by
    have hk := h k
    rw [slope_def_field,hz,Pi.zero_apply,sub_zero,abs_div,
      div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)),mul_assoc] at hk
    exact hk
  have he := price_error m (w z) (a z) hd ht ht' (b z) hh i
  rw [slope_def_field,div_sub' (sub_ne_zero.mpr hne),abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  change |price m δ t (w z) (a z) i - p i - (z-s)*u i| ≤ _
  rw [sub_sub,abs_sub_comm]
  exact he

end Split
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Split.price_velocity
#print axioms BatchMI.Smooth.Network.ContinuousWeights.response
