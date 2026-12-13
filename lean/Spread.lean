import Couple

/-! # Independent discretized scores: probability of a lost label

The single-coordinate test can succeed only in an interval of width b.
For a grid-quantile noise law it suffices to bound the probability of
each interval with a small allowance for endpoint masses.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

namespace Law
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := 1/(Fintype.card Ω:ℝ)
  pos _ := by positivity
  total := by
    have h : (Fintype.card Ω:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [h]

theorem uniform_mean (f : Ω → ℝ) : (uniform Ω).mean f = avg f := by
  simp only [mean,uniform,avg,← mul_sum]
  ring

theorem uniform_prob (P : Ω → Prop) : (uniform Ω).prob P = pr P := uniform_mean _

end Law

namespace Scores
variable {α S : Type*} [LinearOrder α] [Fintype α] [Fintype S] [Nonempty S]

def independent_noise (z : α → S → ℝ) (o : α → S) (i : α) := z i (o i)

def spread (z : α → S → ℝ) (δ e : ℝ) :=
  ∀ i a b, 0 ≤ b → pr (fun t => a ≤ z i t ∧ z i t ≤ a+b) ≤ b/δ+e

omit [Fintype S] [Nonempty S] in
theorem narrow (M : Rank α) (y : α → ℝ) (z : α → S → ℝ)
    (b : ℝ) (o : α → S) (i : α) {u v : S}
    (hu : i ∈ lost M (y + independent_noise z (Function.update o i u)) b)
    (hv : i ∈ lost M (y + independent_noise z (Function.update o i v)) b) :
    z i v ≤ z i u + b := by
  by_contra! h
  apply ((lost_iff _ _ _ _).mp hv).2
  apply stay M ((lost_iff _ _ _ _).mp hu).1
  · simp only [Pi.add_apply,independent_noise,Function.update_self,lower,mem_singleton,
      flag_yes trivial,mul_one]
    linarith
  intro j hn
  simp [lower,independent_noise,hn]

theorem hazard_bound (M : Rank α) (y : α → ℝ) (z : α → S → ℝ) {δ e : ℝ}
    (hd : 0 < δ) (he : 0 ≤ e) (h : spread z δ e) :
    hazard M (Law.uniform (α → S)) (independent_noise z) y δ e := by
  intro b hb i
  let F := fun o => i ∈ lost M (y+independent_noise z o) b
  rw [Law.uniform_prob]
  have hh : pr F = avg (fun o : α → S => pr (fun t => F (Function.update o i t))) := by
    have ht := pr_replace i (fun _ : S => True) F
    simp only [true_and,pr_prod] at ht
    rw [ht]
    exact avg_comm (fun t (o : α → S) => flag (F (Function.update o i t)))
  rw [hh]
  apply avg_le
  intro o
  let A := univ.filter fun t => F (Function.update o i t)
  rcases A.eq_empty_or_nonempty with ht | ht
  · have heq : (fun t => F (Function.update o i t)) = fun _ => False := by
      funext t
      simp only [eq_iff_iff,iff_false]
      intro h
      have hu : t ∈ A := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [ht] at hu
    rw [heq,pr_def]
    simp only [filter_false,card_empty,Nat.cast_zero,zero_div]
    positivity
  obtain ⟨u,hu,hmin⟩ := A.exists_min_image (z i) ht
  apply le_trans _ (h i (z i u) b hb)
  apply pr_mono
  intro v hv
  exact ⟨hmin v (mem_filter.mpr ⟨mem_univ v,hv⟩),
    narrow M y z b o i (mem_filter.mp hu).2 hv⟩

theorem coupled_grid [Nonempty α] (M : Rank α) (x y : α → ℝ)
    (z : α → S → ℝ) {δ e : ℝ} (hd : 0 < δ) (he : 0 ≤ e) (h : spread z δ e) :
    let P := Law.uniform (α → S)
    let Z := independent_noise z
    δ*(changes M P Z x y)^2 ≤ 8*Fintype.card α*loss M P Z x y +
      2*δ*(Fintype.card α*e)^2 :=
  mean_square M _ _ _ _ hd (hazard_bound M y z hd he h)

end Scores
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Scores.hazard_bound
#print axioms BatchMI.Smooth.Scores.coupled_grid

