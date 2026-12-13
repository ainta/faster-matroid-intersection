import GridNetwork

/-!
# A rounding certificate on finite grids

Use a fixed frame built from the exact sensitivity equations. Its
energy on the finite graphs converges to that on the limiting graphs.
All costs that involve the computed scores are kept separate.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Filter Topology BatchMI.Finite Logistic Scores
open scoped Classical

variable {α S : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]

def Ready (m : Contest α) (z y : α → S → ℝ) (b d : ℝ) :=
  ∀ u v : α → S → ℝ,
    let P := Side.mk (m false) u
    let Q := Side.mk (m true) v
    P.gap Q z y ≤ d ∧
    ∃ (E : Frame α) (A B : Network α), P.tested A z ∧ Q.tested B y ∧
       charge A (E.distance false) + charge B (E.distance true) ≤ b

def fitCost (α : Type*) [Fintype α] (b d : ℝ) :=
  2592*Frame.rate α*b + 20*Real.log ((Fintype.card α:ℝ)+1)*d

theorem fitCost_mono (α : Type*) [Fintype α] {b d r t : ℝ} (h : b ≤ r) (g : d ≤ t) :
    fitCost α b d ≤ fitCost α r t :=
  add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) Frame.rate_nn))
    (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) (Real.log_nonneg (by simp))))

theorem Side.cost_bound (P Q : Side α S) {A B : Network α} {z y : α → S → ℝ}
    {b d : ℝ} (E : Frame α) (hp : P.tested A z) (hq : Q.tested B y)
    (hb : charge A (E.distance false) + charge B (E.distance true) ≤ b)
    (hd : P.gap Q z y ≤ d) :
    P.cost E false A z + Q.cost E true B y ≤ fitCost α b d := by
  apply le_trans _ (fitCost_mono α hb hd)
  have h := E.loss_bound A B (Law.uniform _) (Law.uniform _) (bits P.M z) (bits Q.M y)
    (robust_of_swap _ _ _ hp.1) (robust_of_swap _ _ _ hq.1) hp.2 hq.2
  simp only [Frame.marginal,Law.uniform_mean] at h
  exact h

theorem allowance_mono {b d g ε a b' d' g' ε' : ℝ} (hb : b ≤ b') (hd : d ≤ d')
    (hg : g ≤ g') (he : ε ≤ ε') :
    Side.allowance b d g ε a ≤ Side.allowance b' d' g' ε' a := by
  unfold Side.allowance
  have hh := mul_le_mul_of_nonneg_left
    (show 10*b+4*g+4*ε ≤ 10*b'+4*g'+4*ε' by linarith) (by positivity : 0 ≤ 16/a^2+3)
  linarith

omit [Fintype S] [Nonempty S] in
theorem Side.succeeds.mono {I : Type*} [Fintype I] {P Q : Side α S}
    {x : Side.seed α S I} {d e : ℝ} (h : P.succeeds Q x d) (hd : d ≤ e) :
    P.succeeds Q x e := by
  intro R L T U hh B C hb hc
  have hu := h R L T U hh B C hb hc
  exact ⟨hu.1,hu.2.1,hu.2.2.trans hd⟩

theorem Ready.apply {I : Type*} [Fintype I] {m : Contest α} {z y : α → S → ℝ}
    {b d g ε a : ℝ} (h : Ready m z y b d) (hm : Shared m)
    {u v : α → S → ℝ} {c e : α → ℝ} {x : Side.seed α S I}
    (he : ε ≤ 1/8) (ha : 0 < a) (ha' : a ≤ 1)
    (hu : Rule.threshold_prob u c a) (hv : Rule.threshold_prob v e a)
    (hg : (Side.mk (m false) u).movement z + (Side.mk (m true) v).movement y ≤ g)
    (ht : (Side.mk (m false) u).trained (Side.mk (m true) v) x ε) :
    (Side.mk (m false) u).succeeds (Side.mk (m true) v) x
      (Side.allowance (fitCost α b d) d g (Fintype.card α*ε) a) := by
  obtain ⟨J,hJ⟩ := hm
  have hr := (hJ false).2.symm.trans (hJ true).2
  obtain ⟨hd,E,A,B,hp,hq,hb⟩ := h u v
  have hk := Side.cost_bound ⟨m false,u⟩ ⟨m true,v⟩ E hp hq hb hd
  have H := Side.repair (P:=⟨m false,u⟩) (Q:=⟨m true,v⟩) (x:=x) (a:=a) (ε:=ε)
    (b:=fitCost α b d) (z:=z) (w:=y) (A:=A) (B:=B) (c:=c) (d:=e) E he ha ha' hu hv hp hq hr hk ht
  exact Side.succeeds.mono H (allowance_mono (a:=a) le_rfl hd hg le_rfl)

namespace Split

def gapCap (α : Type*) [Fintype α] (t : ℝ) (i : ℕ) :=
  65*((i:ℝ)+1)*Fintype.card α*t + 1

variable (m : Contest α) (w : α → ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)

include ht ht' in
theorem gap_small (hm : Shared m) (hw : Cube w) (i : ℕ) :
    (∑ j, |gap m (scale i) w (center m t w (i+1)) j|) < gapCap α t i := by
  let g := gap m (scale i) w (center m t w (i+1))
  have h : Momentum.sq g ≤ 32*((i:ℝ)+1)*Fintype.card α*(4*t^2) :=
    (exact_path m w ht ht' hm hw i).1
  have hs : 2*t*∑ j, |g j| ≤ (Fintype.card α:ℝ)*t^2 + Momentum.sq g := by
    rw [mul_sum,Momentum.sq,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    nlinarith only [sq_nonneg (t-|g j|),sq_abs (g j)]
  change (∑ j, |g j|) < _
  unfold gapCap
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*t by positivity)
  have hj : 0 ≤ (i:ℝ)*Fintype.card α*t^2 := by positivity
  linarith only [hs,h,hj,ht,show 0 ≤ (Fintype.card α:ℝ)*t^2 by positivity]

def ideal (t : ℝ) (i : ℕ) (w : α → ℝ) (N : ℕ) (s : Bool) :=
  scores N (scale i) (if s then center m t w (i+1) else w-center m t w (i+1))

include ht ht' in
theorem grid_ready (hm : Shared m) (hw : Cube w) (i : ℕ) {b : ℝ}
    (hb : traceBound m ht i w ≤ b) :
    ∀ᶠ N in fine, Ready m (ideal m t i w N false) (ideal m t i w N true)
      (b+1) (gapCap α t i) := by
  let p := center m t w (i+1)
  let A := left m t w i
  let B := right m t w i
  let E := A.vectors B (tau_pos ht)
  have hc : charge A (E.distance false) + charge B (E.distance true) < b+1 := by
    have h (j : α) : (A.plus B).degree j ≤ 1 := by
      have he : (A.plus B).degree j = A.degree j + B.degree j := by
        simp [Network.degree,Network.plus,sum_add_distrib]
      have hl : A.degree j ≤ 1/4 := graph_quarter _ _ _ _
      have hr : B.degree j ≤ 1/4 := graph_quarter _ _ _ _
      linarith
    unfold E
    rw [Network.left_charge,Network.right_charge,← sum_add_distrib]
    exact (Network.multiscale_trace (left m t w) (right m t w) (tau_pos ht) i h).trans_lt
      (hb.trans_lt (lt_add_one _))
  have hs := ((to_charge (m false) (scale_pos i) (w-p) (E.distance false)).add
    (to_charge (m true) (scale_pos i) p (E.distance true))).eventually_lt_const hc
  have hg := (tendsto_finsetSum univ fun j _ => ((to_prob (m false) (scale i) (w-p) j).sub
      (to_prob (m true) (scale i) p j)).abs).eventually_lt_const (gap_small m w ht ht' hm hw i)
  filter_upwards [hs,hg,finite_tested (m false) (scale_pos i) (w-p),
    finite_tested (m true) (scale_pos i) p] with N he hd hl hr
  intro u v
  exact ⟨hd.le,E,_,_,hl u,hr v,he.le⟩

end Split
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Split.grid_ready
#print axioms BatchMI.Smooth.Ready.apply
