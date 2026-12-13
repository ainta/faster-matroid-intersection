import RoundData

/-! # From response matrices to an independent set

This combines the finite product probability estimates, matched
predictors, fitting, correlated choices and both rank repairs. The
explicit hypotheses concern resampling and degree for the ideal
scores, and the two-label winner and loser probabilities for the
computed scores. The concentration bound covers every admissible
proposal and every pair of final restricted bases at once.
-/
noncomputable section
namespace BatchMI.Smooth.Side
open Finset BatchMI.Finite Scores
open scoped Classical

variable {α S I : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]
  [Fintype I] [Nonempty I]
variable (P Q : Side α S)

def allowance (B D G nε a : ℝ) :=
  (16/a^2+3)*(10*B+4*G+4*nε)+2*G+4*nε+2*D

def succeeds (x : seed α S I) (d : ℝ) :=
  ∀ (R L : Rule α) (T U : Finset α), P.proposal Q x R L T U →
    ∀ B C, Residual P.M ∅ T B → Residual Q.M ∅ U C →
      P.M.Indep (B ∩ C) ∧ Q.M.Indep (B ∩ C) ∧
      (P.M.r univ:ℝ) - (B ∩ C).card ≤ d

variable {P Q} {a ε τ b : ℝ} {c d : α → ℝ} {z w : α → S → ℝ}
variable {A B : Network α}

omit [Nonempty I] in
theorem repair (E : Frame α) {x : seed α S I}
    (he : ε ≤ 1/8) (ha : 0 < a) (hu : a ≤ 1)
    (hc : Rule.threshold_prob P.scores c a) (hd : Rule.threshold_prob Q.scores d a)
    (hp : P.tested A z) (hq : Q.tested B w)
    (hr : P.M.r univ = Q.M.r univ)
    (hs : P.cost E false A z + Q.cost E true B w ≤ b)
    (ht : P.trained Q x ε) :
    P.succeeds Q x (allowance b (P.gap Q z w) (P.movement z + Q.movement w)
      (Fintype.card α*ε) a) := by
  rintro R L T U ⟨hr',hl',had⟩ B' C' hb hc'
  have h₁ := R.prediction _ _ _ _ ht.1
  have h₂ := L.prediction _ _ _ _ ht.2
  obtain ⟨hi,hj,hk⟩ := Rule.intersection he ha hu hc hd had h₁ h₂ hr B' C' hb hc'
  refine ⟨hi,hj,hk.trans ?_⟩
  have he' : R.error P.M P.scores + L.error Q.M Q.scores ≤
      10*b + 4*(P.movement z+Q.movement w) + 4*(Fintype.card α*ε) := by
    linarith only [P.trained_cost E false hp ht.1 hr',Q.trained_cost E true hq ht.2 hl',hs]
  have hh := mul_le_mul_of_nonneg_left he' (show 0 ≤ 16/a^2+3 by positivity)
  have hl := Rule.close_both P.M Q.M z w h₁ h₂
  unfold allowance movement gap
  unfold movement at hh
  linarith only [hl,hh]

def trace_cost (A B : ℕ → Network α) (h : 0 < τ) (m : ℕ) (D : ℝ) :=
  2592*Frame.rate α*((∑ j, (A m).deriv (B m) h (Network.carry A B h m) j) +
        Fintype.card α*(m*Real.sqrt (8*τ*Real.log (Fintype.card α+1)))) +
      20*Real.log ((Fintype.card α:ℝ)+1) * D

theorem weight_bound (A B : ℕ → Network α) (h : 0 < τ) (m : ℕ)
    (hp : P.tested (A m) z) (hq : Q.tested (B m) w) :
    let E := (A m).vectors (B m) h
    P.cost E false (A m) z + Q.cost E true (B m) w ≤
      trace_cost A B h m (P.gap Q z w) := by
  have hh := Frame.pairs_from_trace A B h m (Law.uniform _) (Law.uniform _)
    (bits P.M z) (bits Q.M w) (robust_of_swap _ _ _ hp.1) (robust_of_swap _ _ _ hq.1)
    hp.2 hq.2
  simp only [Frame.marginal,Law.uniform_mean] at hh
  exact hh

theorem rounding [DecidableEq I] (A B : ℕ → Network α) (h : 0 < τ) (m : ℕ)
    (he' : 0 ≤ ε) (he : ε ≤ 1/8) (ha : 0 < a) (hu : a ≤ 1)
    (hc : Rule.threshold_prob P.scores c a) (hd : Rule.threshold_prob Q.scores d a)
    (hp : P.tested (A m) z) (hq : Q.tested (B m) w)
    (hr : P.M.r univ = Q.M.r univ) :
    let D := P.gap Q z w
    let G := P.movement z + Q.movement w
    let K := allowance (trace_cost A B h m D) D G (Fintype.card α*ε) a
    pr (fun x : seed α S I => ¬P.succeeds Q x K) ≤
      Fintype.card α * (Fintype.card α+2:ℝ) * 8 * Real.exp (-Fintype.card I * ε^2/4) := by
  intro D G K
  apply le_trans _ (P.failure (I:=I) Q he' (by linarith))
  apply pr_mono
  intro x hx ht
  exact hx (repair _ he ha hu hc hd hp hq hr (weight_bound A B h m hp hq) ht)

end BatchMI.Smooth.Side
#print axioms BatchMI.Smooth.Side.repair
#print axioms BatchMI.Smooth.Side.weight_bound
#print axioms BatchMI.Smooth.Side.rounding

