import Training

/-! # The observable rounding procedure

The comparisons on fresh scores and the greedy bases on the same
draws determine all admissible pairs of targets. Neither the ideal
scores nor their interaction weights enter the definition of a run.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores
open scoped Classical

variable {α S I : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]
  [Fintype I] [Nonempty I]

structure Side (α S : Type*) where
  M : Rank α
  scores : α → S → ℝ

namespace Side
variable (P Q : Side α S)

abbrev seed (α S I : Type*) := (I → α → S) × (I → α → S)

def observes (x : I → α → S) := fun i => chosen P.M (independent_noise P.scores (x i))

def proposal (x : seed α S I) (R L : Rule α) (T U : Finset α) :=
  R.optimal P.M P.scores x.1 ∧ L.optimal Q.M Q.scores x.2 ∧
  R.admissible L (R.estimate P.scores x.1) (L.estimate Q.scores x.2) T U

omit [Fintype S] [Nonempty S] in
theorem feasible (x : seed α S I) : ∃ R L T U, P.proposal Q x R L T U := by
  obtain ⟨R,hr⟩ := Rule.minimizer P.M P.scores x.1
  obtain ⟨L,hl⟩ := Rule.minimizer Q.M Q.scores x.2
  obtain ⟨T,U,had⟩ := Rule.joint_choices (R.valid P.scores x.1) (L.valid Q.scores x.2)
  exact ⟨R,L,T,U,hr,hl,had⟩

omit [Fintype S] [Nonempty S] [Nonempty I] in
theorem objective_exact (x : I → α → S) (M N : Rank α) (y : α → S → ℝ)
    (he : observes ⟨M,y⟩ x = observes ⟨N,y⟩ x) (R : Rule α) :
    R.objective M y x = R.objective N y x := by
  refine sum_congr rfl fun i _ => avg_congr fun j => ?_
  have hh : chosen M (independent_noise y (x j)) = chosen N (independent_noise y (x j)) :=
    congrFun he j
  simp only [event,hh]

omit [Fintype S] [Nonempty S] [Nonempty I] in
theorem proposal_exact (x : seed α S I)
    (M N : Rank α) (y z : α → S → ℝ)
    (hp : observes ⟨M,y⟩ x.1 = observes ⟨P.M,y⟩ x.1)
    (hq : observes ⟨N,z⟩ x.2 = observes ⟨Q.M,z⟩ x.2) (R L : Rule α) (T U : Finset α) :
    proposal ⟨M,y⟩ ⟨N,z⟩ x R L T U ↔ proposal ⟨P.M,y⟩ ⟨Q.M,z⟩ x R L T U := by
  simp only [proposal,Rule.optimal,objective_exact _ _ _ _ hp,objective_exact _ _ _ _ hq]

def gap (y z : α → S → ℝ) :=
  ∑ i, |pr (event P.M y i) - pr (event Q.M z i)|

def movement (y : α → S → ℝ) := ∑ i, moved_cost P.M y P.scores i

def trained (x : seed α S I) (ε : ℝ) :=
  Rule.reliable P.M P.scores x.1 ε ∧ Rule.reliable Q.M Q.scores x.2 ε

theorem failure [DecidableEq I] {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1) :
    pr (fun x : seed α S I => ¬P.trained Q x ε) ≤
      Fintype.card α * (Fintype.card α+2:ℝ) * 8 * Real.exp (-Fintype.card I * ε^2/4) := by
  have hh := pr_or (fun x : seed α S I => ¬ Rule.reliable P.M P.scores x.1 ε)
      (fun x => ¬ Rule.reliable Q.M Q.scores x.2 ε)
  rw [pr_fst (fun t => ¬ Rule.reliable P.M P.scores t ε),
      pr_snd (fun t => ¬ Rule.reliable Q.M Q.scores t ε)] at hh
  simp only [trained,not_and_or]
  apply hh.trans
  linarith only [Rule.confidence (I:=I) P.M P.scores ε he hu,
    Rule.confidence (I:=I) Q.M Q.scores ε he hu]

def tested (A : Network α) (y : α → S → ℝ) :=
  dominates A (bits P.M y) ∧
    ∀ i, A.degree i ≤ 2*Frame.variance_row (Law.uniform _) (bits P.M y) i

def cost (E : Frame α) (j : Bool) (A : Network α) (y : α → S → ℝ) :=
  E.burden j A (Frame.variance_row (Law.uniform _) (bits P.M y))

omit [Nonempty I] in
theorem trained_cost (E : Frame α) (j : Bool) {A : Network α} {y : α → S → ℝ}
    {R : Rule α} {ε : ℝ} {x : I → α → S}
    (ha : P.tested A y) (ht : Rule.reliable P.M P.scores x ε)
    (hr : R.optimal P.M P.scores x) :
    R.error P.M P.scores ≤ 10 * P.cost E j A y + 4 * P.movement y +
       2 * Fintype.card α * ε := by
  obtain ⟨W,hw⟩ := Rule.fit E j P.M y P.scores A ha.1
  exact (R.cost_bound _ _ _ _ ht hr W).trans (add_le_add_left hw _)

end Side
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Side.feasible
#print axioms BatchMI.Smooth.Side.proposal_exact
#print axioms BatchMI.Smooth.Side.failure
#print axioms BatchMI.Smooth.Side.trained_cost

