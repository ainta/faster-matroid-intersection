import ScheduleRun

/-!
# The complete common-basis trial

Choose one finite grid for the objective, then one more for all the
noises in the computation. Their resolutions affect the size of the
seed space, but neither the number of passes nor the batch width.
-/
noncomputable section
namespace BatchMI.Smooth.Schedule
open Finset Filter Logistic Split BatchMI.Finite
open scoped Classical

variable (P : Schedule) {α : Type*} [Fintype α] [LinearOrder α] {N W g l : ℕ}

abbrev Seed (α : Type*) (N : ℕ) :=
  P.Stack α (P.J+1) N × Side.seed α (Draw N) (Fin P.M)

def traceCap (α : Type*) [Fintype α] :=
  8*(Fintype.card α*(2*scale P.J) + correction α P.t P.J) + 1

def lossCap (α : Type*) [Fintype α] :=
  roundCap α P.t (P.traceCap α) P.J P.L

def low (w : α → ℝ) (m : Contest α) :=
  traceBound m P.t_pos P.J w ≤ P.traceCap α

def success (w : α → ℝ) (m : Contest α) (z : P.Seed α N) :=
  P.valid w m z.1 ∧ trained m P.L P.J w (P.solve w m z.1) z.2 P.ε

def compatible (w : α → ℝ) (m : Contest α) (N : ℕ) :=
  Shared m → P.low w m →
  Ready m (ideal m P.t P.J w N false) (ideal m P.t P.J w N true)
    (P.traceCap α+1) (gapCap α P.t P.J)

theorem low_weights :
    ∀ᶠ W in fine, ∀ m : Contest α, pr (fun o => ¬ P.low (weights W o) m) ≤ 1/8 := by
  filter_upwards [trace_avg (α:=α) P.t_pos P.t_small P.J] with W hW
  intro m
  have hh := avg_markov (c:=P.traceCap α)
    (fun o => trace_nonneg m P.t_pos P.J (weights W o))
  have hn : 0 < P.traceCap α := by
    have hd := scale_pos P.J
    unfold traceCap correction
    positivity
  apply le_trans (pr_mono (fun o ho => (lt_of_not_ge ho).le))
    (le_of_mul_le_mul_left (hh.trans ((hW m).trans ?_)) hn)
  unfold traceCap
  linarith

theorem seed_failure (w : α → ℝ) (m : Contest α) (hf : P.Fits (Fintype.card α)) :
    ∀ᶠ N in fine, pr (fun z : P.Seed α N => ¬ P.success w m z) ≤ 1/4 := by
  let : NeZero P.M := ⟨Nat.ne_of_gt hf.rows⟩
  filter_upwards [P.solve_failure w m hf (P.J+1)] with N hN
  unfold success
  rw [show (1:ℝ)/4 = 1/8+1/8 by norm_num]
  apply pr_failure
  · rw [pr_fst (fun y => ¬ P.valid w m y),Nat.cast_succ] at *
    exact hN.trans hf.trials
  rw [pr_prod]
  apply avg_le
  intro x
  have ht := train_failure (I:=Fin P.M) m N P.L P.J w (P.solve w m x) hf.tolerance.le
    (by linarith [hf.small])
  rw [Fintype.card_fin] at ht
  exact ht.trans hf.train

theorem can_round (w : α → ℝ) (hw : Cube w) (hf : P.Fits (Fintype.card α))
    (hn : Fintype.card α ≤ 2^l) (hg : P.lossCap α ≤ g) (ht : FineTail N P.L)
    (hc : ∀ m, P.compatible w m N) (z : P.Seed α N) :
    (basisAccess α P.k).Solves (P.width (Fintype.card α) l) (Near g)
      ((l+1)*P.duration (Fintype.card α))
      (fun x => Shared (input x) ∧ P.low w (input x) ∧ P.success w (input x) z) := by
  let : NeZero P.M := ⟨Nat.ne_of_gt hf.rows⟩
  let K := fun x => Shared (input x) ∧ P.low w (input x) ∧ P.success w (input x) z
  have hs := P.can_solve (K:=K) w z.1 hf.pass hn (p:=P.width (Fintype.card α) l) le_rfl
  have hd (x) (hx : K x) := (P.run_bounds w (input x) hf hx.1 hw le_rfl z.1 hx.2.2.1).2
  unfold duration
  apply hs.thenSolve hd
  intro a
  have hp : batchWidth (Fintype.card α) (2 * Fintype.card (Fin P.M)) l ≤
      P.width (Fintype.card α) l := by
    rw [Fintype.card_fin]
    exact batchWidth_mono (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply round_tree (capped N P.L (scale P.J) (w-a)) (capped N P.L (scale P.J) a)
    z.2 hf.pass hn hp
  rintro x ⟨⟨hm,hl,hv,hs'⟩,rfl⟩
  have ha := (P.run_bounds w (input x) hf hm hw le_rfl z.1 hv).1
  have hr : 0 ≤ P.error (P.J+1) := mul_nonneg (Nat.cast_nonneg _) hf.price
  exact (round_correct hm hf.cutoff ht hr hf.final hf.rare hf.small hf.labels
    (hc (input x) hm hl) ha hs').mono hg

theorem promise (hf : P.Fits (Fintype.card α)) (hn : Fintype.card α ≤ 2^l)
    (hg : P.lossCap α ≤ g) :
    Promise α P.k (P.width (Fintype.card α) l) ((l+1)*P.duration (Fintype.card α)) g := by
  obtain ⟨W,hW⟩ := (P.low_weights (α:=α)).exists
  have hh : ∀ᶠ N in fine, ∀ (o : α → Draw W) (m : Contest α), P.compatible (weights W o) m N := by
    refine eventually_all.mpr fun o => eventually_all.mpr fun m =>
      eventually_imp_distrib_left.mpr fun hm => eventually_imp_distrib_left.mpr fun hl => ?_
    exact grid_ready m _ P.t_pos P.t_small hm (weights_cube o) P.J hl
  have hs := eventually_all.mpr fun o : α → Draw W =>
    eventually_all.mpr fun m => P.seed_failure (weights W o) m hf
  obtain ⟨N,⟨ht,hc⟩,hp⟩ := (((fine_tail P.L).and hh).and hs).exists
  let G := fun z : (α → Draw W) × P.Seed α N => fun m =>
    P.low (weights W z.1) m ∧ P.success (weights W z.1) m z.2
  apply promise_of_seed G
  · intro m _
    unfold G
    apply le_trans _ (show (1:ℝ)/8+1/4 ≤ 1/2 by norm_num)
    apply pr_failure
    · rw [pr_fst (fun o => ¬ P.low (weights W o) m)]
      exact hW m
    rw [pr_prod]
    exact avg_le fun o => hp o m
  exact fun z => P.can_round _ (weights_cube _) hf hn hg ht (hc z.1) z.2

end BatchMI.Smooth.Schedule
#print axioms BatchMI.Smooth.Schedule.promise
