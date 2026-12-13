import FullSupport
import RoundTrace

/-!
# Finite interaction graphs for rounding

Symmetrization by the maximum dominates both resampling costs.
The two directed costs have equal limits, so symmetrization is
asymptotically free. Zero-variance coordinates are treated exactly.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite Scores
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (M : Rank α) {δ : ℝ}

def finiteGraph (N : ℕ) (δ : ℝ) (x : α → ℝ) : Network α where
  w i j := if i=j then 0 else max (influence M N δ x i j) (influence M N δ x j i)
  sym i j := by
    by_cases h : i=j
    · subst j; rfl
    simp only [if_neg h,if_neg (Ne.symm h),max_comm]
  pos i j := by
    split
    · exact le_rfl
    exact (influence_range M N δ x i j).1.trans (le_max_left _ _)

theorem finite_dominates (N : ℕ) (δ : ℝ) (x : α → ℝ) :
    dominates (finiteGraph M N δ x) (bits M (scores N δ x)) := by
  intro i j hij
  unfold finiteGraph
  simp only [if_neg hij]
  exact le_max_right _ _

variable (hd : 0 < δ) (x : α → ℝ)

theorem edge_limit (i j : α) :
    Tendsto (fun N => (finiteGraph M N δ x).w i j) fine (𝓝 ((graph M hd x).w i j)) := by
  by_cases h : i=j
  · simp only [finiteGraph,graph,if_pos h]; exact tendsto_const_nhds
  have he : red M δ x j i = red M δ x i j := by
    simpa only [signed,if_neg h,if_neg (Ne.symm h),neg_inj] using signed_symm M hd x j i
  simp only [finiteGraph,graph,if_neg h]
  have hh := (to_red M δ x i j).max (to_red M δ x j i)
  rwa [he,max_self] at hh

theorem to_degree (i : α) :
    Tendsto (fun N => (finiteGraph M N δ x).degree i) fine (𝓝 ((graph M hd x).degree i)) :=
  tendsto_finsetSum _ fun j _ => edge_limit M hd x i j

theorem to_charge (c : α → α → ℝ) :
    Tendsto (fun N => charge (finiteGraph M N δ x) c) fine (𝓝 (charge (graph M hd x) c)) :=
  (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (edge_limit M hd x i j).mul_const (c i j)).div_const _

include hd in
theorem finite_degree (i : α) :
    ∀ᶠ N in fine, (finiteGraph M N δ x).degree i ≤ 2 * varBit (mass M N δ x i) := by
  by_cases h : 0 < varBit (prob M δ x i)
  · have hh : (graph M hd x).degree i < 2 * varBit (prob M δ x i) := by
      linarith only [graph_max M hd x i,h]
    have hν := (to_prob M δ x i).mul (tendsto_const_nhds.sub (to_prob M δ x i) (a:=1))
    exact ((to_degree M hd x i).eventually_lt (hν.const_mul 2) hh).mono fun _ hn => hn.le
  apply Eventually.of_forall
  intro N
  have hz := zero_influence M x i (constant_of_zero M hd x i h) δ N
  have he : (finiteGraph M N δ x).degree i = 0 := by
    apply sum_eq_zero
    intro j _
    simp [finiteGraph,(hz j).1,(hz j).2]
  have hp := mass_range M N δ x i
  rw [he]
  exact mul_nonneg (by norm_num) (var_range hp.1 hp.2).1

include hd in
theorem finite_tested :
    ∀ᶠ N in fine, ∀ z : α → Draw N → ℝ,
      (Side.mk M z).tested (finiteGraph M N δ x) (scores N δ x) := by
  filter_upwards [eventually_all.mpr (finite_degree M hd x)] with N hN
  intro z
  refine ⟨finite_dominates _ _ _ _,fun i => ?_⟩
  simp only [Frame.variance_row,Law.uniform_mean]
  exact hN i

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.finite_tested
