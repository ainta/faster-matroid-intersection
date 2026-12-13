import Mixed

/-!
# The interaction network of the smoothed greedy basis

Entry derivatives have already been computed from finite redraws.
Constant basis size makes every column sum vanish. Symmetry then
identifies each diagonal with a sum of nonnegative edge weights.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] (M : Rank α) {δ : ℝ}

theorem signed_sum (hd : 0 < δ) (x : α → ℝ) (j : α) :
    ∑ i, signed M δ x i j = 0 := by
  have h := HasDerivAt.fun_sum (u:=univ) fun i _ => (mass_gradient M hd i).1 x j
  simp only [prob_total_rank,← sum_div] at h
  have hh := h.unique (hasDerivAt_const (0:ℝ) ((M.r univ):ℝ))
  exact (div_eq_zero_iff.mp hh).resolve_right hd.ne'

def graph (hd : 0 < δ) (x : α → ℝ) : Network α where
  w i j := if i = j then 0 else red M δ x i j
  sym i j := by
    by_cases h : i = j
    · subst j; rfl
    have he := signed_symm M hd x i j
    simpa only [signed,if_neg h,if_neg (Ne.symm h),neg_inj] using he
  pos i j := by
    split
    · exact le_rfl
    exact (red_range M δ x i j).1

theorem graph_degree (hd : 0 < δ) (x : α → ℝ) (i : α) :
    (graph M hd x).degree i = signed M δ x i i := by
  have hb (j : α) : (graph M hd x).w i j + signed M δ x j i =
      if i = j then signed M δ x i i else 0 := by
    rw [signed_symm M hd x j i]
    by_cases h : i=j
    · subst j; simp [graph]
    simp [graph,signed,h]
  have hh := sum_congr (s₁:=univ) rfl (fun j _ => hb j)
  simpa only [Network.degree,sum_add_distrib,signed_sum M hd,add_zero,sum_ite_eq,
    mem_univ,if_true] using hh

theorem graph_max (hd : 0 < δ) (x : α → ℝ) (i : α) :
    (graph M hd x).degree i ≤ varBit (prob M δ x i) := by
  rw [graph_degree,signed,if_pos rfl]
  exact (red_range M δ x i i).2

theorem graph_quarter (hd : 0 < δ) (x : α → ℝ) (i : α) :
    (graph M hd x).degree i ≤ 1/4 :=
  (graph_max M hd x i).trans (var_range (prob_range M δ x i).1 (prob_range M δ x i).2).2

theorem graph_apply (hd : 0 < δ) (x v : α → ℝ) (i : α) :
    (graph M hd x).lap v i = ∑ j, signed M δ x i j * v j := by
  let A := graph M hd x
  have h (j : α) : signed M δ x i j * v j =
      (if i=j then signed M δ x i i*v i else 0) - A.w i j*v j := by
    by_cases he : i=j
    · subst j; simp [A,graph]
    simp [A,graph,signed,he]
  rw [sum_congr rfl (fun j _ => h j)]
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,if_true,Network.lap,
    mul_sub,← sum_mul]
  rw [← graph_degree M hd]
  rfl

theorem cont_graph (hd : 0 < δ) (i j : α) :
    Continuous (fun x => (graph M hd x).w i j) := by
  by_cases h : i=j
  · simp [graph,h,continuous_const]
  have h₁ := (((mass_gradient M hd i).2 j).mul_const δ).neg
  simpa only [graph,signed,if_neg h,div_mul_cancel₀ _ hd.ne',Pi.neg_def,neg_neg] using h₁

def Velocity (x : ℝ → α → ℝ) (v : α → ℝ) (a : ℝ) :=
  ∀ i, HasDerivAt (fun t => x t i) (v i) a

variable {x : ℝ → α → ℝ} {v : α → ℝ} {a : ℝ}

theorem H_path (hd : 0 < δ) (hx : Velocity x v a) :
    HasDerivAt (fun t => H M δ (x t)) (∑ i, prob M δ (x a) i * v i) a :=
  (H_gradient M hd).1.path (H_gradient M hd).2 hx

theorem prob_path (hd : 0 < δ) (hx : Velocity x v a) (i : α) :
    HasDerivAt (fun t => prob M δ (x t) i) ((graph M hd (x a)).lap v i / δ) a := by
  have h := (mass_gradient M hd i).1.path (mass_gradient M hd i).2 hx
  simpa only [graph_apply,div_mul_eq_mul_div,← sum_div] using h

theorem weighted_path (hd : 0 < δ) (hx : Velocity x v a) :
    HasDerivAt (fun t => ∑ i, prob M δ (x t) i * v i)
      ((graph M hd (x a)).energy v / δ) a := by
  have hh := HasDerivAt.fun_sum (u:=univ) fun i _ => (prob_path M hd hx i).mul_const (v i)
  rw [Network.energy_eq]
  simpa only [div_mul_eq_mul_div,← sum_div,mul_comm (v _)] using hh

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.graph_max
#print axioms BatchMI.Smooth.Logistic.prob_path
#print axioms BatchMI.Smooth.Logistic.weighted_path
