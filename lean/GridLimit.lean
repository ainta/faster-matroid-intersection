import GreedySlope

/-!
# A common limit of finite experiments

An ultrafilter refining the natural numbers at infinity avoids choosing
subsequences separately for different inputs. In particular finitely
many eventual estimates always hold for one and the same finite grid.
The limit appears only in the analysis.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite Scores
open scoped Classical

def fine : Filter ℕ := (hyperfilter ℕ).toFilter

instance fine_ne : fine.NeBot := by unfold fine; infer_instance

theorem fine_mesh : Tendsto mesh fine (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem limit_of_bounds {f : ℕ → ℝ} {a b : ℝ} (h : ∀ n, a ≤ f n ∧ f n ≤ b) :
    Tendsto f fine (𝓝 (limUnder fine f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map f) (show f ⁻¹' Set.Icc a b ∈ fine from univ_mem' h)
  exact ⟨x,hx⟩

variable {α : Type*} [Fintype α] [LinearOrder α] (M : Rank α)
variable (δ : ℝ) (x : α → ℝ)

def prob (i : α) := limUnder fine fun N => mass M N δ x i
def red (i j : α) := limUnder fine fun N => influence M N δ x i j
def signed (i j : α) := if i = j then red M δ x i j else -red M δ x i j

theorem to_prob (i : α) :
    Tendsto (fun N => mass M N δ x i) fine (𝓝 (prob M δ x i)) :=
  limit_of_bounds fun N => mass_range M N δ x i

theorem to_red (i j : α) :
    Tendsto (fun N => influence M N δ x i j) fine (𝓝 (red M δ x i j)) := by
  apply limit_of_bounds (a:=0) (b:=1/4)
  intro N
  have ht := influence_range M N δ x i j
  have h := mass_range M N δ x i
  exact ⟨ht.1,ht.2.trans (var_range h.1 h.2).2⟩

theorem to_signed (i j : α) :
    Tendsto (fun N => partialGrid M N δ x i j) fine (𝓝 (signed M δ x i j)) := by
  by_cases h : i=j
  · simpa only [partialGrid,signed,if_pos h] using to_red M δ x i j
  simpa only [partialGrid,signed,if_neg h] using (to_red M δ x i j).neg

theorem prob_range (i : α) : 0 ≤ prob M δ x i ∧ prob M δ x i ≤ 1 :=
  ⟨ge_of_tendsto (to_prob M δ x i) (Eventually.of_forall fun _ => pr_nonneg _),
   le_of_tendsto (to_prob M δ x i) (Eventually.of_forall fun _ => pr_le _)⟩

theorem red_range (i j : α) : 0 ≤ red M δ x i j ∧ red M δ x i j ≤ varBit (prob M δ x i) := by
  have h := to_prob M δ x i
  exact ⟨ge_of_tendsto (to_red M δ x i j)
    (Eventually.of_forall fun N => (influence_range M N δ x i j).1),
    le_of_tendsto_of_tendsto (to_red M δ x i j) (h.mul (tendsto_const_nhds.sub h))
      (Eventually.of_forall fun N => (influence_range M N δ x i j).2)⟩

theorem signed_bound (i j : α) : |signed M δ x i j| ≤ 1/4 :=
  le_of_tendsto (to_signed M δ x i j).abs
    (Eventually.of_forall fun N => partial_range M N δ x i j)

theorem prob_total_rank : ∑ i, prob M δ x i = M.r univ := by
  apply tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => to_prob M δ x i)
  have he (N : ℕ) : ∑ i, mass M N δ x i = M.r univ := by
    simp only [mass,pr,event,← avg_sum,sum_flag,chosen,greedy_size,avg_const]
  simpa only [he] using (tendsto_const_nhds (x := (M.r univ : ℝ)) (f := fine))

variable {δ}

theorem prob_step (hd : 0 < δ) (i j : α) (a : ℝ) :
    |prob M δ (shift x j a) i - prob M δ x i - a/δ * signed M δ x i j| ≤ (a/δ)^2 := by
  have h₁ := ((to_prob M δ (shift x j a) i).sub (to_prob M δ x i)).sub
    ((to_signed M δ x i j).const_mul (a/δ))
  have h₂ : Tendsto (fun N => remBound N (a/δ)) fine (𝓝 ((a/δ)^2)) := by
    simpa only [remBound,mul_zero,add_zero] using
      ((fine_mesh.const_mul (2+|a/δ|)).const_add ((a/δ)^2))
  exact le_of_tendsto_of_tendsto h₁.abs h₂
    (Eventually.of_forall fun N => partial_step M N hd x i j a)

theorem prob_monotone (y : α → ℝ) (i : α)
    (h : ∀ j, y j-x j ≤ y i-x i) : prob M δ x i ≤ prob M δ y i := by
  refine le_of_tendsto_of_tendsto (to_prob M δ x i) (to_prob M δ y i) ?_
  apply Eventually.of_forall
  intro N
  apply pr_mono
  intro o ho
  apply mem_greedy.mpr
  apply M.diminishing _ (mem_greedy.mp ho)
  intro j hj
  rw [higher] at hj ⊢
  simp only [independent_noise,scores] at hj ⊢
  rcases hj with hj|⟨hj,he⟩
  · exact .inl (by linarith [h j])
  rcases (h j).eq_or_lt with hh|hh
  · exact .inr ⟨by linarith,he⟩
  exact .inl (by linarith)

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.prob_step
