import ConditionalBit
import FixedPair

/-!
# The scaled Jacobian of noisy greedy selection on a finite grid

The index i is the output label, and j is the perturbed input.
Off-diagonal changes have the opposite sign to diagonal changes.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset BatchMI.Finite Scores
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] {δ : ℝ}
variable (M : Rank α)

def scores (N : ℕ) (δ : ℝ) (x : α → ℝ) (i : α) (t : Draw N) :=
  x i + δ*noise t

def disturb (N : ℕ) (δ : ℝ) (o : α → Draw N) (i : α) := δ*noise (o i)

def mass (N : ℕ) (δ : ℝ) (x : α → ℝ) (i : α) :=
  pr (event M (scores N δ x) i)

def influence (N : ℕ) (δ : ℝ) (x : α → ℝ) (i j : α) :=
  Product.cost (fun o => bits M (scores N δ x) o i) {j}

def partialGrid (N : ℕ) (δ : ℝ) (x : α → ℝ) (i j : α) :=
  if i = j then influence M N δ x i j else -influence M N δ x i j

def shift (x : α → ℝ) (j : α) (a : ℝ) := Function.update x j (x j+a)

theorem mass_range (N : ℕ) (δ : ℝ) (x : α → ℝ) (i : α) :
    0 ≤ mass M N δ x i ∧ mass M N δ x i ≤ 1 :=
  ⟨pr_nonneg _,pr_le _⟩

theorem influence_range (N : ℕ) (δ : ℝ) (x : α → ℝ) (i j : α) :
    0 ≤ influence M N δ x i j ∧ influence M N δ x i j ≤ varBit (mass M N δ x i) :=
  ⟨redraw_nn (event M (scores N δ x) i) j,redraw_le (event M (scores N δ x) i) j⟩

theorem partial_range (N : ℕ) (δ : ℝ) (x : α → ℝ) (i j : α) :
    |partialGrid M N δ x i j| ≤ 1/4 := by
  have h := influence_range M N δ x i j
  have ht := mass_range M N δ x i
  have hh := h.2.trans (var_range ht.1 ht.2).2
  unfold partialGrid
  split <;> simpa only [abs_neg,abs_of_nonneg h.1]

def atScore (N : ℕ) (δ : ℝ) (x : α → ℝ) (i j : α) (o : α → Draw N) (z : ℝ) :=
  i ∈ chosen M (Function.update (x + disturb N δ o) j (x j+δ*z))

theorem own_mono (N : ℕ) (hd : 0 < δ) (x : α → ℝ) (i : α) (o : α → Draw N) :
    Monotone (atScore M N δ x i i o) := by
  intro a b hab ha
  apply stay M ha
  · simp only [Function.update_self]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hd.le) _
  exact fun j hj => by simp [hj]

theorem other_anti (N : ℕ) (hd : 0 < δ) (x : α → ℝ) {i j : α} (hne : i ≠ j)
    (o : α → Draw N) : Antitone (atScore M N δ x i j o) := by
  intro a b hab hb
  apply stay M hb
  · simp [hne]
  intro k _
  by_cases h : k=j
  · subst k
    simp only [Function.update_self]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hd.le) _
  simp [h]

theorem cond_shift (N : ℕ) (hd : 0 < δ) (x : α → ℝ) (i j : α)
    (o : α → Draw N) (a : ℝ) :
    condProb (event M (scores N δ (shift x j a)) i) j o =
      freq N (atScore M N δ x i j o) (a/δ) := by
  apply pr_congr
  intro t
  have he : independent_noise (scores N δ (shift x j a)) (Function.update o j t) =
      Function.update (x + disturb N δ o) j (x j+δ*(a/δ + noise t)) := by
    funext k
    by_cases h : k=j
    · subst k
      simp only [independent_noise,scores,shift,Function.update_self]
      field_simp
      ring
    simp [independent_noise,scores,shift,h,disturb]
  unfold event atScore
  rw [he]

theorem partial_step (N : ℕ) (hd : 0 < δ) (x : α → ℝ) (i j : α) (a : ℝ) :
    |mass M N δ (shift x j a) i - mass M N δ x i -
      a/δ * partialGrid M N δ x i j| ≤ remBound N (a/δ) := by
  let P := event M (scores N δ x) i
  let Q := event M (scores N δ (shift x j a)) i
  have eq : influence M N δ x i j = avg (fun o => varBit (condProb P j o)) :=
    redraw_eq P j
  have he (o) : condProb P j o = freq N (atScore M N δ x i j o) 0 := by
    simpa only [P,shift,add_zero,Function.update_eq_self,zero_div] using
      cond_shift M N hd x i j o 0
  change |pr Q - pr P - _| ≤ _
  rw [prob_total Q j,prob_total P j,partialGrid,eq]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,← avg_mul,← avg_sub,← avg_sub]
    apply avg_abs_bound
    intro o
    unfold Q
    rw [cond_shift M N hd,he]
    exact freq_step (own_mono M N hd x i o) N _
  rw [if_neg h,mul_neg,sub_neg_eq_add,← avg_mul,← avg_sub,← avg_add]
  apply avg_abs_bound
  intro o
  unfold Q
  rw [cond_shift M N hd,he]
  exact freq_step_rev (other_anti M N hd x h o) N _

omit [Fintype α] [LinearOrder α] in
theorem grid_spread (N : ℕ) (hd : 0 < δ) :
    spread (fun (_ : α) (t : Draw N) => δ*noise t) δ (2*mesh N) := by
  intro i a b hb
  have h : a/δ ≤ (a+b)/δ := by gcongr; linarith
  have hh := interval_mass N _ _ h
  rw [← sub_div,add_sub_cancel_left] at hh
  apply le_trans _ hh
  exact pr_mono fun t ht => ⟨(div_le_iff₀' hd).mpr ht.1,(le_div_iff₀' hd).mpr ht.2⟩

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.partial_step
#print axioms BatchMI.Smooth.Logistic.grid_spread
