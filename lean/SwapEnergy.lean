import ResampleBlock
import TracePairs
import Momentum

/-! # Greedy resampling and the variance hypotheses

An input change affects the chosen label and at most one other. The
finite resampling cost of each other bit is the directed interaction
that has to be dominated by the corresponding Laplacian edge.
-/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite Product
open scoped Classical
variable {α S : Type*} [LinearOrder α] [Fintype α] [Fintype S] [Nonempty S]

theorem single (M : Rank α) {x y : α → ℝ} {i : α} (h : x i ≤ y i)
    (he : ∀ j, j ≠ i → x j = y j) :
    chosen M y \ chosen M x ⊆ {i} := by
  intro j hj
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hj
  rw [mem_singleton]
  by_contra hn
  apply hx
  refine stay M hy (he j hn).ge ?_
  intro l _
  by_cases hl : l = i
  · exact hl.symm ▸ h
  exact (he l hl).le

theorem single_count (M : Rank α) {x y : α → ℝ} {i : α}
    (he : ∀ j, j ≠ i → x j = y j) : (chosen M x \ chosen M y).card ≤ 1 := by
  rcases le_total (y i) (x i) with h | h
  · simpa using card_le_card (single M h (fun j hj => (he j hj).symm))
  rw [distance_symm (A:=chosen M x) (B:=chosen M y) (by simp [chosen,greedy_size])]
  simpa using card_le_card (single M h he)

omit [LinearOrder α] in
theorem changes_weight (q c : α → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hu : ∑ j, q j ≤ 1) :
    (∑ j, q j*c j)^2 ≤ ∑ j, q j*(c j)^2 := by
  let a := ∑ j, q j*c j
  have h : ∑ j, q j*(c j)^2 - 2*a*∑ j, q j*c j + (∑ j, q j)*a^2 ≥ 0 := by
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro j _
    nlinarith only [mul_nonneg (hq j) (sq_nonneg (c j-a))]
  have h' := mul_le_mul_of_nonneg_right hu (sq_nonneg a)
  change a^2 ≤ _
  change 0 ≤ (∑ j, q j*(c j)^2) - 2*a*a + (∑ j, q j)*a^2 at h
  linarith

theorem sum_flag (A : Finset α) : ∑ j, flag (j ∈ A) = (A.card:ℝ) := by
  simpa [score] using weight_sum (fun _ => (1:ℝ)) A

theorem single_energy {A B : Finset α} (c : α → ℝ) {i : α}
    (hc : A.card = B.card) (hs : B \ A ⊆ {i}) :
    (score c A-score c B)^2 ≤
      ∑ j, (c i - c j)^2 * (flag (j∈A)-flag (j∈B))^2 := by
  let q := fun j => flag (j ∈ A \ B)
  have hq : ∑ j, q j ≤ 1 := by
    have hd := distance_symm hc
    have hh := card_le_card hs
    rw [card_singleton,← hd] at hh
    simpa only [q,sum_flag] using (show ((A \ B).card : ℝ) ≤ 1 from by exact_mod_cast hh)
  have he : ∑ j, q j*(c j-c i) = score c A - score c B := by
    have he' : ∑ j, (flag (j∈A)-flag (j∈B))*(c j-c i) = score c A - score c B := by
      simp only [sub_mul, sum_sub_distrib, mul_sub,← sum_mul]
      rw [sum_flag,sum_flag,hc]
      simp [flag,score]
    rw [← he']
    apply sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji]
    by_cases ha : j ∈ A
    · by_cases hb : j ∈ B <;> simp [q,ha,hb]
    have hb : j ∉ B := fun h => hji (mem_singleton.mp (hs (mem_sdiff.mpr ⟨h,ha⟩)))
    simp [q,ha,hb]
  rw [← he]
  refine (changes_weight q _ (fun _ => flag_nonneg _) hq).trans ?_
  apply sum_le_sum
  intro j _
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [q,ha,hb] <;>
    nlinarith [sq_nonneg (c i-c j)]

theorem exchange_energy (M : Rank α) {x y : α → ℝ} {i : α}
    (he : ∀ j, j ≠ i → x j = y j) (c : α → ℝ) :
    (score c (chosen M x) - score c (chosen M y))^2 ≤
      ∑ j, (c i - c j)^2 * (flag (j ∈ chosen M x) - flag (j ∈ chosen M y))^2 := by
  have hc : (chosen M x).card = (chosen M y).card := by simp [chosen,greedy_size]
  rcases le_total (x i) (y i) with h|h
  · exact single_energy c hc (single M h he)
  rw [sub_sq_comm]
  refine (single_energy c hc.symm (single M h (fun j hj => (he j hj).symm))).trans_eq ?_
  exact sum_congr rfl fun _ _ => by rw [sub_sq_comm (flag _)]

def bits (M : Rank α) (z : α → S → ℝ) (o : α → S) (j : α) :=
  flag (j ∈ chosen M (independent_noise z o))

def dominates (A : Network α) (X : (α → S) → α → ℝ) :=
  ∀ i j, i ≠ j → Product.cost (fun o => X o j) {i} ≤ A.w i j

omit [Nonempty S] in
theorem variance_interaction (M : Rank α) (z : α → S → ℝ) (c : α → ℝ) (i : α) :
    Product.cost (fun o => ∑ j, c j * bits M z o j) {i} ≤
      ∑ j, (c i-c j)^2*Product.cost (fun o => bits M z o j) {i} := by
  let Y := (α → S) × (α → S)
  have hh (v : Y) :
      ((∑ j, c j * bits M z v.1 j) - (∑ j, c j * bits M z (patch {i} v.1 v.2) j))^2 ≤
       ∑ j, (c i - c j)^2 * (bits M z v.1 j - bits M z (patch {i} v.1 v.2) j)^2 := by
    unfold bits
    rw [weight_sum,weight_sum]
    apply exchange_energy
    intro j hj
    simp [patch,independent_noise,hj]
  have hu := div_le_div_of_nonneg_right (avg_mono hh) (by norm_num : (0:ℝ) ≤ 2)
  simp only [avg_sum,avg_mul,Momentum.sum_div,mul_div_assoc] at hu
  exact hu

theorem robust_of_swap (M : Rank α) (z : α → S → ℝ) (A : Network α)
    (h : dominates A (bits M z)) :
    Frame.robust A (Law.uniform (α → S)) (bits M z) := by
  refine ⟨fun o j => by unfold bits flag; split <;> simp,fun c => ?_⟩
  refine (efron_stein _).trans ?_
  rw [Network.energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_le_sum
  intro i _
  apply (variance_interaction M z c i).trans
  apply sum_le_sum
  intro j _
  by_cases hj : i = j
  · simp [hj]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ _ hj) (sq_nonneg _)

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.single_count
#print axioms BatchMI.Smooth.Scores.exchange_energy
#print axioms BatchMI.Smooth.Scores.robust_of_swap
