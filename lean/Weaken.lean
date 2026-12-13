import Scores
import Transport

/-! # Lowering several scores at once

For each selected item try to lower its real score in isolation. Lower all
scores for which that test leaves the item in the greedy basis, in one
simultaneous change. The resulting greedy basis is unchanged. Comparing
two basis weights then gives the movement estimate without a matching.
-/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α]

def lower (x : α → ℝ) (b : ℝ) (I : Finset α) (i : α) := x i-b*flag (i∈I)

theorem together (M : Rank α) (x : α → ℝ) {b : ℝ} (hb : 0 ≤ b) (I : Finset α)
    (h : ∀ i ∈ I, i ∈ chosen M (lower x b {i})) :
    chosen M (lower x b I) = chosen M x := by
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by simp only [chosen,greedy_size,le_refl])
  intro i hi
  have hle (j : α) : lower x b I j ≤ x j :=
    sub_le_self _ (mul_nonneg hb (flag_nonneg _))
  by_cases hin : i ∈ I
  · apply stay M (h i hin)
    · simp [lower,hin]
    intro j hn
    simpa [lower,hn] using hle j
  apply stay M hi
  · simp [lower,hin]
  exact fun j _ => hle j

omit [Fintype α] in
theorem score_lower (x : α → ℝ) (b : ℝ) (I A : Finset α) :
    score (lower x b I) A = score x A - b*(A ∩ I).card := by
  unfold score lower
  rw [sum_sub_distrib,← mul_sum]
  have he : A ∩ I = A.filter (fun j => j ∈ I) := by ext; simp
  rw [he,← sum_boole]
  congr 2
  exact sum_congr rfl fun j _ => by simp [flag]

def stable (M : Rank α) (x : α → ℝ) (b : ℝ) :=
  (chosen M x).filter (fun i => i ∈ chosen M (lower x b {i}))

def lost (M : Rank α) (x : α → ℝ) (b : ℝ) :=
  chosen M x \ stable M x b

theorem lost_iff (M : Rank α) (x : α → ℝ) (b : ℝ) (i : α) :
    i ∈ lost M x b ↔ i ∈ chosen M x ∧ i ∉ chosen M (lower x b {i}) := by
  simp [lost,stable]
  tauto

theorem regret (M : Rank α) (x : α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    {A : Finset α} (ha : M.Indep A) (hr : A.card = M.r univ) :
    b * ((chosen M x \ A).card:ℝ) ≤
      score x (chosen M x) - score x A + b * (lost M x b).card := by
  let I := stable M x b
  let B := chosen M x
  have ht : chosen M (lower x b I) = B :=
    together M x hb I (fun i hi => (mem_filter.mp hi).2)
  have hu := optimum M (lower x b I) ha hr
  rw [ht,score_lower,score_lower] at hu
  have hi : I ⊆ B := filter_subset _ _
  rw [inter_eq_right.mpr hi] at hu
  have hk : (B \ A).card + (A ∩ I).card ≤ (B \ I).card + I.card := by
    rw [card_sdiff_add_card_eq_card hi]
    apply le_trans (add_le_add le_rfl (card_le_card (inter_subset_inter Subset.rfl hi)))
    rw [inter_comm A B,card_sdiff_add_card_inter]
  have hh : ((B \ A).card:ℝ) + (A ∩ I).card ≤ ((B \ I).card:ℝ) + I.card :=
    by exact_mod_cast hk
  change b * ((B \ A).card:ℝ) ≤ score x B - score x A + b * (B \ I).card
  linarith only [hu,mul_le_mul_of_nonneg_left hh hb]

omit [Fintype α] in
theorem distance_symm {A B : Finset α} (he : A.card = B.card) :
    (A \ B).card = (B \ A).card := by
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₂
  omega

variable {Ω : Type*} [Fintype Ω]

theorem movement (M : Rank α) (P : Law Ω) (x : Ω → α → ℝ) (A : Ω → Finset α)
    (ha : ∀ o, M.Indep (A o)) (hr : ∀ o, (A o).card = M.r univ)
    {b q : ℝ} (hb : 0 ≤ b)
    (hl : ∀ i, P.prob (fun o => i ∈ lost M (x o) b) ≤ q) :
    b * P.count (fun o => A o \ chosen M (x o)) ≤
    P.mean (fun o => score (x o) (chosen M (x o)) - score (x o) (A o)) +
    b * Fintype.card α * q := by
  have hc : P.count (fun o => lost M (x o) b) ≤ Fintype.card α*q := by
    rw [P.count_all]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hl i)
  have h (o : Ω) :
      b*((A o \ chosen M (x o)).card : ℝ) ≤
        score (x o) (chosen M (x o)) - score (x o) (A o) +
        b*(lost M (x o) b).card := by
    rw [distance_symm (B:=chosen M (x o)) ((hr o).trans (greedy_size M (order (x o))).symm)]
    exact regret M (x o) hb (ha o) (hr o)
  have ht := P.mono h
  rw [P.times,P.add,P.times] at ht
  rw [mul_assoc]
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hb))

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.together
#print axioms BatchMI.Smooth.Scores.regret
#print axioms BatchMI.Smooth.Scores.movement

