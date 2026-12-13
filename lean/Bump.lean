import Redistribute

/-! # Disjoint functions for the dual transportation bound
A pseudometric is sufficient, so points may coincide. -/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

structure Geometry (α : Type*) where
  d : α → α → ℝ
  self : ∀ i, d i i = 0
  pos : ∀ i j, 0 ≤ d i j
  sym : ∀ i j, d i j = d j i
  triangle : ∀ i j k, d i k ≤ d i j + d j k

namespace Geometry
variable {α : Type*} (G : Geometry α)
def cost (i j : α) := (G.d i j)^2
theorem cost_pos (i j : α) : 0 ≤ G.cost i j := sq_nonneg _
theorem cost_sym (i j : α) : G.cost i j = G.cost j i := by unfold cost; rw [G.sym]

def feasible (p : α → ℝ) (β : ℝ) :=
  ∀ i j, i ≠ j → p i+p j ≤ β*G.cost i j

def bump (p : α → ℝ) (β : ℝ) (i j : α) :=
  max (Real.sqrt (p i)-2*Real.sqrt β*G.d i j) 0

variable {β : ℝ} {p : α → ℝ}

theorem bump_pos (i j : α) : 0 ≤ G.bump p β i j := le_max_right _ _

theorem bump_le (i j : α) : G.bump p β i j ≤ Real.sqrt (p i) :=
  max_le (sub_le_self _ (mul_nonneg (by positivity) (G.pos i j))) (Real.sqrt_nonneg _)

theorem bump_top (i : α) : G.bump p β i i = Real.sqrt (p i) := by
  simp [bump,G.self]

theorem bump_center {i j : α} (h : 0 < G.bump p β i j) : 0 < p i := by
  by_contra! hc
  have hp := G.bump_le (p:=p) (β:=β) i j
  rw [Real.sqrt_eq_zero_of_nonpos hc] at hp
  linarith

theorem bump_formula {i j : α} (h : 0 < G.bump p β i j) :
    G.bump p β i j = Real.sqrt (p i)-2*Real.sqrt β*G.d i j := by
  apply max_eq_left
  exact (lt_of_not_ge (fun hn => (not_lt_of_ge (max_le hn le_rfl)) h)).le

theorem unique {i k j : α} (hb : 0 ≤ β) (hf : G.feasible p β)
    (hi : 0 < G.bump p β i j) (hk : 0 < G.bump p β k j) : i=k := by
  by_contra h
  have hp := hf i k h
  have h₁ := Real.sq_sqrt (G.bump_center hi).le
  have h₂ := Real.sq_sqrt (G.bump_center hk).le
  have h₃ : (2*Real.sqrt β*G.d i k)^2 = 4*(β*G.cost i k) := by
    unfold cost
    rw [mul_pow,mul_pow,Real.sq_sqrt hb]
    ring
  have ht := mul_le_mul_of_nonneg_left (G.triangle i j k) (show 0 ≤ 2*Real.sqrt β by positivity)
  rw [G.sym j k] at ht
  rw [G.bump_formula hi] at hi
  rw [G.bump_formula hk] at hk
  have hd : 2*Real.sqrt β*G.d i k < Real.sqrt (p i)+Real.sqrt (p k) := by linarith
  have hh := pow_lt_pow_left₀ hd
    (mul_nonneg (by positivity) (G.pos _ _)) (show (2:ℕ) ≠ 0 by norm_num)
  nlinarith [sq_nonneg (Real.sqrt (p i)-Real.sqrt (p k)),G.cost_pos i k,
    mul_nonneg hb (G.cost_pos i k)]

theorem negative_charge {i j : α} (hb : 0 ≤ β) (hf : G.feasible p β)
    (hne : i ≠ j) (h : 0 < G.bump p β i j) :
    2*Real.sqrt (p i)*G.bump p β i j - (G.bump p β i j)^2 ≤ -p j := by
  have hh := Real.sq_sqrt (G.bump_center h).le
  have ht : (2*Real.sqrt β*G.d i j)^2 = 4*(β*G.cost i j) := by
    unfold cost
    rw [mul_pow,mul_pow,Real.sq_sqrt hb]
    ring
  rw [G.bump_formula h]
  nlinarith only [hh,ht,hf i j hne,mul_nonneg hb (G.cost_pos i j)]

theorem lip_one (i j k : α) :
    G.bump p β i j ≤ G.bump p β i k + 2*Real.sqrt β*G.d j k := by
  apply max_le
  · have ht := mul_le_mul_of_nonneg_left (G.triangle i j k)
      (show 0 ≤ 2*Real.sqrt β by positivity)
    have hl : Real.sqrt (p i)-2*Real.sqrt β*G.d i k ≤ G.bump p β i k :=
      le_max_left _ _
    linarith
  exact add_nonneg (G.bump_pos _ _) (mul_nonneg (by positivity) (G.pos _ _))

theorem lip (hb : 0 ≤ β) (i j k : α) :
    (G.bump p β i j-G.bump p β i k)^2 ≤ 4*(β*G.cost j k) := by
  have hc := G.lip_one (p:=p) (β:=β) i k j
  rw [G.sym k j] at hc
  have hl : |G.bump p β i j-G.bump p β i k| ≤ 2*Real.sqrt β*G.d j k := by
    rw [abs_le]
    constructor <;> linarith [G.lip_one (p:=p) (β:=β) i j k]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hb] at hi
  unfold cost
  linarith

variable [Fintype α]

theorem flag_sum (hb : 0 ≤ β) (hf : G.feasible p β) (j : α) :
    ∑ i, flag (0 < G.bump p β i j) ≤ 1 := by
  by_cases hc : ∃ i, 0 < G.bump p β i j
  · obtain ⟨i,hi⟩ := hc
    rw [sum_eq_single i]
    · exact flag_le _
    · exact fun k _ he => flag_no (fun hk => he (G.unique hb hf hk hi))
    simp
  have h : ∀ i, flag (0 < G.bump p β i j) = 0 := fun i =>
    flag_no (fun hi => hc ⟨i,hi⟩)
  simp [h]

theorem sum_lip (hb : 0 ≤ β) (hf : G.feasible p β) (j k : α) :
    ∑ i, (G.bump p β i j-G.bump p β i k)^2 ≤ 8*(β*G.cost j k) := by
  let b := 4*(β*G.cost j k)
  have hn : 0 ≤ b := mul_nonneg (by norm_num) (mul_nonneg hb (G.cost_pos _ _))
  calc
    _ ≤ ∑ i, b*(flag (0 < G.bump p β i j)+flag (0 < G.bump p β i k)) := by
      apply sum_le_sum
      intro i _
      by_cases hj : 0 < G.bump p β i j
      · rw [flag_yes hj]
        exact (G.lip hb i j k).trans (le_mul_of_one_le_right hn
          (le_add_of_nonneg_right (flag_nonneg _)))
      by_cases hk : 0 < G.bump p β i k
      · rw [flag_yes hk]
        exact (G.lip hb i j k).trans (le_mul_of_one_le_right hn
          (le_add_of_nonneg_left (flag_nonneg _)))
      rw [flag_no hj,flag_no hk,
        le_antisymm (not_lt.mp hj) (G.bump_pos _ _),le_antisymm (not_lt.mp hk) (G.bump_pos _ _)]
      simp
    _ ≤ b*(1+1) := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (G.flag_sum hb hf j) (G.flag_sum hb hf k)) hn
    _ = _ := by unfold b; ring

theorem sum_energy (A : Network α) (hb : 0 ≤ β) (hf : G.feasible p β) :
    ∑ i, A.energy (G.bump p β i) ≤ 8*β*charge A G.cost := by
  unfold Network.energy charge
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (G.sum_lip hb hf j k) (A.pos j k)).trans_eq (by ring)

end Geometry
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Geometry.sum_energy

