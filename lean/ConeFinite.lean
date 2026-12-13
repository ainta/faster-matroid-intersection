import Repair
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FunProp

/-! # A finite separation argument

For our application every column is nonnegative and has an entry at least
one. In that case the nearest-point proof of the cone alternative can use
an explicit compact box. The extra coordinate in the application records
cost, and the extra column is a unit of cost slack.
-/

noncomputable section
namespace BatchMI.Smooth.Cone
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

def linear (a : I → J → ℝ) (x : I → ℝ) (j : J) := ∑ i, x i * a i j

def dist2 (a : I → J → ℝ) (b : J → ℝ) (x : I → ℝ) :=
  ∑ j, (b j - linear a x j)^2

theorem nearest (a : I → J → ℝ) (b : J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hcol : ∀ i, ∃ j, 1 ≤ a i j) :
    ∃ x, 0 ≤ x ∧ ∀ y, 0 ≤ y → dist2 a b x ≤ dist2 a b y := by
  let r := ∑ j, b j ^ 2
  have hr : 0 ≤ r := sum_nonneg (fun _ _ => sq_nonneg _)
  let u := fun _ : I => 2*r+2
  have h0 : (0 : I → ℝ) ∈ Set.Icc 0 u :=
    ⟨le_rfl,fun _ => show (0 : ℝ) ≤ 2*r+2 from by linarith⟩
  have hbox : ∀ y, 0 ≤ y → dist2 a b y ≤ r → y ≤ u := by
    intro y hy he i
    obtain ⟨j,hj⟩ := hcol i
    have h₁ : b j^2 ≤ r := single_le_sum (f:=fun j => b j^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    have h₂ : (b j - linear a y j)^2 ≤ r :=
      (single_le_sum (f:=fun j => (b j-linear a y j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)).trans he
    have h₃ : y i ≤ linear a y j := (le_mul_of_one_le_right (hy i) hj).trans
      (single_le_sum (f:=fun i => y i*a i j)
        (fun i _ => mul_nonneg (hy i) (ha i j)) (mem_univ i))
    change y i ≤ 2*r+2
    nlinarith [sq_nonneg (b j-1),sq_nonneg (b j-linear a y j+1)]
  have hc : Continuous (dist2 a b) := by unfold dist2 linear; fun_prop
  obtain ⟨x,hx,hbest⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ hc.continuousOn
  refine ⟨x,hx.1,?_⟩
  intro y hy
  rcases le_total (dist2 a b y) r with he|he
  · exact hbest (show y ∈ Set.Icc 0 u from ⟨hy,hbox y hy he⟩)
  have ho : dist2 a b 0 = r := by simp [dist2,linear,r]
  exact (hbest h0).trans (ho.trans_le he)

theorem derivative {A B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t < 1 → C ≤ C-2*t*A+t^2*B) :
    A ≤ 0 := by
  by_contra! hA
  let t := min (1/2 : ℝ) (A/(B+1))
  have hp : 0 < t := lt_min (by norm_num) (div_pos hA (by linarith))
  have hq : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr : t*(B+1) ≤ A := (le_div_iff₀ (by linarith : 0 < B+1)).mp (min_le_right _ _)
  have hs := mul_le_mul_of_nonneg_left hr hp.le
  linarith only [h t hp hq, hs,sq_nonneg t,mul_pos hp hA]

theorem moving (a : I → J → ℝ) (b : J → ℝ) (x : I → ℝ) (g : J → ℝ)
    (h : ∀ y, 0 ≤ y → dist2 a b x ≤ dist2 a b y)
    (hm : ∀ t : ℝ, 0 < t → t < 1 → ∃ y,
      0 ≤ y ∧ ∀ j, linear a y j = linear a x j + t*g j) :
    ∑ j, (b j - linear a x j)*g j ≤ 0 := by
  apply derivative (C:=dist2 a b x) (B:=∑ j, g j^2)
    (sum_nonneg (fun _ _ => sq_nonneg _))
  intro t ht ht'
  obtain ⟨y,hy,hv⟩ := hm t ht ht'
  apply (h y hy).trans_eq
  unfold dist2
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [hv j]
  ring

theorem alternative (a : I → J → ℝ) (b : J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hcol : ∀ i, ∃ j, 1 ≤ a i j)
    (hd : ∀ p : J → ℝ, (∀ i, ∑ j, p j * a i j ≤ 0) → ∑ j, p j*b j ≤ 0) :
    ∃ x, 0 ≤ x ∧ ∀ j, linear a x j = b j := by
  obtain ⟨x,hx,hmin⟩ := nearest a b ha hcol
  let p := fun j => b j-linear a x j
  have hc (i : I) : ∑ j, p j * a i j ≤ 0 := by
    apply moving a b x (a i) hmin
    intro t ht _
    refine ⟨fun k => x k + if i=k then t else 0,?_,?_⟩
    · intro k
      change 0 ≤ x k + _
      exact add_nonneg (hx k) (by split <;> linarith)
    intro j
    simp only [linear,add_mul,sum_add_distrib,ite_mul,zero_mul]
    simp
  have hc' := hd p hc
  have hs : ∑ j, p j * (-linear a x j) ≤ 0 := by
    apply moving a b x (fun j => -linear a x j) hmin
    intro t _ ht
    refine ⟨fun i => (1-t)*x i,fun i => mul_nonneg (sub_nonneg.mpr ht.le) (hx i),?_⟩
    intro j
    simp only [linear,mul_assoc,← mul_sum]
    ring
  have h0 : ∑ j, (p j)^2 ≤ 0 := by
    have he : ∑ j, (p j)^2 =
        (∑ j, p j*b j) + ∑ j, p j * (-linear a x j) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold p
      ring
    rw [he]
    exact add_nonpos hc' hs
  refine ⟨x,hx,?_⟩
  intro j
  have h := (single_le_sum (f:=fun j => p j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans h0
  by_contra he
  have hh : p j ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  exact (not_lt_of_ge h) (sq_pos_of_ne_zero hh)

end BatchMI.Smooth.Cone

#print axioms BatchMI.Smooth.Cone.alternative

