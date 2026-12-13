import Spread

/-! # A finite block resampling inequality

Cut a square formed by independently resampling two disjoint sets of
coordinates into its two diagonals and four sides. The sum of the
squares of the diagonals is bounded by that of the sides. Symmetry then
proves subadditivity of the expected squared change. For all coordinates
this is the Efron-Stein variance inequality.
-/
noncomputable section
namespace BatchMI.Smooth.Product
open Finset BatchMI.Finite
open scoped Classical
variable {ι S : Type*} [DecidableEq ι] [Fintype ι] [Fintype S]

def patch (J : Finset ι) (x y : ι → S) (i : ι) := if i ∈ J then y i else x i

def toggle (J : Finset ι) : ((ι → S) × (ι → S)) ≃ ((ι → S) × (ι → S)) where
  toFun v := (patch J v.1 v.2, patch J v.2 v.1)
  invFun v := (patch J v.1 v.2, patch J v.2 v.1)
  left_inv := by intro v; ext i <;> by_cases h : i ∈ J <;> simp [patch,h]
  right_inv := by intro v; ext i <;> by_cases h : i ∈ J <;> simp [patch,h]

/-- Half the mean squared difference under the indicated resampling. -/
def cost (f : (ι → S) → ℝ) (J : Finset ι) :=
  avg (fun v : (ι → S) × (ι → S) => (f v.1 - f (patch J v.1 v.2))^2) / 2

omit [Fintype ι] [Fintype S] in
theorem simplify (J K : Finset ι) (x y : ι → S) :
    patch J (patch K x y) (patch K y x) = patch (J \ K ∪ K \ J) x y := by
  funext i
  by_cases h : i ∈ J <;> by_cases g : i ∈ K <;> simp [patch,h,g]

theorem translate (f : (ι → S) → ℝ) (J K : Finset ι) :
    avg (fun v : (ι → S) × (ι → S) =>
      (f (patch K v.1 v.2) - f (patch (J \ K ∪ K \ J) v.1 v.2))^2) = 2*cost f J := by
  have hh := avg_equiv (toggle K)
    (fun v : (ι → S) × (ι → S) => (f v.1 - f (patch J v.1 v.2))^2)
  simp only [toggle,Equiv.coe_fn_mk,simplify] at hh
  rw [hh,cost]; ring

theorem disjoint_cost (f : (ι → S) → ℝ) {J K : Finset ι} (hd : Disjoint J K) :
    cost f (J ∪ K) ≤ cost f J + cost f K := by
  have hh (x y : ι → S) :
      (f x-f (patch (J ∪ K) x y))^2 + (f (patch J x y)-f (patch K x y))^2 ≤
       (f x-f (patch J x y))^2 + (f x-f (patch K x y))^2 +
       (f (patch J x y)-f (patch (J ∪ K) x y))^2 +
       (f (patch K x y)-f (patch (J ∪ K) x y))^2 := by
    linarith only [sq_nonneg (f x + f (patch (J ∪ K) x y) -
      f (patch J x y) - f (patch K x y))]
  have e : (J ∪ K) \ J ∪ J \ (J ∪ K) = K := by
    rw [sdiff_eq_empty_iff_subset.mpr subset_union_left,union_empty]
    ext i
    have h : i ∈ J → i ∉ K := fun hi => disjoint_left.mp hd hi
    simp only [mem_sdiff,mem_union]
    tauto
  have hu : ∀ U, avg (fun v : (ι → S) × (ι → S) =>
      (f v.1 - f (patch U v.1 v.2))^2) = 2*cost f U := by
    intro U; unfold cost; ring
  have h₁ := translate f (J ∪ K) J
  have h₂ := translate f J K
  have h₃ := translate f K J
  rw [e] at h₁
  rw [sdiff_eq_self_of_disjoint hd,sdiff_eq_self_of_disjoint hd.symm] at h₂
  rw [sdiff_eq_self_of_disjoint hd,sdiff_eq_self_of_disjoint hd.symm,union_comm] at h₃
  have h := avg_mono (fun v : (ι → S) × (ι → S) => hh v.1 v.2)
  simp only [avg_add,hu,h₁,h₂,h₃] at h
  linarith

theorem efron_block (f : (ι → S) → ℝ) (J : Finset ι) :
    cost f J ≤ ∑ i ∈ J, cost f {i} := by
  induction J using Finset.induction_on with
  | empty =>
    have he : ∀ x y : ι → S, patch (∅ : Finset ι) x y = x := by
      intro x y; ext; simp [patch]
    simp [cost,he,avg]
  | @insert i U hi ih =>
    rw [sum_insert hi]
    exact (disjoint_cost f (disjoint_singleton_left.mpr hi)).trans (add_le_add le_rfl ih)

theorem full_cost [Nonempty S] (f : (ι → S) → ℝ) :
    cost f univ = (Law.uniform _).variance f := by
  have hh := (Law.uniform _).two_copies f
  have he : ∀ x y : ι → S, patch univ x y = y := by intro x y; ext; simp [patch]
  simp only [Law.uniform_mean] at hh
  rw [cost,avg_prod]
  simp only [he,hh]
  ring

theorem efron_stein [Nonempty S] (f : (ι → S) → ℝ) :
    (Law.uniform _).variance f ≤ ∑ i, cost f {i} := by
  rw [← full_cost]
  exact efron_block _ _

end BatchMI.Smooth.Product

#print axioms BatchMI.Smooth.Product.efron_block
#print axioms BatchMI.Smooth.Product.efron_stein
