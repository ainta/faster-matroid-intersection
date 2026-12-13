import Redraw

/-! # Exchange mass on the boundary of a set

The variance of its selected count and the expected number of its
bits changed by redrawing the exterior are bounded by the same sum of
Laplacian weights.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical
variable {α S : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]

namespace Network
variable (A : Network α)

def out (J : Finset α) (i : α) := ∑ k ∈ univ \ J, A.w i k

theorem out_nn (J : Finset α) (i : α) : 0 ≤ A.out J i := sum_nonneg fun _ _ => A.pos _ _

theorem energy_flag (J : Finset α) :
    A.energy (fun i => flag (i ∈ J)) = ∑ i ∈ J, A.out J i := by
  rw [energy_eq]
  have he (i : α) (hi : i ∈ J) : A.lap (fun j => flag (j∈J)) i = A.out J i := by
    have hh : univ \ J = univ.filter (fun k => k ∉ J) := by ext; simp
    rw [lap,out,hh,sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hk : k ∈ J <;> simp [hk,hi]
  trans ∑ i ∈ univ.filter (fun i => i ∈ J), A.out J i
  · rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · rw [he i hi,if_pos hi,flag_yes hi,one_mul]
    simp [hi]
  simp

omit [Nonempty S] in
theorem outside_cost {X : (α → S) → α → ℝ} (ha : Scores.dominates A X)
    (J : Finset α) {i : α} (hi : i ∈ J) :
    Product.cost (fun o => X o i) (univ \ J) ≤ A.out J i := by
  apply (Product.efron_block _ _).trans
  apply sum_le_sum
  intro k hk
  rw [A.sym]
  exact ha k i (fun h => (mem_sdiff.mp hk).2 (h.symm ▸ hi))

end Network

namespace Scores

omit [Fintype S] [Nonempty S] in
theorem two_total (M : Rank α) (z : α → S → ℝ) (i j : α) (hne : i ≠ j) :
    (fun o => ∑ k, flag (k ∈ ({i,j} : Finset α)) * bits M z o k) =
    Bits.total (event M z i) (event M z j) := by
  funext o
  calc
    _ = ∑ k ∈ univ.filter (fun k => k ∈ ({i,j} : Finset α)), bits M z o k := by
      rw [sum_filter]
      exact sum_congr rfl fun _ _ => by simp [flag]
    _ = _ := by
      rw [show univ.filter (fun k => k ∈ ({i,j} : Finset α)) = {i,j} by ext; simp,
        sum_pair hne]
      rfl

theorem cross_estimate (M : Rank α) (z : α → S → ℝ) (A : Network α)
    (h : dominates A (bits M z)) {i j : α} (hne : i ≠ j) :
    Bits.var (Bits.total (event M z i) (event M z j)) ≤
        2*(A.out {i,j} i + A.out {i,j} j) ∧
    Product.cost (fun o => bits M z o i) (univ \ {i,j}) +
    Product.cost (fun o => bits M z o j) (univ \ {i,j}) ≤
        A.out {i,j} i + A.out {i,j} j := by
  constructor
  · have hh := (robust_of_swap M z A h).2 (fun k => flag (k ∈ ({i,j} : Finset α)))
    rw [two_total M z i j hne,A.energy_flag,sum_pair hne] at hh
    simpa only [Bits.var,Law.variance,Law.uniform_mean] using hh
  exact add_le_add (A.outside_cost h _ (by simp)) (A.outside_cost h _ (by simp))

end Scores
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Network.energy_flag
#print axioms BatchMI.Smooth.Scores.cross_estimate
