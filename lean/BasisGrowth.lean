import WorkResult
import WorkPolynomial

/-!
# Cube-root rounds and near-linear total independence queries together

Both big-O statements apply to the same trees. Their round budget holds
in expectation and with high probability. Their work bound is worst-case.
All results include the empty ground type.
-/
noncomputable section
namespace BatchMI
open Efficient Asymptotics Filter
universe u

def greedyMean (c n : ℕ) := (greedyRounds c n:ℝ)+1
def greedyWork (c n : ℕ) := (greedyQueries c n:ℝ)

theorem greedy_rounds_bigO (c : ℕ) (hc : 0 < c) :
    greedyMean c =O[atTop] fun n : ℕ => (n:ℝ)^((1:ℝ)/3) * (Real.log n)^9 := by
  have h (n : ℕ) : greedyRounds c n + 1 ≤
      (2^96*c^9) * (DyadicGrowth.units 3 n)^1 * (DyadicGrowth.cutoff 3 n)^9 := by
    apply (depth_poly (confidence_pos hc n) (DyadicGrowth.units_pos 3 n)).trans_eq
    unfold Efficient.confidence
    ring
  unfold greedyMean
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    DyadicGrowth.envelope_bigO (f := fun n => greedyRounds c n + 1) (a := 3) (by decide) h

theorem greedy_queries_bigO (c : ℕ) (hc : 0 < c) :
    greedyWork c =O[atTop] fun n : ℕ => (n:ℝ) * (Real.log n)^15 := by
  have h (n : ℕ) : greedyQueries c n ≤
      (2^96*c^15) * (DyadicGrowth.units 3 n)^3 * (DyadicGrowth.cutoff 3 n)^15 := by
    have hn : n ≤ (DyadicGrowth.units 3 n)^3 :=
      (Nat.le_succ _).trans (DyadicGrowth.dyadic (a := 3) (by decide) n).1
    apply (work_poly (confidence_pos hc n) n).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)).trans_eq
    unfold Efficient.confidence
    ring
  unfold greedyWork
  have he : (3:ℝ)/3 = 1 := by norm_num
  simpa only [Nat.cast_ofNat,he,Real.rpow_one] using
    DyadicGrowth.envelope_bigO (f := greedyQueries c) (a := 3) (by decide) h

/-- Simultaneous bounds, including any prescribed order. -/
theorem parallel_greedy (c : ℕ) (hc : 0 < c) :
    (∀ (α : Type u) [Fintype α] [LinearOrder α] (w : α → ℤ),
      ∃ (s : ℕ) (alg : Fin s → BasisTree α),
      GreedyVegas w ((Fintype.card α+1)^c) (greedyRounds c (Fintype.card α))
        (greedyQueries c (Fintype.card α)) s alg) ∧
    (greedyMean c =O[atTop] fun n : ℕ => (n:ℝ)^((1:ℝ)/3) * (Real.log n)^9) ∧
    (greedyWork c =O[atTop] fun n : ℕ => (n:ℝ) * (Real.log n)^15) :=
  ⟨fun α _ _ w => efficient_greedy α w c hc,greedy_rounds_bigO c hc,greedy_queries_bigO c hc⟩

/-- The same simultaneous bounds for a basis with no specified order. -/
theorem parallel_basis (c : ℕ) (hc : 0 < c) :
    (∀ (α : Type u) [Fintype α], ∃ (s : ℕ) (alg : Fin s → BasisTree α),
      BasisVegas ((Fintype.card α+1)^c) (greedyRounds c (Fintype.card α))
        (greedyQueries c (Fintype.card α)) s alg) ∧
    (greedyMean c =O[atTop] fun n : ℕ => (n:ℝ)^((1:ℝ)/3) * (Real.log n)^9) ∧
    (greedyWork c =O[atTop] fun n : ℕ => (n:ℝ) * (Real.log n)^15) :=
  ⟨fun α _ => efficient_basis α c hc,greedy_rounds_bigO c hc,greedy_queries_bigO c hc⟩

end BatchMI
#print axioms BatchMI.parallel_greedy
#print axioms BatchMI.parallel_basis
