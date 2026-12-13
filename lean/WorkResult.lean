import WorkAccuracy

/-!
# The simultaneous finite basis theorem

The same finite distribution of trees gives the prescribed greedy answer
for every seed, the round tail and mean, and the total-query cap.
-/
noncomputable section
namespace BatchMI
open Finset Efficient
open scoped Classical
universe u

def greedyRounds (c n : ℕ) :=
  let q := Efficient.confidence c n
  orderDepth q q (DyadicGrowth.units 3 n)

def greedyQueries (c n : ℕ) :=
  let q := Efficient.confidence c n
  orderWork q q n + n

/-- For any fixed priorities (with ties broken by the supplied linear
order), compute exactly the ordered greedy basis of every Mathlib matroid. -/
theorem efficient_greedy (α : Type u) [Fintype α] [LinearOrder α] (w : α → ℤ)
    (c : ℕ) (hc : 0 < c) :
    ∃ (s : ℕ) (alg : Fin s → BasisTree α),
      GreedyVegas w ((Fintype.card α+1)^c) (greedyRounds c (Fintype.card α))
        (greedyQueries c (Fintype.card α)) s alg := by
  let n := Fintype.card α
  let q := Efficient.confidence c n
  let m := DyadicGrowth.units 3 n
  let _ : NeZero q := ⟨(confidence_pos hc n).ne'⟩
  let _ : NeZero m := ⟨(DyadicGrowth.units_pos _ _).ne'⟩
  obtain ⟨room,he⟩ := tuned α hc
  have hC (M : Rank α) (_ : True) : M.Indep ∅ := by simp [Rank.Indep,M.zero]
  have hn : n+1 ≤ m^3 := (DyadicGrowth.dyadic (a := 3) (by decide) n).1
  have hV : (univ : Finset α).card ≤ m^3 := by rw [card_univ]; exact (Nat.le_succ _).trans hn
  have h := fast_order room hC (by simp) hV w q (room.small univ).le
  simp only [card_univ,ordered_ground] at h
  exact to_vegas (h.bound le_rfl le_rfl he) (Nat.le_self_pow hc.ne' _)

/-- The unordered result requires no order structure on the ground type. -/
theorem efficient_basis (α : Type u) [Fintype α] (c : ℕ) (hc : 0 < c) :
    ∃ (s : ℕ) (alg : Fin s → BasisTree α),
      BasisVegas ((Fintype.card α+1)^c) (greedyRounds c (Fintype.card α))
        (greedyQueries c (Fintype.card α)) s alg := by
  let ord : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  obtain ⟨s,alg,h⟩ := efficient_greedy α 0 c hc
  exact ⟨s,alg,h.toBasisVegas⟩

end BatchMI
#print axioms BatchMI.efficient_greedy
#print axioms BatchMI.efficient_basis
