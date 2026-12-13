import TrialBudget
import RankVegas
import DyadicGrowth

/-!
# Exact matroid intersection in square-root time with rank queries

The short run uses a simultaneous guess of the target rank and a
certificate. Every unsuccessful short run is followed by a bounded
deterministic fallback. The conclusion is about ordinary rank queries
on two Mathlib matroids, including the actual number of rounds used.
-/
namespace BatchMI
namespace Smooth.Tuning

theorem verifyWidth_mono (n B : ℕ) {p q : ℕ} (h : p ≤ q) :
    verifyWidth n B p ≤ verifyWidth n B q :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

end Smooth.Tuning

open Smooth Smooth.Tuning DyadicGrowth

def rankRounds (n : ℕ) :=
  verifyDepth (Tuning.depth (units 2 n) (cutoff 2 n)) (lossLimit (units 2 n) (cutoff 2 n))
def rankWidth (n c : ℕ) := verifyWidth n ((n+1)^c) ((box 2 n)^42)

variable {α : Type*} [Fintype α]

theorem rank_verified [LinearOrder α] (c : ℕ) :
    Verified (rankAccess α) ((Fintype.card α+1)^c) (rankWidth (Fintype.card α) c)
      (rankRounds (Fintype.card α)) := by
  let n := Fintype.card α
  let l := levels 2 n
  let J := index 2 n
  let k := n+1
  have hl : 16 ≤ l := levels_lo _ _
  have hn : n ≤ 2^l := levels_cover (by decide) _
  have hJ : J ≤ l := by unfold J l levels; omega
  have hc : n ≤ k^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have ham : n^2 ≤ 2^J*k^2 := (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hg : n ≤ 2^J * (units 2 n) := by
    change n ≤ units 2 n * units 2 n
    rw [← pow_two]
    exact (Nat.le_succ n).trans (dyadic (a:=2) (by decide) n).1
  have hs := trial hl hn hJ (Nat.succ_pos n) hc ham (units_pos 2 n) hg
  have hq := hs.rank.complete ordinary_rank (B:=(n+1)^c) (by positivity)
  apply hq.enlarge _ le_rfl
  apply verifyWidth_mono
  have hp : 2 ≤ 2^l := (show 2 ≤ 65536 by decide).trans (Finite.base_two hl)
  apply le_trans _ (Nat.pow_le_pow_left (levels_width (a:=2) (by decide) n) 42)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hp)).trans_eq (by
    change (2^l)^40*(2^l*2^l) = (2^l)^42
    rw [← pow_two,← pow_add])

theorem rank_half (α : Type*) [Fintype α] (c : ℕ) (hc : 0 < c) :
    ∃ (s : ℕ) (alg : Fin s → RankTree α),
      RankLasVegas ((Fintype.card α+1)^c) (rankWidth (Fintype.card α) c)
        (rankRounds (Fintype.card α)) s alg := by
  let ord : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact (rank_verified c).rank (Nat.le_self_pow hc.ne' _)

end BatchMI
#print axioms BatchMI.rank_half
