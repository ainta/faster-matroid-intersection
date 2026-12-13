import BasisTransfer

/-!
# Exact matroid intersection with independence queries

Take s to be the least power of two with s^11 ≥ n+1.
There are O(s^4 log⁵ n) basis layers at pass size s^9. Simulating
one layer takes O(s^3 log³ n) independence rounds. The remaining
shortfall is O(s^7 log⁵ n) and is repaired by exact augmentation.
-/
namespace BatchMI
open Smooth Smooth.Tuning DyadicGrowth BatchMI.Finite
set_option exponentiation.threshold 320

def sevenRounds (n : ℕ) :=
  verifyDepth (factor (256*(48*levels 11 n)) * (units 11 n)^3 *
    Tuning.depth ((units 11 n)^4) (cutoff 11 n)) (lossLimit ((units 11 n)^7) (cutoff 11 n))

def sevenWidth (n c : ℕ) :=
  verifyWidth n ((n+1)^c) (((box 11 n)^48)^310)

variable {α : Type*} [Fintype α]

theorem seven_verified [LinearOrder α] (c : ℕ) :
    Verified (independenceAccess α) ((Fintype.card α+1)^c)
      (sevenWidth (Fintype.card α) c) (sevenRounds (Fintype.card α)) := by
  let n := Fintype.card α
  let l := levels 11 n
  let s := units 11 n
  let J := 4*index 11 n
  have hl : 16 ≤ l := levels_lo _ _
  have hn : n ≤ 2^l := levels_cover (by decide) _
  have hs : 0 < s := units_pos _ _
  have hJ : J ≤ l := by unfold J l levels; omega
  have hn' : n ≤ s^11 := (Nat.le_succ _).trans (dyadic (by decide) n).1
  have he : 2^J = s^4 := by unfold s J units; rw [← pow_mul,Nat.mul_comm 4]
  have hc : n ≤ (s^9)^2 := by
    rw [← pow_mul]
    exact hn'.trans (Nat.pow_le_pow_right hs (by decide))
  have ham : n^2 ≤ 2^J*(s^9)^2 := by
    rw [he,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_left hn' 2 |>.trans_eq (by rw [← pow_mul])
  have hg : n ≤ 2^J*s^7 := by rw [he,← pow_add]; exact hn'
  have h := trial hl hn hJ (pow_pos hs 9) hc ham (pow_pos hs 7) hg
  have hu : s^3 ≤ 2^l := by
    rw [show l = levels 11 n from rfl,levels_eq]
    exact (Nat.pow_le_pow_right hs (by decide : 3 ≤ 11)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hk : 2*s^9 ≤ (2*s^3)^3 := by
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have ho := substitute hl hn hJ (pow_pos hs 3) hu hk h
  have hq := ho.complete ordinary_indep (B:=(n+1)^c) (by positivity)
  apply hq.enlarge
  · apply verifyWidth_mono
    apply (transfer_width hl hn hu).trans
    rw [Nat.mul_comm 48,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (levels_width (a:=11) (by decide) n) 48) 310
  unfold sevenRounds
  rw [he]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (basis_cost _ (pow_pos hs 3))) _) _

theorem seven_eleven (α : Type*) [Fintype α] (c : ℕ) (hc : 0 < c) :
    ∃ (s : ℕ) (alg : Fin s → OracleTree α),
      LasVegas ((Fintype.card α+1)^c) (sevenWidth (Fintype.card α) c)
        (sevenRounds (Fintype.card α)) s alg := by
  let ord : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact (seven_verified c).independence (Nat.le_self_pow hc.ne' _)

end BatchMI
#print axioms BatchMI.seven_eleven
