import ParallelBound
import Mathlib.Data.Nat.Log

/-!
# A bound for every finite ground type and every positive accuracy exponent

Set n = card α and c ≥ 1. The short run uses poly(n) queries per round
and at most T rounds, with T^4 ≤ (16(n+1))^3 times a polylogarithm.
It either returns an optimum or explicitly asks for fallback. At most a
1/(n+1)^c fraction of seeds can ask for fallback on any one input.
-/

namespace BatchMI
variable {α : Type*} [Fintype α]

theorem ZeroError.relax {B b s p d : ℕ} (h : ZeroError α B s p d)
    (hb : 0 < b) (hle : b ≤ B) : ZeroError α b s p d := by
  obtain ⟨hs,_,⟨G,hg,ht⟩,hf⟩ := h
  exact ⟨hs,hb,⟨G,fun x => (Nat.mul_le_mul_right _ hle).trans (hg x),ht⟩,hf⟩

def digits (n : ℕ) := Nat.clog 16 (n+1)
def sizeParam (n : ℕ) := 2^(digits n)
def accuracy (n c : ℕ) := 16 + 4*c*digits n
def widthLimit (n c : ℕ) := (65536 * (16*(n+1))^c)^311
def logFactor (n c : ℕ) := 7 * (16896 * (256*accuracy n c)^3) * (accuracy n c+1)
def rounds (n c : ℕ) := roundLimit (sizeParam n) (accuracy n c)

theorem size_spec (n : ℕ) : n+1 ≤ (sizeParam n)^4 ∧ (sizeParam n)^4 ≤ 16*(n+1) := by
  unfold sizeParam digits
  rw [← pow_mul,Nat.mul_comm _ 4,pow_mul]
  refine ⟨Nat.le_pow_clog (by decide : 1 < 16) _,?_⟩
  by_cases h : 1 < n+1
  · have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 16) h
    have pos := Nat.clog_pos (by decide : 1 < 16) h
    have he : Nat.clog 16 (n+1) = (Nat.clog 16 (n+1)).pred+1 :=
      (Nat.succ_pred_eq_of_pos pos).symm
    change 16^Nat.clog 16 (n+1) ≤ _
    rw [he,pow_succ']
    exact Nat.mul_le_mul_left _ lt.le
  · have hn : n = 0 := by omega
    subst n
    decide

theorem round_spec (n c : ℕ) :
    (rounds n c)^4 ≤ (16*(n+1))^3 * (logFactor n c)^4 := by
  have he : rounds n c = (sizeParam n)^3 * logFactor n c := by
    unfold rounds roundLimit logFactor
    ring
  rw [he,mul_pow,← pow_mul,Nat.mul_comm 3 4,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (size_spec n).2 _)

set_option exponentiation.threshold 320 in
theorem exact_three_quarters (α : Type*) [Fintype α] (c : ℕ) (hc : 0 < c) :
    ∃ s, ZeroError α ((Fintype.card α+1)^c) s
      (widthLimit (Fintype.card α) c) (rounds (Fintype.card α) c) ∧
      (rounds (Fintype.card α) c)^4 ≤
        (16*(Fintype.card α+1))^3 * (logFactor (Fintype.card α) c)^4 := by
  let n := Fintype.card α
  let m := sizeParam n
  let l := accuracy n c
  have hs : n+1 ≤ m^4 ∧ m^4 ≤ 16*(n+1) := size_spec n
  have hm : 0 < m := pow_pos (by decide : 0 < 2) _
  have hl : 16 ≤ l := Nat.le_add_right _ _
  have he : 2^l = 65536 * (m^4)^c := by
    unfold l accuracy m sizeParam
    rw [pow_add,← pow_mul,← pow_mul]
    congr 2
    ring
  have lo : m^4 ≤ 2^l := by
    rw [he]
    exact (Nat.le_self_pow hc.ne' _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hi : 2^l ≤ 65536 * (16*(n+1))^c := by
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.2 _)
  have target : (n+1)^c ≤ 2^l := by
    rw [he]
    exact (Nat.pow_le_pow_left hs.1 _).trans (Nat.le_mul_of_pos_left _ (by decide))
  let ord : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have hn : Fintype.card α ≤ m^4 := (Nat.le_succ _).trans hs.1
  obtain ⟨s,trial⟩ := parallel_intersection hm hn hl (hn.trans lo)
    ((Nat.le_self_pow (by decide) m).trans lo)
  exact ⟨s,(trial.relax (pow_pos (Nat.succ_pos n) _) target).more_width
    (Nat.pow_le_pow_left hi _),round_spec n c⟩

end BatchMI
#print axioms BatchMI.exact_three_quarters

