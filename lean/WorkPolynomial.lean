import WorkLocal

/-! Explicit degrees in the logarithmic parameter. The dominating work
term comes from parallel repetitions of the masked rejection search. -/
namespace BatchMI.Efficient
open BatchMI.Finite
variable {q m n : ℕ}

theorem rounded_depth (hq : 0 < q) :
    (q+1)*(basisRounds q + 1) + 1 ≤ 2^96 * q^9 := by
  have he : extractDepth q ≤ 1 + roundCount q*panelDepth q :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  unfold basisRounds periods phaseDepth
  apply le_trans (b := (q+1)*(q*(128*q^2)*
    (194*(1 + roundCount q*panelDepth q)+deleteDepth q)+1)+1) (by gcongr)
  unfold roundCount panelDepth classDepth deleteDepth greedyRate layer blockRate
  have h (i : ℕ) (hi : i ≤ 9) := Nat.pow_le_pow_right hq hi
  linarith only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),
    Nat.zero_le (q^9)]

theorem rounded_work (hq : 0 < q) :
    (q+1)*nodeWork q+1 ≤ 2^96 * q^15 := by
  unfold nodeWork basisQueries periods phaseWork extractWork roundCount waveWork
    panelWork classWork deleteWork repeats attemptWork listWork greedyRate layer blockRate
  have h (i : ℕ) (hi : i ≤ 15) := Nat.pow_le_pow_right hq hi
  linarith only [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),
    h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),
    h 14 (by decide),Nat.zero_le (q^15)]

theorem depth_poly (hq : 0 < q) (hm : 0 < m) :
    orderDepth q q m + 1 ≤ 2^96 * m * q^9 := by
  calc
    _ ≤ ((q+1)*(basisRounds q+1)+1)*m := by
      unfold orderDepth nodeDepth
      nlinarith [Nat.mul_le_mul_left q hm]
    _ ≤ _ := (Nat.mul_le_mul_right m (rounded_depth hq)).trans_eq (by ring)

theorem work_poly (hq : 0 < q) (n : ℕ) :
    orderWork q q n + n ≤ 2^96 * n * q^15 := by
  apply le_trans _ ((Nat.mul_le_mul_right n (rounded_work hq)).trans_eq
    (show (2^96)*q^15*n = 2^96*n*q^15 by ring))
  exact le_of_eq (by unfold orderWork; ring)

end BatchMI.Efficient
