import WorkVegas
import DyadicGrowth

/-! A logarithmic parameter for all tests, including those made on smaller
restrictions in the prescribed-order recursion. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {n m q c X : ℕ}
set_option exponentiation.threshold 320

def errorFactor (n q m : ℕ) :=
  (q+1)*n*(q*(128*q^2*(194*m*(2+128*(q+2)*(1+(256*q)*(n*2+n*2))))))

theorem error_eq (n q m : ℕ) :
    orderError q q m n n = (errorFactor n q m:ℝ) * gap q := by
  unfold orderError basisError halfError phaseError periods planLimit extractError
    roundCount waveError panelError voteError errorFactor
  push_cast
  ring

theorem error_bound (hx : 2 ≤ X) :
    errorFactor X (256*X) X * X ≤ X^256 := by
  have hp : 0 < X := by omega
  have he : errorFactor X (256*X) X * X ≤ 2^128*X^10 := by
    unfold errorFactor
    linarith only [Nat.pow_le_pow_right hp (by decide : 5 ≤ 10),
      Nat.pow_le_pow_right hp (by decide : 6 ≤ 10),
      Nat.pow_le_pow_right hp (by decide : 7 ≤ 10),
      Nat.pow_le_pow_right hp (by decide : 8 ≤ 10),
      Nat.pow_le_pow_right hp (by decide : 9 ≤ 10),Nat.zero_le (X^10)]
  apply he.trans
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 128)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp (by decide)

theorem size_bound (hx : 2 ≤ X) (hm : m ≤ X) (hq : q ≤ 256*X) :
    4*q*price m ≤ X^256 := by
  have hp : 0 < X := by omega
  calc
    _ ≤ 4*(256*X)*(8388608*X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    _ = 2^33*X^3 := by ring
    _ ≤ X^33*X^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide)

theorem error_control (hx : 2 ≤ X) (hn : n ≤ X) (hm : m ≤ X) (hq : q ≤ 256*X)
    (he : 2^q = X^256) (hc : (n+1)^c ≤ X) :
    orderError q q m n n ≤ 1/((↑((n+1)^c : ℕ)) : ℝ) := by
  have hl : errorFactor n q m * (n+1)^c ≤ 2^q := by
    rw [he]
    apply le_trans _ (error_bound hx)
    unfold errorFactor
    gcongr
  rw [error_eq,gap,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hl

def confidence (c n : ℕ) := c * DyadicGrowth.cutoff 3 n

theorem confidence_pos (hc : 0 < c) (n : ℕ) : 0 < confidence c n :=
  Nat.mul_pos hc (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide)
    (DyadicGrowth.levels_lo 3 n)))

theorem tuned (α : Type*) [Fintype α] (hc : 0 < c) :
    let n := Fintype.card α
    let q := confidence c n
    let m := DyadicGrowth.units 3 n
    Room α q m ∧ orderError q q m n n ≤ 1/(↑((n+1)^c : ℕ) : ℝ) := by
  intro n q m
  let l := DyadicGrowth.levels 3 n
  let X := 2^(l*c)
  have hl : 16 ≤ l := DyadicGrowth.levels_lo _ _
  have hpos : 0 < l*c := Nat.mul_pos (by omega) hc
  have hx : 2 ≤ X := by
    have := Nat.lt_two_pow_self (n := l*c)
    unfold X
    omega
  have hq : q = l*c*256 := by unfold q confidence l DyadicGrowth.cutoff; ring
  have hq' : q ≤ 256*X := by
    rw [hq,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have he : 2^q = X^256 := by rw [hq,pow_mul]
  have hs : n+1 ≤ m^3 := (DyadicGrowth.dyadic (a := 3) (by decide) _).1
  have hu : 2^l = 65536*m^3 := DyadicGrowth.levels_eq _ _
  have hcover : 2^l ≤ X := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ hc)
  have hm : m ≤ X := (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans (by omega)
  have hb : (n+1)^c ≤ X := by
    unfold X
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hn : n < X := by omega
  refine ⟨⟨?_,(size_bound hx hm hq').trans_eq he.symm⟩,error_control hx hn.le hm hq' he hb⟩
  rw [he]
  exact hn.trans_le (Nat.le_self_pow (by decide) _)

end BatchMI.Efficient
#print axioms BatchMI.Efficient.tuned
