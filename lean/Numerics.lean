import FiniteBasis

/-! Explicit polynomial budgets for the finite-seed construction. -/
namespace BatchMI.Finite
open Finset
variable {α : Type*} [Fintype α] {n m l p q B : ℕ}

/-- The parameter L in the black-box reduction. -/
def factor (q : ℕ) := 16896*q^3

theorem basis_cost (q : ℕ) (hm : 0 < m) :
    basisDepth q (2*m) ≤ factor q * m := by
  unfold basisDepth halfDepth periods len factor
  calc
    _ ≤ 132*m*(128*q^2)*q := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem base_two (hl : 16 ≤ l) : 65536 ≤ 2^l :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hl

theorem rows_bound (hl : 16 ≤ l) : 256*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have := base_two hl
    rw [pow_succ]
    omega

theorem big_budget (hl : 16 ≤ l) (hn : Fintype.card α ≤ 2^l) :
    Budget α (256*l) ((2^l)^16) := by
  have hp := base_two hl
  have hs : 2^l ≤ (2^l)^16 := Nat.le_self_pow (by decide) _
  constructor
  · omega
  · exact hn.trans hs
  · calc
      _ ≤ 2^l * 2^l := Nat.mul_le_mul (by omega) (rows_bound hl)
      _ = (2^l)^2 := (sq _).symm
      _ ≤ (2^l)^16 := Nat.pow_le_pow_right (by omega) (by decide)
  · rw [← pow_mul,← pow_mul,← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)

def denominator (n m l B : ℕ) := 1 + calls n m l * B

theorem denom_bound (hp : 65536 ≤ p) (hn : n ≤ p) (hm : m ≤ p)
    (hl : l+1 ≤ p) (he : 2^l = p) (hb : B ≤ p) : denominator n m l B ≤ 13*p^6 := by
  have batch : batches m l ≤ 2*p^3 := by
    unfold batches
    rw [show 2*p^3 = 2*p^2*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) hl
  have nc : calls n m l ≤ 12*p^5 := by
    unfold calls
    rw [he]
    calc
      _ ≤ 4*p + (4*p*p)*(2*p^3) := Nat.add_le_add (Nat.mul_le_mul_left 4 hn)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hn)) batch)
      _ ≤ 4*p^5 + (4*p*p)*(2*p^3) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) p)) _
      _ = _ := by ring
  unfold denominator
  have hpos : 0 < p := by omega
  calc
    _ ≤ p^6 + 12*p^5*p := Nat.add_le_add (pow_pos hpos _) (Nat.mul_le_mul nc hb)
    _ = _ := by ring

theorem resources (hp : 65536 ≤ p) (hq : q ≤ p) {t D : ℕ}
    (ht : t ≤ p^2) (hd : D ≤ 13*p^6) : 4*(factor q*t)*D ≤ p^16 := by
  have h1 : 878592 ≤ p^2 := by
    exact (show 878592 ≤ 65536^2 by decide).trans (Nat.pow_le_pow_left hp _)
  calc
    _ ≤ 4*(16896*p^3*p^2)*(13*p^6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)) ht)) hd
    _ = 878592*p^11 := by ring
    _ ≤ p^2*p^11 := Nat.mul_le_mul_right _ h1
    _ = p^13 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

set_option exponentiation.threshold 320

theorem small_width (hp : 65536 ≤ p) (hn : n ≤ p) (hm : m ≤ p^2) :
    queryWidth n (2*m) (p^16) ≤ 518*p^308 := by
  have hp0 : 0 < p := by omega
  have ha : (p^16)^4+(p^16)^6*(p^16)^13 ≤ 2*p^304 := by
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_right hp0 (by decide)) le_rfl
  have hb : 64*(2*m)+1 ≤ 129*p^2 := by
    have hpos : 0 < p^2 := pow_pos hp0 _
    omega
  have hc : 2*(n*((64*(2*m)+1)*n))+1 ≤ 259*p^4 := by
    calc
      _ ≤ 2*(p*((129*p^2)*p))+p^4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.mul_le_mul hn (Nat.mul_le_mul hb hn))) (pow_pos hp0 _)
      _ = _ := by ring
  exact (Nat.mul_le_mul ha hc).trans_eq (by ring)

theorem full_width (hp : 65536 ≤ p) (hn : n ≤ p) (he : 2^l = p)
    {u v : ℕ} (h1 : u ≤ 518*p^308) (h2 : v ≤ 518*p^308) :
    width n l u v ≤ p^311 := by
  unfold width
  rw [he]
  have hp0 : 0 < p := by omega
  have h3 : 2*((n+1)*n)+2 ≤ 6*p^2 := by
    calc
      _ ≤ 2*((2*p)*p)+2*p^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hn))
          (Nat.le_mul_of_pos_right _ (pow_pos hp0 _))
      _ = _ := by ring
  calc
    _ ≤ 4*p*(518*p^308) + 4*p*p*(518*p^308) + 6*p^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) h1)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) h2)) h3
    _ = 2072*p^309 + 2072*p^310 + 6*p^2 := by ring
    _ ≤ 2072*p^310 + 2072*p^310 + 6*p^310 := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by decide))) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by decide)))
    _ = 4150*p^310 := by ring
    _ ≤ p*p^310 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' p 310).symm

end BatchMI.Finite

