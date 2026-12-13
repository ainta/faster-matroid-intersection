import Numerics

/-!
# Exact parallel matroid intersection

The only hypotheses are numerical. The result uses the yes/no queries
about two Mathlib matroids in Exact.lean. The explicit polynomial width
is deliberately generous to simplify the finite sampling argument.
-/
namespace BatchMI
open Finset
open BatchMI.Finite
set_option exponentiation.threshold 320
variable {α : Type*} [Fintype α]

theorem ZeroError.more_width {B s p d w : ℕ} (h : ZeroError α B s p d)
    (hp : p ≤ w) : ZeroError α B s w d := by
  obtain ⟨hs,hB,⟨G,hg,ht⟩,hf⟩ := h
  refine ⟨hs,hB,⟨G,hg,?_⟩,hf.mono (fun _ h => h) hp le_rfl⟩
  exact fun i => (ht i).mono (fun _ h => h) hp le_rfl

def roundLimit (m l : ℕ) := 7*(16896*(256*l)^3)*m^3*(l+1)

variable [LinearOrder α]

/-- A finite bound on the number of parallel query rounds, including
the final verification. No outside algorithm or matroid theorem is assumed. -/
theorem parallel_intersection {m l : ℕ} (hm : 0 < m) (hn : Fintype.card α ≤ m^4)
    (hl : 16 ≤ l) (hn' : Fintype.card α ≤ 2^l) (hm' : m ≤ 2^l) :
    ∃ s, ZeroError α (2^l) s ((2^l)^311) (roundLimit m l) := by
  let p := 2^l
  let q := 256*l
  let n := Fintype.card α
  let D := denominator n m l p
  have hp : 65536 ≤ p := base_two hl
  have hpos : 0 < p := by omega
  have hq : q ≤ p := rows_bound hl
  have qpos : 0 < q := by unfold q; omega
  let : NeZero q := ⟨qpos.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  have h1 : l+1 ≤ p := by unfold q at hq; omega
  have bound : D ≤ 13*p^6 := denom_bound hp hn' hm' h1 rfl le_rfl
  have bud : Budget α q (p^16) := big_budget hl hn'
  have h2 : m^2 ≤ p^2 := Nat.pow_le_pow_left hm' _
  have h3 : m ≤ p^2 := hm'.trans (Nat.le_self_pow (by decide) _)
  have initSize : 2*n ≤ (2*m^2)^3 := by
    calc
      _ ≤ 2*m^4 := Nat.mul_le_mul_left 2 hn
      _ ≤ 8*m^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide))
      _ = _ := by ring
  have smallSize : 2*m^3 ≤ (2*m)^3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have ok (t : ℕ) (ht : 0 < t) (ht' : t ≤ p^2) :
      4 * basisDepth q (2*t) * D ≤ p^16 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (basis_cost q ht))).trans
      (resources hp hq ht' bound)
  have init := basis_routine bud initSize (ok _ (pow_pos hm _) h2)
  have small := basis_routine bud smallSize (ok _ hm h3)
  have hL : 0 < factor q := Nat.mul_pos (by decide) (pow_pos qpos _)
  have hd : 0 < D := by unfold D denominator; omega
  have hc : calls n m l * p ≤ D := Nat.le_add_left _ _
  have h := exact_parallel_mathlib hm hn hn' hL
    (basis_cost q (pow_pos hm _)) (basis_cost q hm)
    (pow_pos (seeds_pos α q (2*m^2) (p^16)) _)
    (pow_pos (seeds_pos α q (2*m) (p^16)) _) hpos hd hc init small
  exact ⟨_,h.more_width
    (full_width hp hn' rfl (small_width hp hn' h2) (small_width hp hn' h3))⟩

end BatchMI
#print axioms BatchMI.parallel_intersection

