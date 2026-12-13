import RankHalf

/-!
# Replacing the basis queries by ordinary independence queries

There are at most U^40 requests per batch and U^7 adaptive layers.
Use a failure denominator U^48 for a single basis computation. This
accounts for every simulated call, including branches depending on
earlier answers.
-/
namespace BatchMI.Smooth.Tuning
open BatchMI.Finite
set_option exponentiation.threshold 320

variable {l J k g m : ℕ}
variable {α : Type*} [Fintype α] [LinearOrder α]

theorem depth_bound (hl : 16 ≤ l) (hj : J ≤ l) :
    depth (2^J) (256*l) ≤ (2^l)^7 := by
  have hh : 32768 ≤ 2^l := (by decide : 32768 ≤ 65536).trans (base_two hl)
  have hu : 2^J ≤ 2^l := Nat.pow_le_pow_right (by decide) hj
  apply (Nat.mul_le_mul (Nat.mul_le_mul hh hu) (Nat.pow_le_pow_left (rows_bound hl) 5)).trans_eq
  rw [← pow_two,← pow_add]

theorem enough_calls (hl : 16 ≤ l) (hj : J ≤ l) :
    4*((2^l)^40 * depth (2^J) (256*l)) ≤ 2^(48*l) := by
  have hu : 4 ≤ 2^l := (by decide : 4 ≤ 65536).trans (base_two hl)
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul_left _ (depth_bound hl hj))).trans_eq
  rw [← pow_add,← pow_succ',← pow_mul,Nat.mul_comm l]

omit [LinearOrder α] in
theorem transfer_width (hl : 16 ≤ l) (hn : Fintype.card α ≤ 2^l) (hm : m ≤ 2^l) :
    (2^l)^40 * queryWidth (Fintype.card α) (2*m) ((2^(48*l))^16) ≤ (2^(48*l))^310 := by
  let V : ℕ := 2^(48*l)
  have hp : 65536 ≤ V := base_two (by omega)
  have h₁ : 2^l ≤ V := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (2^l)^40 ≤ V := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ := small_width hp (hn.trans h₁) ((hm.trans h₁).trans (Nat.le_self_pow (by decide) V))
  have h₄ : 518 ≤ V := by omega
  apply (Nat.mul_le_mul h₂ (h₃.trans (Nat.mul_le_mul_right _ h₄))).trans_eq
  rw [← pow_succ',← pow_succ']

theorem substitute (hl : 16 ≤ l) (hn : Fintype.card α ≤ 2^l) (hj : J ≤ l)
    (hm : 0 < m) (hu : m ≤ 2^l) (hk : 2*k ≤ (2*m)^3)
    (h : Promise α k ((2^l)^40) (depth (2^J) (256*l)) g) :
    Approx (independenceAccess α)
      ((2^l)^40 * queryWidth (Fintype.card α) (2*m) ((2^(48*l))^16))
      (basisDepth (256*(48*l)) (2*m) * depth (2^J) (256*l)) g := by
  let q := 256*(48*l)
  let V : ℕ := 2^(48*l)
  have hq : 0 < q := by unfold q; omega
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (2*m) := ⟨by omega⟩
  have hp : 16 ≤ 48*l := by omega
  have hV : 65536 ≤ V := base_two hp
  have h₁ : 2^l ≤ V := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : V ≤ V^6 := Nat.le_self_pow (by decide) V
  have h₂ : V ≤ 13*V^6 := hv.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hh : 4*basisDepth q (2*m)*V ≤ V^16 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (basis_cost q hm))).trans
      (resources hV (rows_bound hp) ((hu.trans h₁).trans (Nat.le_self_pow (by decide) V)) h₂)
  have b : Budget α q (V^16) := big_budget hp (hn.trans h₁)
  have hr := basis_routine b hk hh
  exact h.independence (by positivity : 0 < 2^(48*l))
    (pow_pos (seeds_pos α q (2*m) (V^16)) _) (enough_calls hl hj) hr

end BatchMI.Smooth.Tuning
#print axioms BatchMI.Smooth.Tuning.substitute
