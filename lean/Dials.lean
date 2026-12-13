import Affinity

/-!
# Independent finite arrival times

There are 64m time slots. Each element receives q independent marks,
each of which excludes the element with probability 1/(8q). Among the
survivors a quadratic distribution of arrival times gives small changes
in the product law of any group of at most m² elements.
-/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

abbrev Color (q : ℕ) := Fin (8*q)
abbrev Slot (m : ℕ) := Fin (64*m)
abbrev Coin (q m : ℕ) := (Fin q → Color q) × Slot m × Slot m
abbrev Toss (I : Type*) (q m : ℕ) := I → Coin q m
abbrev Mask (I : Type*) (q : ℕ) := I → Color q

variable {q m : ℕ} [NeZero q] [NeZero m]

def live (r : Fin q → Color q) : Prop := ∀ j, r j ≠ 0
def rate (q : ℕ) [NeZero q] := pr (@live q _)

def tick (c : Coin q m) : ℕ :=
  if live c.1 then 1 + max c.2.1.val c.2.2.val else 64*m+1

theorem rate_formula : rate q = (1 - 1/(8*(q:ℝ)))^q := by
  have h := pr_miss (fun a : Color q => a = 0) q
  unfold rate live
  simp only [pr_single,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem rate_bounds : 7/8 ≤ rate q ∧ rate q ≤ 8/9 := by
  let z : ℝ := 1/(8*(q:ℝ))
  have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : (0:ℝ) < q := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h : (q:ℝ)*z = 1/8 := by unfold z; field_simp
  rw [rate_formula]
  change 7/8 ≤ (1-z)^q ∧ (1-z)^q ≤ 8/9
  constructor
  · have hh := one_add_mul_le_pow (show -2 ≤ -z by linarith) q
    rw [← sub_eq_add_neg] at hh
    linarith
  · have hh := one_add_mul_le_pow (show -2 ≤ z by linarith) q
    have hmul : (1-z)^q * (1+(q:ℝ)*z) ≤ 1 := by
      calc
        _ ≤ (1-z)^q * (1+z)^q := mul_le_mul_of_nonneg_left hh (pow_nonneg (by linarith) _)
        _ = ((1-z)*(1+z))^q := (mul_pow _ _ _).symm
        _ ≤ 1^q := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
          (by nlinarith [sq_nonneg z]) _
        _ = _ := one_pow _
    rw [h] at hmul
    linarith

theorem pr_interval {N j : ℕ} (hj : j ≤ N) :
    pr (fun a : Fin N => a.val < j) = (j:ℝ)/N := by
  rw [pr_def,Fintype.card_fin]
  have he : (univ.filter (fun a : Fin N => a.val < j)).card = j := by
    let e : Fin j ↪ Fin N := ⟨fun a => ⟨a.val,a.isLt.trans_le hj⟩,fun _ _ h =>
      Fin.ext (congrArg (fun v : Fin N => v.val) h)⟩
    have hh : univ.filter (fun a : Fin N => a.val < j) = univ.map e := by
      ext a
      simp only [mem_filter,mem_univ,true_and,mem_map]
      exact ⟨fun ha => ⟨⟨a.val,ha⟩,rfl⟩,by
        rintro ⟨b,rfl⟩
        exact b.isLt⟩
    rw [hh,card_map,card_univ,Fintype.card_fin]
  have hh : ∀ d : DecidablePred (fun a : Fin N => a.val < j),
      (@Finset.filter _ (fun a : Fin N => a.val < j) d univ).card = j := by
    intro d
    have hi : d = (fun a : Fin N => Nat.decLt a.val j) := Subsingleton.elim _ _
    rw [hi]
    exact he
  rw [hh]

omit [NeZero m] in
theorem tick_dist {j : ℕ} (hj : j ≤ 64*m) :
    pr (fun c : Coin q m => tick c ≤ j) = rate q * ((j:ℝ)/(64*m))^2 := by
  have he (c : Coin q m) : tick c ≤ j ↔ (live c.1 ∧ c.2.1.val < j ∧ c.2.2.val < j) := by
    unfold tick
    split
    next h => simp only [h,true_and]; omega
    next h => exact iff_of_false (by omega) (fun z => h z.1)
  rw [pr_congr he]
  have hr := pr_both (@live q _) (fun z : Slot m × Slot m => z.1.val < j ∧ z.2.val < j)
  rw [pr_both (fun a : Slot m => a.val < j) (fun a : Slot m => a.val < j),pr_interval hj] at hr
  simpa only [pow_two,rate,Nat.cast_mul,Nat.cast_ofNat] using hr

theorem tick_last :
    pr (fun c : Coin q m => tick c ≤ 64*m) = rate q := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [tick_dist le_rfl,Nat.cast_mul,Nat.cast_ofNat,div_self (by positivity)]
  ring

omit [NeZero m] in
theorem tick_pos (c : Coin q m) : 0 < tick c := by
  unfold tick
  split <;> omega

omit [NeZero m] in
theorem tick_live {c : Coin q m} (h : tick c ≤ 64*m) : live c.1 := by
  unfold tick at h
  split at h
  · assumption
  · omega

end BatchMI.Finite

