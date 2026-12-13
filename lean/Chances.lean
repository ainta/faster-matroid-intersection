import Exclusion

/-!
# Many simultaneous witnesses

Each experiment first chooses an exclusion row and a mask. It tries many
fresh completions with that row fixed. A candidate is marked if it is
excluded and at least one completion witnesses it.
-/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {q m R : ℕ} [NeZero q] [NeZero m]

abbrev Rep (I : Type*) (q m R : ℕ) := Fin (R^13) → Toss I q m
abbrev Attempt (I : Type*) (q m R : ℕ) := Fin q × Mask I q × Rep I q m R

def hit (F : Toss I q m → Prop) (x : I) (a : Attempt I q m R) :=
  a.2.1 x = 0 ∧ ∃ e, F (fixRow a.1 a.2.1 (a.2.2 e))

theorem witness_repeat (F : Toss I q m → Prop) (j : Fin q) (D : Mask I q)
    (hr : 8*q ≤ R) (hg : 1/(2*q*(R:ℝ)^10) ≤ density F j D) :
    1/2 ≤ pr (fun r : Rep I q m R => ∃ e, F (fixRow j D (r e))) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hR : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  let E (r : Toss I q m) := F (fixRow j D r)
  have hmin : 2 ≤ (↑(R^13 : ℕ) : ℝ) * pr E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity))
    rw [Nat.cast_pow]
    have hbig : 4*(q:ℝ) ≤ (R:ℝ)^3 := by
      have h1 : 4*q ≤ R^3 := (show 4*q ≤ R by omega).trans
        (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      exact_mod_cast h1
    field_simp
    nlinarith
  have h := miss_bound E (by norm_num) hmin
  have hcom : pr (fun r : Rep I q m R => ∀ e, ¬E (r e)) =
      1-pr (fun r : Rep I q m R => ∃ e, E (r e)) :=
    pr_complement (fun r => not_exists.symm)
  rw [hcom] at h
  change 1/2 ≤ pr (fun r : Rep I q m R => ∃ e, E (r e))
  linarith

theorem mark_good (F : Toss I q m → Prop) (x : I) (hi : Ignores F x)
    (j : Fin q) (hr : 8*q ≤ R)
    (hg : 1/2 ≤ pr (fun D => 1/(2*q*(R:ℝ)^10) ≤ density F j D)) :
    1/(32*q) ≤ pr (fun z : Mask I q × Rep I q m R => hit F x (j,z)) := by
  let good (D : Mask I q) := 1/(2*q*(R:ℝ)^10) ≤ density F j D
  let ok (D : Mask I q) := D x = 0 ∧ good D
  have ho : pr ok = (1/(8*q)) * pr good := by
    have h := pr_unseen x (fun y : Color q => y = 0) good (fun y D => by
      unfold good
      rw [density_ignore hi])
    rw [pr_single,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  have lower : (1/2) * pr ok ≤ pr (fun z : Mask I q × Rep I q m R => hit F x (j,z)) := by
    rw [pr_prod]
    change (1/2)*avg (fun D => flag (ok D)) ≤ _
    rw [← avg_mul]
    apply avg_mono
    intro D
    by_cases h : ok D
    · rw [flag_yes h,mul_one]
      apply (witness_repeat F j D hr h.2).trans
      exact pr_mono (fun _ h' => ⟨h.1,h'⟩)
    · rw [flag_no h,mul_zero]
      exact pr_nonneg _
  apply le_trans _ lower
  rw [ho]
  have hp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ = 1/2 * (1/(8*(q:ℝ)) * (1/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (by positivity)) (by norm_num)

theorem mark_rate (F : Toss I q m → Prop) (x : I) (hi : Ignores F x)
    (hr : 8*q ≤ R) (hb : 2*R^10 < 2^q)
    (hf : 1/(R:ℝ)^10 ≤ pr F) :
    1/(32*(q:ℝ)^2) ≤ pr (fun a : Attempt I q m R => hit F x a) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hR : 0 < R := by omega
  obtain ⟨j,hj⟩ := good_row F (by positivity) hf (by exact_mod_cast hb)
  have h := mark_good F x hi j hr hj
  rw [pr_prod]
  unfold avg
  rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
  calc
    _ = 1/(32*(q:ℝ)) := by field_simp
    _ ≤ _ := h.trans (single_le_sum
      (f := fun k : Fin q => pr (fun z : Mask I q × Rep I q m R => hit F x (k,z)))
      (fun i _ => pr_nonneg _) (mem_univ j))

def marked (F : I → Toss I q m → Prop) (G : Finset I) (a : Attempt I q m R) :=
  G.filter fun x => hit (F x) x a

def enough (q : ℕ) (G D : Finset I) := G.card ≤ 64*q^2 * D.card

theorem many_marks (F : I → Toss I q m → Prop) (G : Finset I)
    (hi : ∀ x, Ignores (F x) x) (hr : 8*q ≤ R) (hb : 2*R^10 < 2^q)
    (hf : ∀ x ∈ G, 1/(R:ℝ)^10 ≤ pr (F x)) :
    1/(64*(q:ℝ)^2) ≤ pr (fun a : Attempt I q m R => enough q G (marked F G a)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have den : 0 < 64*(q:ℝ)^2 := by positivity
  rcases G.eq_empty_or_nonempty with hem|hne
  · rw [hem]
    have hl : 1 ≤ 64*(q:ℝ)^2 := by exact_mod_cast
      (Nat.one_le_iff_ne_zero.mpr (by positivity : 64*q^2 ≠ 0))
    simp only [enough,card_empty,Nat.zero_le,pr,flag_yes trivial,avg_const]
    exact (div_le_iff₀ den).mpr (by linarith)
  let X (a : Attempt I q m R) : ℝ := (marked F G a).card
  have hlow : (G.card:ℝ) * (1/(32*(q:ℝ)^2)) ≤ avg X := by
    have low := sum_le_sum (s := G) (fun x hx =>
      mark_rate (F x) x (hi x) hr hb (hf x hx))
    rw [sum_const,nsmul_eq_mul] at low
    apply low.trans
    exact le_of_eq (avg_card G (fun x (a : Attempt I q m R) => hit (F x) x a)).symm
  have up (a : Attempt I q m R) : X a ≤ (G.card:ℝ) := by
    unfold X marked
    exact_mod_cast card_filter_le G (fun x => hit (F x) x a)
  have tail := avg_tail X (c := G.card/(64*(q:ℝ)^2)) (by positivity) up
  have cmp : pr (fun a => G.card/(64*(q:ℝ)^2) ≤ X a) ≤
      pr (fun a : Attempt I q m R => enough q G (marked F G a)) := by
    apply pr_mono
    intro a ha
    rw [div_le_iff₀ den,mul_comm] at ha
    unfold enough
    unfold X at ha
    exact_mod_cast ha
  apply le_trans _ cmp
  have hp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hp
  rw [show (G.card:ℝ)*(1/(32*(q:ℝ)^2)) =
    G.card/(64*(q:ℝ)^2)+(G.card:ℝ)*(1/(64*(q:ℝ)^2)) by ring] at hlow
  linarith only [hlow,tail]

theorem missing_marks (F : I → Toss I q m → Prop) (G : Finset I)
    (hi : ∀ x, Ignores (F x) x) (hr : 8*q ≤ R) (hb : 2*R^10 < 2^q)
    (hf : ∀ x ∈ G, 1/(R:ℝ)^10 ≤ pr (F x)) :
    pr (fun z : Fin (R^6) → Attempt I q m R =>
      ∀ t, ¬enough q G (marked F G (z t))) ≤ 1/(R:ℝ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hR : 0 < R := by omega
  apply miss_bound (fun a : Attempt I q m R => enough q G (marked F G a)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (many_marks F G hi hr hb hf) (by positivity))
  have hi' : (64:ℝ)*q^2 ≤ (R:ℝ)^5 := by
    have h1 : (8*q)^2 ≤ R^2 := Nat.pow_le_pow_left hr _
    have h2 : R^2 ≤ R^5 := Nat.pow_le_pow_right hR (by decide)
    rw [mul_pow] at h1
    exact_mod_cast (show 64*q^2 ≤ R^5 from h1.trans h2)
  rw [Nat.cast_pow]
  field_simp
  nlinarith

end BatchMI.Finite

