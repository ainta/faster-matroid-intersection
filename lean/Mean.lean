import Exact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite uniform probability, written with ordinary sums. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

def avg (f : A → ℝ) : ℝ := (∑ a, f a) / Fintype.card A
def flag (P : Prop) : ℝ := if P then 1 else 0
def pr (P : A → Prop) : ℝ := avg fun a => flag (P a)

@[simp] theorem flag_yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] theorem flag_no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp
theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h,flag]
theorem flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [h,flag]

theorem avg_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

@[simp] theorem avg_const [Nonempty A] (r : ℝ) : avg (fun _ : A => r) = r := by
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := A)).ne'
  simp [avg,ha,mul_comm]

theorem avg_le [Nonempty A] {f : A → ℝ} {b : ℝ} (h : ∀ a, f a ≤ b) : avg f ≤ b :=
  (avg_mono h).trans_eq (avg_const b)

theorem avg_add (f g : A → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : A → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul (r : ℝ) (f : A → ℝ) : avg (fun a => r * f a) = r * avg f := by
  simp [avg,← mul_sum,mul_div_assoc]

theorem avg_mul' (f : A → ℝ) (r : ℝ) : avg (fun a => f a * r) = avg f * r := by
  simp [avg,← sum_mul,div_mul_eq_mul_div]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : A → ι → ℝ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_prod (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul]
  ring

theorem avg_comm (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

theorem avg_equiv (e : A ≃ B) (f : B → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp,Fintype.card_congr e]

theorem pr_def (P : A → Prop) :
    pr P = ((univ.filter P).card : ℝ) / Fintype.card A := by
  simp [pr,avg,flag,sum_boole]

theorem pr_congr {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) : pr P = pr Q :=
  congrArg pr (funext fun a => propext (h a))

theorem pr_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : pr P ≤ pr Q := by
  apply avg_mono
  intro a
  by_cases ha : P a
  · simp [ha,h a ha]
  · rw [flag_no ha]
    exact flag_nonneg _

theorem pr_or (P Q : A → Prop) : pr (fun a => P a ∨ Q a) ≤ pr P + pr Q := by
  unfold pr
  rw [← avg_add]
  apply avg_mono
  intro a
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq]

theorem pr_nonneg (P : A → Prop) : 0 ≤ pr P := avg_nonneg fun _ => flag_nonneg _
theorem pr_le [Nonempty A] (P : A → Prop) : pr P ≤ 1 := avg_le fun _ => flag_le _

theorem pr_equiv (e : A ≃ B) (P : B → Prop) : pr (fun x => P (e x)) = pr P :=
  avg_equiv e (fun x => flag (P x))

theorem pr_prod (P : A × B → Prop) :
    pr P = avg (fun a => pr (fun b => P (a,b))) := avg_prod _

theorem pr_both (P : A → Prop) (Q : B → Prop) :
    pr (fun z : A × B => P z.1 ∧ Q z.2) = pr P * pr Q := by
  rw [pr_prod]
  simp only [pr,flag_and,avg_mul,avg_mul']

theorem pr_fst [Nonempty B] (P : A → Prop) : pr (fun z : A × B => P z.1) = pr P := by
  rw [pr_prod]
  simp [pr]

theorem pr_snd [Nonempty A] (P : B → Prop) : pr (fun z : A × B => P z.2) = pr P := by
  rw [pr_prod]
  simp

theorem pr_not [Nonempty A] (P : A → Prop) : pr (fun x => ¬P x) = 1 - pr P := by
  simp only [pr,flag_not,avg_sub,avg_const]

theorem pr_union {ι : Type*} (s : Finset ι) (P : ι → A → Prop) :
    pr (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, pr (P i) := by
  unfold pr
  rw [← avg_sum s (fun a i => flag (P i a))]
  apply avg_mono
  intro a
  by_cases he : ∃ i ∈ s, P i a
  · rw [flag_yes he]
    obtain ⟨i,hi,hp⟩ := he
    exact (flag_yes hp).ge.trans
      (single_le_sum (f := fun j => flag (P j a)) (fun _ _ => flag_nonneg _) hi)
  · rw [flag_no he]
    exact sum_nonneg fun _ _ => flag_nonneg _

theorem pr_exists {P : I → A → Prop} {r : ℝ} (h : ∀ i, pr (P i) ≤ r) :
    pr (fun a => ∃ i, P i a) ≤ Fintype.card I * r := by
  simpa using (pr_union univ P).trans (sum_le_sum (fun i _ => h i))

theorem avg_prod_pi [DecidableEq I] (f : I → A → ℝ) :
    avg (fun x : I → A => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum f]

theorem pr_all [DecidableEq I] (P : I → A → Prop) :
    pr (fun x : I → A => ∀ i, P i (x i)) = ∏ i, pr (P i) := by
  unfold pr
  rw [← avg_prod_pi (fun i a => flag (P i a))]
  apply avg_congr
  intro x
  simp [flag,prod_boole]

theorem pr_miss [Nonempty A] (P : A → Prop) (n : ℕ) :
    pr (fun x : Fin n → A => ∀ i, ¬P (x i)) = (1-pr P)^n := by
  simpa only [prod_const,card_univ,Fintype.card_fin,pr_not] using
    pr_all (I := Fin n) (fun _ a => ¬P a)

theorem miss_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    (1-p)^n * (n*p) ≤ 1 := by
  have h := one_add_mul_le_pow (show -2 ≤ p by linarith) n
  calc
    _ ≤ (1-p)^n * (1+p)^n := mul_le_mul_of_nonneg_left (by linarith)
      (pow_nonneg (by linarith) n)
    _ = ((1-p)*(1+p))^n := (mul_pow _ _ n).symm
    _ ≤ 1^n := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
      (by nlinarith [sq_nonneg p]) _
    _ = 1 := one_pow n

theorem miss_bound [Nonempty A] (P : A → Prop) {n : ℕ} {r : ℝ}
    (hr : 0 < r) (hn : r ≤ n * pr P) :
    pr (fun x : Fin n → A => ∀ i, ¬P (x i)) ≤ 1/r := by
  rw [pr_miss,le_div_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left hn (pow_nonneg (sub_nonneg.mpr (pr_le P)) n)).trans
    (miss_le (pr_nonneg P) (pr_le P) n)

end BatchMI.Finite

