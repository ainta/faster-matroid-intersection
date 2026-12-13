import Mean

/-! Resampling identities for product spaces, proved by bijections. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem pr_complement [Nonempty A] {P Q : A → Prop} (h : ∀ a, P a ↔ ¬Q a) :
    pr P = 1 - pr Q := (pr_congr h).trans (pr_not Q)

theorem pr_split {P Q E : A → Prop} (h : ∀ a, E a → P a ∨ Q a) :
    pr E ≤ pr P + pr Q := (pr_mono h).trans (pr_or P Q)

theorem pr_single (x : A) : pr (fun a => a = x) = 1 / (Fintype.card A : ℝ) := by
  have he : univ.filter (fun a : A => a = x) = {x} := by ext; simp
  rw [pr_def,he]
  simp

theorem pr_and_same [Nonempty B] (E : A → Prop) (F : A × B → Prop) :
    pr (fun z : A × B => E z.1 ∧ F z) = avg (fun a => flag (E a) * pr (fun b => F (a,b))) := by
  rw [pr_prod]
  simp only [pr,flag_and,avg_mul]

theorem pr_bad_joint [Nonempty A] [Nonempty B] (E : A → Prop) (F : A × B → Prop)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, E a → pr (fun b => F (a,b)) ≤ c) :
    pr (fun z : A × B => E z.1 ∧ F z) ≤ c := by
  rw [pr_and_same]
  apply avg_le
  intro a
  by_cases e : E a
  · simpa [e] using h a e
  · simpa [e] using hc

theorem avg_card {ι : Type*} (s : Finset ι) (P : ι → A → Prop) :
    avg (fun a => ((s.filter (fun i => P i a)).card : ℝ)) =
       ∑ i ∈ s, pr (P i) := by
  unfold pr
  rw [← avg_sum s (fun a i => flag (P i a))]
  simp only [flag,sum_boole]

theorem avg_tail [Nonempty A] (X : A → ℝ) {c T : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, X a ≤ T) :
    avg X ≤ c + T * pr (fun a => c ≤ X a) := by
  unfold pr
  rw [← avg_mul]
  have hh : avg X ≤ avg (fun a => c + T * flag (c ≤ X a)) := by
    apply avg_mono
    intro a
    by_cases hx : c ≤ X a
    · rw [flag_yes hx,mul_one]
      linarith [h a]
    · rw [flag_no hx,mul_zero,add_zero]
      exact (lt_of_not_ge hx).le
  rwa [avg_add,avg_const] at hh

theorem avg_markov {X : A → ℝ} (h : ∀ a, 0 ≤ X a) {c : ℝ} :
    c * pr (fun a => c ≤ X a) ≤ avg X := by
  unfold pr
  rw [← avg_mul]
  apply avg_mono
  intro a
  by_cases hc : c ≤ X a
  · simp [hc]
  · simpa [hc] using h a

variable [DecidableEq I]

def switchAt (i : I) : A × (I → A) → A × (I → A) :=
  fun x => (x.2 i, Function.update x.2 i x.1)

omit [Fintype A] [Fintype I] in
theorem switchAt_inv (i : I) : Function.Involutive (switchAt (A := A) i) := by
  rintro ⟨u,f⟩
  simp [switchAt, Function.update_idem]

theorem pr_replace [Nonempty A] (i : I) (E : A → Prop) (F : (I → A) → Prop) :
    pr (fun r => E (r i) ∧ F r) =
      pr (fun z : A × (I → A) => E z.1 ∧ F (Function.update z.2 i z.1)) := by
  let e := Function.Involutive.toPerm _ (switchAt_inv (A := A) i)
  let P : A × (I → A) → Prop := fun z => E (z.2 i) ∧ F z.2
  rw [← pr_snd (A := A) (fun r => E (r i) ∧ F r),← pr_equiv e P]
  simp [e,P,switchAt,Function.Involutive.toPerm]

theorem pr_eval [Nonempty A] (i : I) (E : A → Prop) :
    pr (fun r : I → A => E (r i)) = pr E := by
  simpa only [and_true,pr_fst] using pr_replace i E (fun _ => True)

theorem pr_unseen [Nonempty A] (i : I) (E : A → Prop) (F : (I → A) → Prop)
    (h : ∀ u r, F (Function.update r i u) ↔ F r) :
    pr (fun r => E (r i) ∧ F r) = pr E * pr F := by
  rw [pr_replace,← pr_both]
  exact pr_congr (fun z => and_congr_right' (h z.1 z.2))

def swapBlock (S : Finset I) : ((I → A) × (I → A)) → ((I → A) × (I → A)) :=
  fun z => (fun i => if i ∈ S then z.1 i else z.2 i,fun i => if i ∈ S then z.2 i else z.1 i)

theorem pr_separated [Nonempty A] (S : Finset I) (P Q : (I → A) → Prop)
    (hp : ∀ f g, (∀ i ∈ S, f i = g i) → (P f ↔ P g))
    (hq : ∀ f g, (∀ i, i ∉ S → f i = g i) → (Q f ↔ Q g)) :
    pr (fun r => P r ∧ Q r) = pr P * pr Q := by
  have inv : Function.Involutive (swapBlock (A := A) S) := by
    intro z
    ext i <;> by_cases h : i ∈ S <;> simp [swapBlock,h]
  let e := Function.Involutive.toPerm _ inv
  let E : (I → A) × (I → A) → Prop := fun z => P z.1 ∧ Q z.1
  have hf : pr E = pr (fun r => P r ∧ Q r) := pr_fst (B := I → A) (fun r => P r ∧ Q r)
  rw [← hf,← pr_equiv e E,← pr_both]
  apply pr_congr
  intro z
  exact and_congr (hp _ _ (fun i h => by simp [e,Function.Involutive.toPerm,swapBlock,h]))
    (hq _ _ (fun i h => by simp [e,Function.Involutive.toPerm,swapBlock,h]))

theorem pr_pi_outcome {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : I → A → Y) (P : (I → Y) → Prop) :
    pr (fun r : I → A => P (fun i => f i (r i))) =
      ∑ y : I → Y, flag (P y) * ∏ i, pr (fun a => f i a = y i) := by
  have hy (y : I → Y) :
      (∏ i, pr (fun a => f i a = y i)) =
      pr (fun r : I → A => (fun i => f i (r i)) = y) := by
    rw [← pr_all (fun i a => f i a = y i)]
    exact pr_congr fun r => ⟨fun h => funext h,fun h i => congrFun h i⟩
  simp only [hy]
  simp only [pr,← avg_mul]
  rw [← avg_sum univ (fun (r : I → A) (y : I → Y) =>
    flag (P y) * flag ((fun i => f i (r i)) = y))]
  apply avg_congr
  intro r
  simp [flag]

end BatchMI.Finite

