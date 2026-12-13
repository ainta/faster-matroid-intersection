import WorkTrial

/-!
# Geometric batches of monotone lists

Fresh samples in a batch see the same active set. All reported elements
retire before the next batch. Membership in a list can only disappear as
the active set shrinks. This bounds the next batch's expected total length.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
universe u
variable {α A I : Type*} [Fintype A] [Nonempty A]

theorem avg_coordinate [Fintype I] [DecidableEq I] (i : I) (f : A → ℝ) :
    avg (fun r : I → A => f (r i)) = avg f := by
  let e := Equiv.piSplitAt i (fun _ => A)
  exact (avg_equiv e (fun z => f z.1)).trans (by rw [avg_prod]; simp)

omit [Nonempty A] in
theorem avg_length (D : Finset α) (f : A → Finset α) (h : ∀ a, f a ⊆ D) :
    avg (fun a => ((f a).card : ℝ)) = ∑ x ∈ D, pr (fun a => x ∈ f a) := by
  refine Eq.trans ?_ (avg_card D (fun x a => x ∈ f a))
  apply avg_congr
  intro a
  congr 2
  ext x
  rw [@mem_filter α _ (fun _ => Classical.propDecidable _)]
  exact ⟨fun hx => ⟨h a hx,hx⟩,fun hx => hx.2⟩

variable [DecidableEq α] {D X : Finset α} {F : A → Finset α → Finset α} {x : α} {n : ℕ}

structure Shrinking (D : Finset α) (F : A → Finset α → Finset α) : Prop where
  sub : ∀ a X, X ⊆ D → F a X ⊆ X
  mono : ∀ a X Y, X ⊆ Y → Y ⊆ D → F a X ⊆ F a Y

def retire (F : A → Finset α → Finset α) (X : Finset α) (r : Fin n → A) : Finset α :=
  X \ univ.biUnion fun i => F (r i) X

omit [Fintype A] [Nonempty A] in
@[simp] theorem mem_retire {r : Fin n → A} :
    x ∈ retire F X r ↔ x ∈ X ∧ ∀ i, x ∉ F (r i) X := by simp [retire]

def load (F : A → Finset α → Finset α) (X : Finset α) :=
  avg fun a => ((F a X).card : ℝ)

def cost (F : A → Finset α → Finset α) (X : Finset α) (r : Fin n → A) :=
  ∑ i, ((F (r i) X).card + 1)

omit [Nonempty A] [DecidableEq α] in
theorem load_eq (h : Shrinking D F) (hx : X ⊆ D) :
    load F X = ∑ x ∈ D, pr (fun a => x ∈ F a X) :=
  avg_length D _ fun a => (h.sub a X hx).trans hx

omit [DecidableEq α] in
theorem expected_cost (F : A → Finset α → Finset α) (X : Finset α) (n : ℕ) :
    avg (fun r : Fin n → A => (cost F X r : ℝ)) = n * (load F X + 1) := by
  simp only [cost,Nat.cast_sum,Nat.cast_add,Nat.cast_one]
  rw [avg_sum univ (fun (r : Fin n → A) i => (↑(F (r i) X).card : ℝ)+1)]
  have he (i : Fin n) := avg_coordinate i (fun a => (↑(F a X).card : ℝ)+1)
  rw [sum_congr rfl (fun i _ => he i)]
  simp [avg_add,load,mul_add]

theorem one_survivor (h : Shrinking D F) (hx : X ⊆ D) (x : α) (n : ℕ) :
    n * avg (fun r : Fin n → A => pr (fun a => x ∈ F a (retire F X r))) ≤ (1:ℝ) := by
  let E (a : A) := x ∈ F a X
  let miss (r : Fin n → A) := ∀ i, ¬E (r i)
  have bound (r : Fin n → A) :
      pr (fun a => x ∈ F a (retire F X r)) ≤ flag (miss r) * pr E := by
    have hs : retire F X r ⊆ X := sdiff_subset
    by_cases hr : miss r
    · rw [flag_yes hr,one_mul]
      exact pr_mono fun a hm => h.mono a _ _ hs hx hm
    · rw [flag_no hr,zero_mul]
      have he (a : A) : x ∉ F a (retire F X r) :=
        fun hm => hr (mem_retire.mp (h.sub a _ (hs.trans hx) hm)).2
      simp only [pr, flag_no (he _),avg_const,le_refl]
  apply (mul_le_mul_of_nonneg_left (avg_mono bound) (Nat.cast_nonneg n)).trans
  rw [avg_mul']
  change (n:ℝ)*(pr (fun r : Fin n → A => ∀ i, ¬E (r i))*pr E) ≤ _
  rw [pr_miss,mul_left_comm]
  exact miss_le (pr_nonneg E) (pr_le E) _

theorem next_load (h : Shrinking D F) (hx : X ⊆ D) (n : ℕ) :
    n * avg (fun r : Fin n → A => load F (retire F X r)) ≤ (D.card : ℝ) := by
  have hh (r : Fin n → A) : retire F X r ⊆ D := sdiff_subset.trans hx
  simp only [load_eq h (hh _)]
  rw [avg_sum D (fun r x => pr fun a => x ∈ F a (retire F X r)),mul_sum]
  simpa using sum_le_sum (s := D) (fun x _ => one_survivor h hx x n)

end BatchMI.Efficient
