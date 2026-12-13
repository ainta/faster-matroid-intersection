import WorkEnergy

/-!
# How much a batch of frequent votes discovers

For an element of vote probability p, the chance of discovery in b draws
times (1 + b p) is at least b p. Thus a batch with many frequent votes
either finds many distinct elements or covers substantial vote probability.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {A α : Type*} {b : ℕ}

theorem discover [Fintype A] [Nonempty A] (P : A → Prop) (b : ℕ) :
    b * pr P ≤ (1 + b * pr P) * pr (fun z : Fin b → A => ∃ i, P (z i)) := by
  have he : pr (fun z : Fin b → A => ∃ i, P (z i)) = 1-(1-pr P)^b :=
    (pr_complement (Q := fun z => ∀ i, ¬P (z i)) (fun z => by simp)).trans
      (by rw [pr_miss])
  have h0 := pr_nonneg P
  have h1 := pr_le P
  have hm : (1+b*pr P)*(1-pr P)^b ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (one_add_mul_le_pow
      (show -2 ≤ pr P by linarith) b) (pow_nonneg (sub_nonneg.mpr h1) _)).trans
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by nlinarith) (show (1+pr P)*(1-pr P) ≤ 1 by
      nlinarith [sq_nonneg (pr P)]) b).trans_eq (one_pow b)
  rw [he]
  linarith

variable [DecidableEq α] {f : A → Finset α} {T : Finset α}

def observed (f : A → Finset α) (z : Fin b → A) := univ.biUnion (fun i => f (z i))

@[simp] theorem mem_observed {x : α} {z : Fin b → A} :
    x ∈ observed f z ↔ ∃ i, x ∈ f (z i) := by simp [observed]

theorem observed_small (h : Thin f) (z : Fin b → A) : (observed f z).card ≤ b := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s := univ) fun i _ => h (z i))

variable [Fintype A] [Nonempty A]

def gain (f : A → Finset α) (T : Finset α) (z : Fin b → A) :=
  ((T ∩ observed f z).card:ℝ) + b * mass f (T ∩ observed f z)

omit [Nonempty A] in
theorem gain_sum (h : Thin f) (T : Finset α) (z : Fin b → A) :
    gain f T z =
    ∑ x ∈ T, (1+b*pr (fun a => x ∈ f a))*flag (∃ i, x ∈ f (z i)) := by
  have he : T ∩ observed f z = T.filter fun x => x ∈ observed f z := by ext; simp
  rw [gain,h.mass_sum,he,mul_sum,← sum_boole (R := ℝ),sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hh : ∃ i, x ∈ f (z i) <;> simp [hh]

theorem avg_gain (h : Thin f) (T : Finset α) (b : ℕ) :
    b * mass f T ≤ avg (fun z : Fin b → A => gain f T z) := by
  simp only [gain_sum h]
  rw [avg_sum T (fun (z : Fin b → A) x => (1+b*pr (fun a => x ∈ f a))*
    flag (∃ i : Fin b, x ∈ f (z i))),h.mass_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [avg_mul]
  exact discover (fun a => x ∈ f a) b

def Growth (f : A → Finset α) (T : Finset α) (z : Fin b → A) :=
  b ≤ 128*(T ∩ observed f z).card ∨ 1/128 ≤ mass f (T ∩ observed f z)

theorem growth_rate (h : Thin f) (hm : 1/32 ≤ mass f T) (hb : 0 < b) :
    1/256 ≤ pr (fun z : Fin b → A => Growth f T z) := by
  have hp : (0:ℝ) < b := by positivity
  have hu (z : Fin b → A) : gain f T z ≤ 2*b := by
    have hs : ((T ∩ observed f z).card:ℝ) ≤ b := by
      exact_mod_cast (card_le_card inter_subset_right).trans (observed_small h z)
    have hv : mass f (T ∩ observed f z) ≤ 1 := pr_le _
    unfold gain
    nlinarith
  have hl := (mul_le_mul_of_nonneg_left hm hp.le).trans (avg_gain h T b)
  have ht := avg_tail (fun z => gain f T z) (c := (b:ℝ)/64) (by positivity) hu
  have he : pr (fun z : Fin b → A => b/64 ≤ gain f T z) ≤
      pr (fun z : Fin b → A => Growth f T z) := by
    apply pr_mono
    intro z hz
    by_cases hs : b ≤ 128*(T ∩ observed f z).card
    · exact Or.inl hs
    · have hs' : (128:ℝ)*(T ∩ observed f z).card < b := by exact_mod_cast lt_of_not_ge hs
      refine Or.inr ?_
      unfold gain at hz
      apply le_of_mul_le_mul_left _ hp
      linarith
  apply le_trans _ he
  apply le_of_mul_le_mul_left _ hp
  linarith

end BatchMI.Efficient
#print axioms BatchMI.Efficient.growth_rate
