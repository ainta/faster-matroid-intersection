import WorkCollect

/-! Expected work and discovery probabilities through all geometric batches. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
universe u

def Deck (A : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => Deck A k × (Fin (2^k) → A)

variable {α : Type*} {A : Type u}

instance deckFinite [Fintype A] (k : ℕ) : Fintype (Deck A k) := by
  induction k with
  | zero => rw [Deck]; infer_instance
  | succ k ih =>
    change Fintype (Deck A k × (Fin (2^k) → A))
    infer_instance

instance deckNonempty [Nonempty A] (k : ℕ) : Nonempty (Deck A k) := by
  induction k with
  | zero => rw [Deck]; infer_instance
  | succ k ih =>
    change Nonempty (Deck A k × (Fin (2^k) → A))
    infer_instance

variable [DecidableEq α] {D : Finset α} {F : A → Finset α → Finset α} {x : α} {j : ℕ}

def active (F : A → Finset α → Finset α) (D : Finset α) : ∀ k, Deck A k → Finset α
  | 0, _ => D
  | k+1, z => retire F (active F D k z.1) z.2

def spent (F : A → Finset α → Finset α) (D : Finset α) : ∀ k, Deck A k → ℕ
  | 0, _ => 0
  | k+1, z => spent F D k z.1 + cost F (active F D k z.1) z.2

theorem active_sub (z : Deck A j) : active F D j z ⊆ D := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact sdiff_subset.trans (ih z.1)

theorem active_induct (P : Finset α → Prop) (p : P D)
    (g : ∀ (X : Finset α), X ⊆ D → P X → ∀ n (r : Fin n → A), P (retire F X r))
    (z : Deck A j) : P (active F D j z) := by
  induction j with
  | zero => exact p
  | succ j ih => exact g _ (active_sub z.1) (ih z.1) _ z.2

variable [Fintype A] [Nonempty A]

theorem active_load (h : Shrinking D F) (j : ℕ) :
    (↑(2^j : ℕ) : ℝ) * avg (fun z : Deck A j => load F (active F D j z)) ≤ 2*D.card := by
  cases j with
  | zero =>
    have hl : load F D ≤ (D.card : ℝ) :=
      avg_le fun a => by exact_mod_cast card_le_card (h.sub a D subset_rfl)
    simp only [pow_zero,Nat.cast_one,one_mul,active,avg_const]
    linarith [Nat.cast_nonneg (α := ℝ) D.card]
  | succ j =>
    change (↑(2^(j+1) : ℕ) : ℝ) *
      avg (fun z : Deck A j × (Fin (2^j) → A) =>
        load F (retire F (active F D j z.1) z.2)) ≤ _
    rw [avg_prod,pow_succ',Nat.cast_mul,mul_assoc,Nat.cast_ofNat,← avg_mul]
    exact mul_le_mul_of_nonneg_left (avg_le fun z => next_load h (active_sub z) _) (by norm_num)

theorem spent_avg (h : Shrinking D F) (j : ℕ) :
    avg (fun z : Deck A j => (spent F D j z : ℝ)) ≤ j * (2*D.card + (↑(2^j : ℕ) : ℝ)) := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    change avg (fun z : Deck A j × (Fin (2^j) → A) =>
      (↑(spent F D j z.1 + cost F (active F D j z.1) z.2) : ℝ)) ≤ _
    rw [avg_prod]
    simp only [Nat.cast_add,avg_add,avg_const,expected_cost,avg_mul,Nat.cast_one]
    have hl := active_load h j
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) (2^j : ℕ)]

/-- The last batch alone suffices to catch an event whose occurrence forces
a report for x in every possible active set still containing x. -/
theorem stay_prob (x : α) (E : A → Prop)
    (h : ∀ X, X ⊆ D → x ∈ X → ∀ a, E a → x ∈ F a X) (j : ℕ) :
    pr (fun z : Deck A (j+1) => x ∈ active F D (j+1) z) ≤
      pr (fun r : Fin (2^j) → A => ∀ i, ¬E (r i)) := by
  change pr (fun z : Deck A j × (Fin (2^j) → A) =>
      x ∈ retire F (active F D j z.1) z.2) ≤ _
  rw [pr_prod]
  apply avg_le
  intro z
  apply pr_mono
  intro r hr i hi
  obtain ⟨hx,hn⟩ := mem_retire.mp hr
  exact hn i (h _ (active_sub z) hx _ hi)

theorem found_prob (h : Shrinking D F) (hx : x ∈ D) (j : ℕ) :
    pr (fun z : Deck A j => x ∉ active F D j z) ≤
      (↑(2^j : ℕ) : ℝ) * pr (fun a => x ∈ F a D) := by
  induction j with
  | zero => simpa [active,hx,pr,flag] using pr_nonneg (fun a => x ∈ F a D)
  | succ j ih =>
    change pr (fun z : Deck A j × (Fin (2^j) → A) =>
      x ∉ retire F (active F D j z.1) z.2) ≤ _
    let E (a : A) := x ∈ F a D
    let hit (r : Fin (2^j) → A) := ∃ i, E (r i)
    refine (pr_split (P := fun z : Deck A j × (Fin (2^j) → A) => x ∉ active F D j z.1)
      (Q := fun z => hit z.2) ?_).trans ?_
    · intro z hz
      by_cases hh : hit z.2
      · exact Or.inr hh
      · exact Or.inl fun hx' => hz (mem_retire.mpr ⟨hx',fun i hi =>
          hh ⟨i,h.mono _ _ _ (active_sub z.1) subset_rfl hi⟩⟩)
    rw [pr_fst (fun z => x ∉ active F D j z),pr_snd hit]
    have hh : pr hit ≤ (↑(2^j : ℕ) : ℝ) * pr E := by
      simpa only [Fintype.card_fin] using
        pr_exists (P := fun (i : Fin (2^j)) (r : Fin (2^j) → A) => E (r i))
          (fun i => (pr_eval i E).le)
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add ih hh).trans_eq (by unfold E; ring)

end BatchMI.Efficient
