import WorkPick

/-! Progress from a set of votes is measured by a harmonic sum over
the elements of a fresh circuit still outside the collected set. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)

theorem harmonic_mono : Monotone harmonicSum := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem harmonic_nonneg (n : ℕ) : 0 ≤ harmonicSum n := sum_nonneg fun _ _ => by positivity

theorem harmonic_bound (q : ℕ) : harmonicSum (2^q) ≤ (q:ℝ)+1 := by
  induction q with
  | zero => simp [harmonicSum]
  | succ q ih =>
    let n := 2^q
    have hn : 0 < (n:ℝ) := by unfold n; positivity
    have hh : harmonicSum (n+n) ≤ harmonicSum n + 1 := by
      unfold harmonicSum
      rw [sum_range_add]
      apply add_le_add_right
      calc
        _ ≤ ∑ _i ∈ range n, 1/(n:ℝ) := sum_le_sum (fun i _ =>
          one_div_le_one_div_of_le hn (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]))
        _ = 1 := by simp [hn.ne']
    rw [pow_succ,mul_two,Nat.cast_succ]
    exact hh.trans (by unfold n; linarith)

theorem harmonic_diff (n k : ℕ) :
    (k:ℝ)/(↑(n+k : ℕ) : ℝ) ≤ harmonicSum (n+k) - harmonicSum n := by
  unfold harmonicSum
  rw [sum_range_add,add_sub_cancel_left]
  calc
    _ = ∑ _i ∈ range k, 1/(↑(n+k : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum (fun i hi => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show n+i+1 ≤ n+k by have := mem_range.mp hi; omega))

variable {α A : Type*} [Fintype A] [Nonempty A]

def Thin (f : A → Finset α) := ∀ a, (f a).card ≤ 1

def mass (f : A → Finset α) (T : Finset α) := pr (fun a => Hits (f a) T)

variable [DecidableEq α] {f : A → Finset α} {X T : Finset α}

omit [Nonempty A] in
theorem Thin.mass_sum (h : Thin f) (T : Finset α) :
    mass f T = ∑ x ∈ T, pr (fun a => x ∈ f a) := by
  have he : mass f T = avg (fun a => ((f a ∩ T).card : ℝ)) := by
    apply avg_congr
    intro a
    have hl : (f a ∩ T).card ≤ 1 := (card_le_card inter_subset_left).trans (h a)
    by_cases ht : Hits (f a) T
    · rw [flag_yes ht]
      have := card_pos.mpr (show (f a ∩ T).Nonempty from
        by obtain ⟨x,hx,hy⟩ := ht; exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
      rw [show (f a ∩ T).card = 1 by omega,Nat.cast_one]
    · rw [flag_no ht]
      have hn : ¬(f a ∩ T).Nonempty := fun ⟨x,hx⟩ => ht ⟨x,mem_inter.mp hx⟩
      simp [not_nonempty_iff_eq_empty.mp hn]
  rw [he,avg_length T _ (fun _ => inter_subset_right)]
  exact sum_congr rfl fun _ hx => pr_congr fun _ => by simp [hx]

omit [DecidableEq α] [Nonempty A] in
theorem mass_mono (f : A → Finset α) : Monotone (mass f) :=
  fun _ _ h => pr_mono fun _ ⟨x,hx,ht⟩ => ⟨x,hx,h ht⟩

variable [Fintype α]

theorem pick_mass (X T : Finset α) :
    mass (fun π => pick π X) T = ((X ∩ T).card:ℝ)/X.card := by
  have he : mass (fun π => pick π X) T = mass (fun π => pick π X) (X ∩ T) := by
    apply pr_congr
    exact fun π => ⟨fun ⟨x,hx,ht⟩ => ⟨x,hx,mem_inter.mpr ⟨pick_sub _ _ hx,ht⟩⟩,
      fun ⟨x,hx,ht⟩ => ⟨x,hx,(mem_inter.mp ht).2⟩⟩
  have h : Thin (fun π => pick π X) := fun _ => pick_small _ _
  rw [he,h.mass_sum,sum_congr rfl (fun x hx => chance_pick (mem_inter.mp hx).1)]
  simp [div_eq_mul_inv]

abbrev Ballot (A α : Type*) := A × Equiv.Perm α

def vote (Z : A → Finset α) (G : Finset α) (a : Ballot A α) :=
  pick a.2 (Z a.1 \ G)

def energy (Z : A → Finset α) (G : Finset α) :=
  avg fun a => harmonicSum (Z a \ G).card

omit [Fintype A] [Nonempty A] in
theorem vote_sub (Z : A → Finset α) (G : Finset α) (a : Ballot A α) :
    vote Z G a ⊆ Z a.1 :=
  (pick_sub _ _).trans sdiff_subset

omit [Fintype A] [Nonempty A] in
theorem vote_thin (Z : A → Finset α) (G : Finset α) : Thin (vote Z G) :=
  fun _ => pick_small _ _

omit [Nonempty A] in
theorem vote_total (Z : A → Finset α) (G : Finset α) :
    mass (vote Z G) univ = pr (fun a => ¬Z a ⊆ G) := by
  rw [mass,pr_prod]
  apply avg_congr
  intro a
  have hh (π : Equiv.Perm α) : Hits (vote Z G (a,π)) univ ↔ ¬Z a ⊆ G := by
    rw [← sdiff_nonempty,← pick_nonempty π]
    simp only [Hits,vote,mem_univ,and_true,Finset.Nonempty]
  simp only [pr,hh,avg_const]

omit [Fintype α] [Nonempty A] in
theorem energy_nonneg (Z : A → Finset α) (G : Finset α) : 0 ≤ energy Z G :=
  avg_nonneg fun _ => harmonic_nonneg _

theorem energy_le (Z : A → Finset α) (G : Finset α) {q : ℕ} (h : Fintype.card α < 2^q) :
    energy Z G ≤ (q:ℝ)+1 :=
  avg_le fun _ => (harmonic_mono ((card_le_univ _).trans h.le)).trans (harmonic_bound q)

omit [Nonempty A] in
theorem energy_drop (Z : A → Finset α) {G Y T : Finset α} (hg : G ⊆ Y) (ht : T ⊆ Y) :
    mass (vote Z G) T ≤ energy Z G - energy Z Y := by
  rw [mass,pr_prod,energy,energy,← avg_sub]
  apply avg_mono
  intro a
  let W := Z a \ G
  change mass (fun π => pick π W) T ≤ harmonicSum W.card - _
  rw [pick_mass]
  have hsub : Z a \ Y ⊆ W \ (W ∩ T) := by
    intro x hx
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,fun h => hout (hg h)⟩,
      fun h => hout (ht (mem_inter.mp h).2)⟩
  have hh := harmonic_diff (W \ (W ∩ T)).card (W ∩ T).card
  rw [card_sdiff_add_card_eq_card inter_subset_left] at hh
  exact hh.trans (sub_le_sub_left (harmonic_mono (card_le_card hsub)) _)

end BatchMI.Efficient
