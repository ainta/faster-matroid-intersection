import Rule

/-! # Sizes and prediction errors for disjoint pair rules -/

noncomputable section
namespace BatchMI.Smooth.Rule
open Finset BatchMI.Finite Scores Bits
open scoped Classical
variable {α S : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]
variable (R : Rule α)

def respects (T : Finset α) :=
  (∀ i, R.pair.mate i = i → (i ∈ T ↔ R.fixed i)) ∧
    (∀ i, R.pair.mate i ≠ i → (i ∈ T ↔ R.pair.mate i ∉ T))

def pred (z : α → S → ℝ) (o : α → S) := univ.filter (fun i => R.decision z i o)
def others (T : Finset α) := univ.filter (fun i => R.pair.mate i ≠ i ∧ i ∉ T)

variable {R} {T U : Finset α} {i : α}

omit [Fintype S] [Nonempty S] in
@[simp] theorem mem_pred {z : α → S → ℝ} {o : α → S} :
    i ∈ R.pred z o ↔ R.decision z i o := by simp [pred]

@[simp] theorem mem_others : i ∈ R.others T ↔ R.pair.mate i ≠ i ∧ i ∉ T := by
  simp [others]

omit [Fintype α] [LinearOrder α] in
theorem different (h : R.pair.mate i ≠ i) :
    R.pair.mate (R.pair.mate i) ≠ R.pair.mate i := by
  rw [R.pair.inv]
  exact Ne.symm h

omit [Fintype S] [Nonempty S] in
theorem complementary (z : α → S → ℝ) (h : R.pair.mate i ≠ i) :
    R.decision z (R.pair.mate i) = fun o => ¬R.decision z i o := by
  unfold decision
  rw [if_neg h,if_neg (different h),R.pair.inv,beats_rev z (Ne.symm h)]

omit [Fintype S] [Nonempty S] in
theorem consistent (R : Rule α) (z : α → S → ℝ) (o : α → S) :
    R.respects (R.pred z o) := by
  constructor
  · intro i hi
    simp [decision,hi,point]
  intro i hi
  simp [complementary z hi]

theorem same_size (h : R.respects T) (g : R.respects U) :
    T.card = U.card := by
  suffices (T.card:ℝ) = U.card by exact_mod_cast this
  rw [← sum_flag,← sum_flag]
  have hh (i : α) :
      flag (i ∈ T) + flag (R.pair.mate i ∈ T) =
      flag (i ∈ U) + flag (R.pair.mate i ∈ U) := by
    by_cases hi : R.pair.mate i = i
    · simp [hi,h.1 i hi,g.1 i hi]
    rw [h.2 i hi,g.2 i hi,flag_not,flag_not]
    ring
  exact le_antisymm (R.pair.add_partner _ _ (fun i => (hh i).le))
    (R.pair.add_partner _ _ (fun i => (hh i).ge))

theorem covers (h : R.respects T) (g : R.respects U) :
    U ⊆ T ∪ R.others T := by
  intro i hi
  by_cases ht : i ∈ T
  · exact mem_union_left _ ht
  exact mem_union_right _ (mem_others.mpr ⟨fun he =>
    ht ((h.1 i he).mpr ((g.1 i he).mp hi)),ht⟩)

theorem mate_in (h : R.respects T) (hi : i ∈ R.others T) : R.pair.mate i ∈ T := by
  obtain ⟨h₁,h₂⟩ := mem_others.mp hi
  exact by_contra fun hg => h₂ ((h.2 i h₁).mpr hg)

variable (R) (M : Rank α) (z : α → S → ℝ)

theorem error_count :
    R.error M z =
      avg (fun o => ((R.pred z o \ chosen M (independent_noise z o)).card:ℝ)) +
      avg (fun o => ((chosen M (independent_noise z o) \ R.pred z o).card:ℝ)) := by
  have hh (U V : (α → S) → Finset α) :
      avg (fun o => ((U o \ V o).card:ℝ)) =
        ∑ i, pr (fun o => i ∈ U o \ V o) := by
    simpa only [Law.count,Law.uniform_mean,Law.uniform_prob] using
      (Law.uniform _).count_all (fun o => U o \ V o)
  rw [hh,hh,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold error_at Bits.dist pr
  rw [← avg_add]
  apply avg_congr
  intro o
  by_cases hp : R.decision z i o <;> by_cases he : event M z i o <;>
    norm_num [mem_sdiff,mem_pred,show i ∈ chosen M (independent_noise z o) ↔ event M z i o
      from Iff.rfl,hp,he]

omit [Fintype S] [Nonempty S] in
theorem cardinal_bound (h : R.respects T) (o : α → S) :
    (T.card:ℝ) - M.r univ ≤
      ((R.pred z o \ chosen M (independent_noise z o)).card:ℝ) := by
  rw [same_size h (R.consistent z o)]
  have h₁ := card_sdiff_add_card_inter (R.pred z o) (chosen M (independent_noise z o))
  have h₂ := card_le_card (inter_subset_right (s₁:=R.pred z o)
    (s₂:=chosen M (independent_noise z o)))
  have h₃ : (chosen M (independent_noise z o)).card = M.r univ := greedy_size M _
  rw [sub_le_iff_le_add]
  exact_mod_cast (show (R.pred z o).card ≤
      (R.pred z o \ chosen M (independent_noise z o)).card + M.r univ by omega)

theorem size_cost (h : R.respects T) : (T.card:ℝ) - M.r univ ≤ R.error M z := by
  rw [error_count]
  have hh := avg_mono (fun o => R.cardinal_bound M z h o)
  rw [avg_const] at hh
  exact hh.trans (le_add_of_nonneg_right (avg_nonneg fun _ => Nat.cast_nonneg _))

end BatchMI.Smooth.Rule
#print axioms BatchMI.Smooth.Rule.same_size
#print axioms BatchMI.Smooth.Rule.error_count
#print axioms BatchMI.Smooth.Rule.size_cost
