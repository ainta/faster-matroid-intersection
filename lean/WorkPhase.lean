import WorkPlan

/-! Complete the plan in a single parallel layer of deletion routines.
The layer is charged the maximum depth and the sum of the work bounds. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V : Finset α} {q m k u : ℕ} [NeZero q] [NeZero m]

theorem complete_plan (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (z : Plan α k) (hz : ∀ M, K M → Planned q m u C k V M z) :
    Trial K (fun M => Phase q u M C V) (deleteDepth q*m) (k*(deleteWork q*m^2))
      (k*gap q) := by
  induction k generalizing V with
  | zero =>
    apply Trial.pure (.inr ∅)
    · intro M hx
      have hs : 2*V.card ≤ u := hz M hx
      exact ⟨safe_empty _ _ _,by simp [hs]⟩
    · simp
  | succ k ih =>
    have he := mul_nonneg (Nat.cast_nonneg (k+1)) (gap_pos q).le
    cases h : z 0 with
    | none =>
      apply Trial.pure (.inr ∅) _ he
      intro M hx
      have hs := hz M hx
      rw [Planned,h] at hs
      exact ⟨safe_empty _ _ _,by simpa using hs⟩
    | some a =>
      rcases a with I|y
      · exact .pure (.inl I) (fun M hx => by simpa only [Planned,h] using hz M hx) he
      · have hs (M) (hx : K M) : PieceOK q m M C V y ∧
            Planned q m u C k (V \ y.2) M (fun i => z i.succ) := by
          simpa only [Planned,h] using hz M hx
        have one := delete_piece room hc hd y (fun M hx => (hs M hx).1)
        have tail := ih (hd.mono_right sdiff_subset) (fun i => z i.succ) (fun M hx => (hs M hx).2)
        have both := one.zip (U := fun M => Phase q u M C V) tail carry (by
          intro M hx D a hh ha
          exact carry_phase (hs M hx).1.1 hh.1 hh.2.1 hh.2.2 a ha)
        rw [max_self] at both
        rw [Nat.succ_mul k,Nat.add_comm (k*(deleteWork q*m^2)),Nat.cast_succ,
          add_mul,one_mul,add_comm (_ * gap _)]
        exact both

def phaseDepth (q : ℕ) := 194*extractDepth q + deleteDepth q
def phaseWork (q : ℕ) := 194*(extractWork q + deleteWork q)
def phaseError (n q m : ℕ) := (planLimit m:ℝ) * (extractError n q + gap q)

theorem phaseError_nonneg (n q m : ℕ) : 0 ≤ phaseError n q m :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (extractError_nonneg n q) (gap_pos q).le)

theorem do_phase (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) :
    Trial K (fun M => Phase q V.card M C V) (phaseDepth q*m) (phaseWork q*m^3)
      (phaseError (Fintype.card α) q m) := by
  have start := prepare room hc hd V.card (planLimit m) (fun _ _ => credit_lt hv)
  have done (z : Plan α (planLimit m)) :=
    complete_plan (K := fun M => K M ∧ Planned q m V.card C (planLimit m) V M z)
      room (fun M hx => hc M hx.1) hd z (fun _ hx => hx.2)
  have both := start.bind done (mul_nonneg (Nat.cast_nonneg _) (gap_pos q).le)
  refine both.bound ?_ ?_ ?_
  · exact le_of_eq (by unfold phaseDepth planLimit; ring)
  · exact le_of_eq (by unfold phaseWork planLimit; ring)
  · exact le_of_eq (by unfold phaseError; ring)

omit [Fintype α] [NeZero m] [NeZero q] in
theorem next_sep (hd : Disjoint C V) (y : Action α) :
    Disjoint (Finite.next C V y).1 (Finite.next C V y).2 := by
  rcases y with I|D
  · exact disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset,disjoint_sdiff⟩
  · exact hd.mono_right sdiff_subset

end BatchMI.Efficient
#print axioms BatchMI.Efficient.do_phase
