import WorkWave

/-! Extract a direct deletion or a group for the later deletion stage.
If a large independent sample is found instead, contract it immediately. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V G : Finset α} {q m : ℕ} [NeZero q]

/-- A true tag records a direct deletion. -/
abbrev Piece (α : Type*) := Bool × Finset α
abbrev Extract (α : Type*) := Finset α ⊕ Piece α

def PieceOK (q m : ℕ) [NeZero q] (M : Rank α) (C V : Finset α) (y : Piece α) :=
  y.2 ⊆ V ∧
  (big m y.2 ∨ Captured q m (bad M C) V y.2) ∧
  (if y.1 then Safe M C V y.2 else y.2.card ≤ m^2 ∧ Cluster q m M C V y.2)

def Harvested (q m : ℕ) [NeZero q] (C V : Finset α) (M : Rank α) : Extract α → Prop
  | .inl I => I ⊆ V ∧ M.Indep (C ∪ I) ∧ V.card ≤ 2*I.card
  | .inr y => PieceOK q m M C V y

def roundCount (q : ℕ) := 128*(q+2)

def trim (m : ℕ) : Action α → Piece α
  | .inl D => (true,D)
  | .inr G => (false,take 0 G (m^2))

theorem trim_ok [NeZero m] (hc : M.Indep C) (hd : Disjoint C V)
    (ho : 1/2 ≤ chance q m (bad M C) V (64*m)) (hn : Fintype.card α < 2^q)
    {y : Action α} (h : Wave q m (roundCount q) C V ∅ M y) :
    PieceOK q m M C V (trim m y) := by
  rcases y with D|G
  · exact ⟨h.1.1,Or.inl h.2,h.1⟩
  · have hs := (take_sub (0 : α → ℤ) G (m^2)).trans h.2.1.1
    refine ⟨hs,?_,⟨by simp [trim],hs,fun x hx => h.2.1.2 x (take_sub _ _ _ hx)⟩⟩
    by_cases hg : m^2 ≤ G.card
    · left
      simp only [big,trim,card_take,min_eq_left hg]
      omega
    have he : take 0 G (m^2) = G := eq_of_subset_of_card_le (take_sub _ _ _)
      (by rw [card_take]; omega)
    simp only [trim,he]
    rcases h.2.2 with hu|hb|hl
    · exact Or.inr (captures hc hd h.2.1.1 ho hu)
    · exact Or.inl hb
    · have hi := energy_le (circuit (q := q) (m := m) M C V) ∅ hn
      have hp := energy_nonneg (circuit (q := q) (m := m) M C V) G
      unfold roundCount at hl
      push_cast at hl
      linarith

def First (q m : ℕ) [NeZero q] (C V : Finset α) (M : Rank α) : Option (Finset α) → Prop
  | some I => I ⊆ V ∧ M.Indep (C ∪ I) ∧ V.card ≤ 2*I.card
  | none => 1/2 ≤ chance q m (bad M C) V (64*m)

def chooseLarge (V : Finset α) (z : Fin (4*q) → Toss α q m) (y : Fin (4*q) → Prop) :=
  if h : ∃ i, V.card ≤ 2*(pool V (z i)).card ∧ y i then some (pool V (z h.choose)) else none

variable [NeZero m]

theorem opportunity (hl : chance q m (bad M C) V (64*m) < 1/2) :
    1/4 ≤ pr (large (q := q) (m := m) M C V) := by
  have extra : pr (fun r : Toss α q m => ¬bad M C (arrives (64*m) V r)) ≤
      pr (large (q := q) (m := m) M C V) +
      pr (fun r : Toss α q m => ¬V.card ≤ 2*(arrives (64*m) V r).card) := by
    apply pr_split
    intro r hi
    by_cases h : V.card ≤ 2*(arrives (64*m) V r).card
    · exact .inl ⟨h,not_not.mp hi⟩
    · exact .inr h
  rw [pr_not] at extra
  unfold chance at hl
  linarith [sparse_arrivals (q := q) (m := m) V]

theorem first_trial (K : Rank α → Prop) (C V : Finset α) :
    Trial K (First q m C V) 1 (4*q) (gap q) := by
  let Good (z : Fin (4*q) → Toss α q m) (M : Rank α) :=
    (∃ i, large M C V (z i)) ∨ 1/2 ≤ chance q m (bad M C) V (64*m)
  apply Trial.ofSeeds Good
  · intro M _
    by_cases h : 1/2 ≤ chance q m (bad M C) V (64*m)
    · have hg (z) : Good z M := Or.inr h
      rw [pr,avg_congr (fun z => flag_no (not_not.mpr (hg z))),avg_const]
      exact (gap_pos q).le
    · apply le_trans _ (miss_many (large (q := q) (m := m) M C V) (c := 4) (by decide)
        (by simpa using opportunity (lt_of_not_ge h)) q)
      exact pr_mono fun _ hn i hi => hn (Or.inl ⟨i,hi⟩)
  · intro z
    have h := learns_all (P := fun _ _ => 1) (f := fun i M => M.Indep (C ∪ pool V (z i)))
      (fun i => learns_indep K _)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    apply h.change (chooseLarge V z) (fun _ hx => hx.1)
    · rintro M hx _ rfl
      unfold chooseLarge
      split
      · rename_i he
        exact ⟨pool_sub V _,he.choose_spec.2,he.choose_spec.1⟩
      · rename_i hn
        exact hx.2.resolve_left hn
    all_goals intros; exact le_rfl

def extractDepth (q : ℕ) := max 1 (roundCount q*panelDepth q)
def extractWork (q : ℕ) := 4*q + roundCount q*waveWork q
def extractError (n q : ℕ) := gap q + roundCount q*waveError n q

theorem extract (room : Room α q m) (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V) :
    Trial K (Harvested q m C V) (extractDepth q) (extractWork q*m^2)
      (extractError (Fintype.card α) q) := by
  have h := waves (G := ∅) room hc hd (by simp [Cluster]) (roundCount q)
  have both := (first_trial (q := q) (m := m) K C V).zip (U := Harvested q m C V) h
    (fun z y => match z with
      | some I => .inl I
      | none => .inr (trim m y)) (by
        intro M hM z y hz hy
        cases z with
        | some I => exact hz
        | none => exact trim_ok (hc M hM) hd hz room.size hy)
  refine both.bound le_rfl ?_ le_rfl
  have hp : 1 ≤ m^2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _
  unfold extractWork
  nlinarith [Nat.mul_le_mul_left (4*q) hp]

end BatchMI.Efficient
#print axioms BatchMI.Efficient.extract
