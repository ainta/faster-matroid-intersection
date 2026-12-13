import WorkDelete

/-!
# Recording the disjoint groups of a phase

The plan records the entire adaptive extraction history before any
expensive group deletions begin. The remaining pieces of the plan
determine their input restrictions without any more oracle answers.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V G : Finset α} {q m k u : ℕ} [NeZero q] [NeZero m]

def credit (q m : ℕ) [NeZero q] (M : Rank α) (C V : Finset α) :=
  128*V.card / m^2 + (64*m+1-level q m (bad M C) V)

def planLimit (m : ℕ) := 194*m

theorem credit_lt (hv : V.card ≤ m^3) : credit q m M C V < planLimit m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have h := Nat.div_le_div_right (c := m^2) (Nat.mul_le_mul_left 128 hv)
  rw [show 128*m^3 = 128*m*m^2 by ring,Nat.mul_div_cancel _ (by positivity)] at h
  unfold credit planLimit
  omega

theorem spend (hc : M.Indep C) {y : Piece α} (h : PieceOK q m M C V y) :
    credit q m M C (V \ y.2) < credit q m M C V := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hl := level_anti (q := q) (m := m) (V := V) (bad_mono M C)
    (sdiff_subset (t := y.2))
  have hs := card_sdiff_add_card_eq_card h.1
  unfold credit
  by_cases hb : big m y.2
  · unfold big at hb
    have he := Nat.div_le_div_right (c := m^2)
      (show 128*(V \ y.2).card + m^2 ≤ 128*V.card by omega)
    rw [Nat.add_div_right _ (by positivity)] at he
    omega
  · have hg := h.2.1.resolve_left hb
    have htop : level q m (bad M C) V ≤ 64*m := level_le (.inr hg.often)
    have he := level_step (bad_empty hc) (bad_mono M C) hg (by unfold big at hb; omega)
    have hx := Nat.div_le_div_right (c := m^2) (Nat.mul_le_mul_left 128
      (card_le_card (sdiff_subset (s := V) (t := y.2))))
    omega

abbrev Plan (α : Type*) (k : ℕ) := Fin k → Option (Extract α)

def Planned (q m u : ℕ) [NeZero q] (C : Finset α) :
    ∀ k, Finset α → Rank α → Plan α k → Prop
  | 0, V, _, _ => 2*V.card ≤ u
  | k+1, V, M, z =>
    match z 0 with
    | none => 2*V.card ≤ u
    | some (.inl I) => Phase q u M C V (.inl I)
    | some (.inr y) => PieceOK q m M C V y ∧
        Planned q m u C k (V \ y.2) M (fun i => z i.succ)

theorem extractError_nonneg (n q : ℕ) : 0 ≤ extractError n q :=
  add_nonneg (gap_pos q).le (mul_nonneg (Nat.cast_nonneg _) (waveError_pos _ _))

theorem prepare (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (u k : ℕ) (hf : ∀ M, K M → credit q m M C V < k) :
    Trial K (Planned q m u C k V) (k*extractDepth q) (k*(extractWork q*m^2))
      (k*extractError (Fintype.card α) q) := by
  induction k generalizing V K with
  | zero =>
    exact .pure (fun _ => none) (fun M hx => (Nat.not_lt_zero _ (hf M hx)).elim) (by simp)
  | succ k ih =>
    have he := extractError_nonneg (Fintype.card α) q
    have hk := mul_nonneg (Nat.cast_nonneg k) he
    by_cases hs : 2*V.card ≤ u
    · exact .pure (fun _ => none) (fun _ _ => hs) (mul_nonneg (Nat.cast_nonneg _) he)
    rw [Nat.succ_mul k,Nat.succ_mul k,Nat.add_comm (k*extractDepth q),
      Nat.add_comm (k*(extractWork q*m^2)),Nat.cast_succ,add_mul,one_mul,
      add_comm (_*extractError _ _)]
    apply (extract room hc hd).bind (e := k*extractDepth q) (q := k*(extractWork q*m^2)) _ hk
    rintro (I|y)
    · apply Trial.pure (fun _ => some (.inl I)) _ hk
      intro M hx
      have h := hx.2.2.2
      exact ⟨hx.2.1,hx.2.2.1,by omega⟩
    · let E (M : Rank α) := K M ∧ PieceOK q m M C V y
      have lt (M) (hx : E M) : credit q m M C (V \ y.2) < k :=
        (spend (hc M hx.1) hx.2).trans_le (Nat.lt_succ_iff.mp (hf M hx.1))
      have tail := ih (K := E) (fun M hx => hc M hx.1) (hd.mono_right sdiff_subset) lt
      apply tail.map (fun z => Fin.cons (some (.inr y)) z)
      intro M hx z hz
      simp only [Planned,Fin.cons_zero,Fin.cons_succ]
      exact ⟨hx.2,hz⟩

end BatchMI.Efficient
#print axioms BatchMI.Efficient.prepare
