import WorkPanel

/-! Parallel repetitions of a vote batch. Retain a single large direct
deletion if one is available. Otherwise collect all frequency certificates.
The circuit distribution is fixed throughout the waves of one extraction. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V G H J : Finset α} {q m k t : ℕ} [NeZero q]

def big (m : ℕ) (D : Finset α) := m^2 ≤ 128*D.card

def Cluster (q m : ℕ) [NeZero q] (M : Rank α) (C V G : Finset α) :=
  G ⊆ V ∧ ∀ x ∈ G, 1/(price m:ℝ) ≤ freq q m M C V x

def Wave (q m k : ℕ) [NeZero q] (C V G : Finset α) (M : Rank α) : Action α → Prop
  | .inl D => Safe M C V D ∧ big m D
  | .inr H => G ⊆ H ∧ Cluster q m M C V H ∧
    (uncovered q m M C V H ≤ 1/16 ∨ big m H ∨
      energy (circuit (q := q) (m := m) M C V) H + (k:ℝ)/128 ≤
      energy (circuit (q := q) (m := m) M C V) G)

omit [LinearOrder α] [Fintype α] in
theorem big_mono (h : G ⊆ H) (hg : big m G) : big m H :=
  hg.trans (Nat.mul_le_mul_left _ (card_le_card h))

theorem uncovered_anti (h : G ⊆ H) : uncovered q m M C V H ≤ uncovered q m M C V G :=
  pr_mono fun _ hn hg => hn (hg.trans h)

def combine (m : ℕ) (G : Finset α) (y : Fin t → Finset α × Finset α) : Action α :=
  if h : ∃ i, big m (y i).1 then .inl (y h.choose).1
  else .inr (G ∪ univ.biUnion fun i => (y i).2)

theorem one_wave (hg : Cluster q m M C V G) (y : Fin t → Finset α × Finset α)
    (h : ∀ i, Finds C V q m M (y i)) (hs : ∃ i, Useful q m M C V G (y i)) :
    Wave q m 1 C V G M (combine m G y) := by
  unfold combine
  split
  · rename_i hd
    exact ⟨(h hd.choose).1,hd.choose_spec⟩
  · rename_i hd
    let J := G ∪ univ.biUnion fun i => (y i).2
    have hz : G ⊆ J := subset_union_left
    have sub (i : Fin t) : (y i).2 ⊆ J :=
      (subset_biUnion_of_mem (fun j => (y j).2) (mem_univ i)).trans subset_union_right
    refine ⟨hz,⟨union_subset hg.1 (biUnion_subset.mpr fun i _ => (h i).2.1),?_⟩,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hg.2 x hx
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
      exact (h i).2.2 x hx
    · obtain ⟨i,hi⟩ := hs
      rcases hi with hu|hb|hb|he
      · exact Or.inl ((uncovered_anti hz).trans hu)
      · exact (hd ⟨i,hb⟩).elim
      · exact Or.inr (Or.inl (big_mono (sub i) hb))
      · right; right
        have hl := he.trans (energy_drop (circuit (q := q) (m := m) M C V) hz (sub i))
        rw [Nat.cast_one,add_comm]
        exact le_sub_iff_add_le.mp hl

theorem more_waves (h : Wave q m 1 C V G M (.inr H))
    {y : Action α} (g : Wave q m k C V H M y) : Wave q m (k+1) C V G M y := by
  cases y with
  | inl D => exact g
  | inr J =>
    refine ⟨h.1.trans g.1,g.2.1,?_⟩
    rcases h.2.2 with hu|hb|he
    · exact Or.inl ((uncovered_anti g.1).trans hu)
    · exact Or.inr (Or.inl (big_mono g.1 hb))
    rcases g.2.2 with hu|hb|he'
    · exact Or.inl hu
    · exact Or.inr (Or.inl hb)
    right; right
    rw [Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_one] at he
    linarith

def waveWork (q : ℕ) := 256*q*panelWork q
def waveError (n q : ℕ) := gap q + (↑(256*q : ℕ) : ℝ)*panelError n q

theorem waveError_pos (n q : ℕ) : 0 ≤ waveError n q := by
  unfold waveError panelError voteError gap
  positivity

variable [NeZero m]

set_option synthInstance.maxSize 300 in
theorem wave (room : Room α q m) (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (hg : ∀ M, K M → Cluster q m M C V G) :
    Trial K (Wave q m 1 C V G) (panelDepth q) (waveWork q*m^2)
      (waveError (Fintype.card α) q) := by
  let Good (z : Fin (256*q) → Panel α q m) (M : Rank α) :=
    ∃ i, Lucky M C V G (z i)
  have hgood (M : Rank α) (_ : K M) : pr (fun z => ¬Good z M) ≤ gap q := by
    simp only [Good,not_exists]
    exact miss_many (fun z : Panel α q m => Lucky M C V G z) (by decide)
      (by simpa using lucky_rate (q := q) (m := m) M C V G) q
  unfold waveError
  apply Trial.sample Good hgood
  · intro z
    have h := Trial.all (S := fun i => Scored C V G (z i)) fun i => panel room hc hd G (z i)
    rw [Fintype.card_fin] at h
    apply h.change (combine m G) (fun _ hx => hx.1) _ le_rfl (by unfold waveWork; ring_nf; exact le_rfl)
      le_rfl
    intro M hx y hy
    obtain ⟨i,hi⟩ := hx.2
    exact one_wave (hg M hx.1) y (fun j => (hy j).1) ⟨i,(hy i).2 hi⟩
  · unfold panelError voteError gap
    positivity

theorem waves (room : Room α q m) (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (hg : ∀ M, K M → Cluster q m M C V G) (k : ℕ) :
    Trial K (Wave q m k C V G) (k*panelDepth q) (k*(waveWork q*m^2))
      (k*waveError (Fintype.card α) q) := by
  induction k generalizing K G with
  | zero =>
    apply Trial.pure (.inr G)
    · exact fun M hM => ⟨subset_rfl,hg M hM,Or.inr (Or.inr (by simp))⟩
    · simp
  | succ k ih =>
    rw [Nat.succ_mul k,Nat.succ_mul k,Nat.add_comm (k*panelDepth q),
      Nat.add_comm (k*(waveWork q*m^2)),Nat.cast_succ,add_mul,one_mul,add_comm (_ * waveError _ _)]
    have he := mul_nonneg (Nat.cast_nonneg k) (waveError_pos (Fintype.card α) q)
    apply (wave room hc hd hg).bind (e := k*panelDepth q) (p := waveWork q*m^2)
      (q := k*(waveWork q*m^2)) _ he
    rintro (D|H)
    · exact .pure (.inl D) (fun _ hx => hx.2) he
    · let E (M : Rank α) := K M ∧ Wave q m 1 C V G M (.inr H)
      exact (ih (K := E) (G := H) (fun M hx => hc M hx.1) (fun _ hx => hx.2.2.1)).map
        id (fun _ hx _ hy => more_waves hx.2 hy)

end BatchMI.Efficient
#print axioms BatchMI.Efficient.waves
