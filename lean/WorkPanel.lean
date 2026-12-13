import WorkIsolated

/-! Oracle implementation of a batch of votes, the two frequency
classifications and the final simultaneous conflict tests. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α β γ : Type*} {K : Rank α → Prop} {R : Rank α → β → Prop}
  {S : Rank α → γ → Prop} {d e p w : ℕ} {ε : ℝ}

theorem Solves.thenTrial [Fintype β] (h : Solves K R (fun _ => d) (fun _ => p))
    (g : ∀ y, Trial (fun M => K M ∧ R M y) S e w ε) (he : 0 ≤ ε) :
    Trial K S (d+e) (p+w) ε := by
  simpa only [zero_add] using (h.trial (ε := 0) le_rfl).bind g he

theorem Trial.finish (h : Trial K R d p ε)
    (g : ∀ y, Solves (fun M => K M ∧ R M y) S (fun _ => e) (fun _ => w)) :
    Trial K S (d+e) (p+w) ε := by
  obtain ⟨n,hn,G,hg,ht⟩ := h
  exact ⟨n,hn,G,hg,fun i => (ht i).bind (e := fun _ => e) (q := fun _ => w)
    (fun y => (g y).restrict fun _ hx => ⟨hx.1.1,hx.2⟩)⟩

variable [LinearOrder α] [Fintype α] {C V G : Finset α} {q m : ℕ} [NeZero q]

theorem learn_ballot (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (hn : Fintype.card α < 2^q) (G : Finset α) (a : Ticket α q m) :
    Learns K (fun M => ballot M C V G a) (fun _ => q+q) (fun _ => q+q) := by
  refine (learn_cutoff hc ((card_le_univ V).trans_lt hn) a.1).bind
    (e := fun _ => q) (q := fun _ => q) ?_
  intro i
  apply learn_pick (Z := fun M => circuit M C V a.1 \ G) a.2 _ hn
  intro T
  apply (test_after hd (fun M hx => hc M hx.1) i (fun _ hx => hx.2) (T \ G)).map id
  rintro M _ _ rfl
  apply propext
  constructor
  · rintro ⟨x,hx,hh⟩
    exact ⟨x,mem_sdiff.mpr ⟨hx,(mem_sdiff.mp hh).2⟩,(mem_sdiff.mp hh).1⟩
  · rintro ⟨x,hh,hx⟩
    exact ⟨x,(mem_sdiff.mp hh).1,mem_sdiff.mpr ⟨hx,(mem_sdiff.mp hh).2⟩⟩

def voted (M : Rank α) (C V G : Finset α) (z : Panel α q m) := ballot M C V G ∘ z
def support {n : ℕ} (u : Fin n → Finset α) := univ.biUnion u

theorem panel_votes (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (hn : Fintype.card α < 2^q) (G : Finset α) (z : Panel α q m) :
    Learns K (fun M => voted M C V G z) (fun _ => q+q) (fun _ => m^2*(q+q)) := by
  have h := learns_all (f := fun i M => ballot M C V G (z i)) (P := fun _ _ => q+q)
    (fun i => learn_ballot hc hd hn G (z i))
  simpa only [voted,Function.comp_def,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h

def inspect {n : ℕ} (u : Fin n → Finset α) (W : Finset α) (bits : Fin n → Prop) :=
  (univ.filter fun i => Hits (u i) W ∧ ¬bits i).biUnion u

theorem panel_direct (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (hn : Fintype.card α < 2^q) (z : Panel α q m) (U : Finset α)
    (u : Fin (m^2) → Finset α) (hu : ∀ M, K M → u = voted M C V G z) :
    Learns K (fun M => direct M C V G z U) (fun _ => q+1) (fun _ => m^2*(q+1)) := by
  let W := support u \ U
  have h := learns_all (P := fun _ _ => q+1)
    (f := fun i M => Hits (circuit M C V (z i).1) (rivals u W i))
    (fun i => test_circuit hd hc ((card_le_univ V).trans_lt hn) (z i).1 (rivals u W i))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply h.map (inspect u W)
  rintro M hM _ rfl
  unfold W
  rw [hu M hM]
  rfl

def Scored (C V G : Finset α) (z : Panel α q m) (M : Rank α) (y : Finset α × Finset α) :=
  Finds C V q m M y ∧ (Lucky M C V G z → Useful q m M C V G y)

def panelDepth (q : ℕ) := (q+q) + (classDepth q + (q+1))
def panelWork (q : ℕ) := (q+q) + (classWork q + classWork q + (q+1))
def panelError (n q : ℕ) := voteError n q + voteError n q

variable [NeZero m]

theorem panel (room : Room α q m) (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V)
    (G : Finset α) (z : Panel α q m) :
    Trial K (Scored C V G z) (panelDepth q) (panelWork q*m^2)
      (panelError (Fintype.card α) q) := by
  have hg := gap_pos q
  have he : 0 ≤ panelError (Fintype.card α) q := by unfold panelError voteError; positivity
  have hw : panelWork q*m^2 = m^2*(q+q)+(classWork q*m^2+classWork q*m^2+m^2*(q+1)) := by
    unfold panelWork
    ring
  rw [panelDepth,hw]
  apply (panel_votes hc hd room.size G z).thenTrial (e := classDepth q+(q+1))
    (w := classWork q*m^2+classWork q*m^2+m^2*(q+1)) _ he
  intro u
  let E (M : Rank α) := K M ∧ u = voted M C V G z
  by_cases h : ∃ M, E M
  · obtain ⟨M,hM⟩ := h
    have hs : support u ⊆ V := by rw [hM.2]; exact observed_sub z
    have ht : (support u).card ≤ m^2 := by rw [hM.2]; exact observed_small ballot_thin z
    have hc' (M) (hx : E M) := hc M hx.1
    have cl (a : ℕ) (ha : 0 < a) (ha' : a ≤ 65536) := classify room ha ha' hc' hd hs ht
    have both := (cl 512 (by decide) (by decide)).zip
      (U := fun M (y : Finset α × Finset α) =>
        Classified q m 512 C V (support u) M y.1 ∧ Classified q m 65536 C V (support u) M y.2)
      (cl 65536 (by decide) le_rfl) Prod.mk (fun _ _ _ _ h₁ h₂ => ⟨h₁,h₂⟩)
    rw [max_self] at both
    apply both.finish (e := q+1) (w := m^2*(q+1))
    rintro ⟨U,H⟩
    apply (panel_direct hc' hd room.size z U u (G := G) (fun _ hx => hx.2)).change
      (fun D => (D,H)) (fun _ hx => hx.1)
    · rintro M ⟨hM,hu,hh⟩ _ rfl
      rw [hM.2] at hu hh
      exact gains (hc' M hM) hd hu hh
    all_goals intros; exact le_rfl
  · exact .pure (∅,∅) (fun M hM => (h ⟨M,hM⟩).elim) he

end BatchMI.Efficient
#print axioms BatchMI.Efficient.panel
