import WorkPhase

/-! Iterate phases and halve the live restriction. The cube-root parameter
is fixed within the whole call, including its final small restrictions. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {K : Rank α → Prop}
  {C V : Finset α} {q m : ℕ} [NeZero q] [NeZero m]

def Progress (k q : ℕ) (C V : Finset α) (M : Rank α) (z : State α) :=
  Interval k q M C V z ∧ Disjoint z.1 z.2

theorem do_interval (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) (k : ℕ) :
    Trial K (Progress k q C V) (k*(phaseDepth q*m)) (k*(phaseWork q*m^3))
      (k*phaseError (Fintype.card α) q m) := by
  induction k generalizing K C V with
  | zero =>
    exact .pure (C,V) (fun M hx => ⟨⟨Advances.refl (hc M hx) _,by simp⟩,hd⟩) (by simp)
  | succ k ih =>
    have h := do_phase room hc hd hv
    have one := h.map (S := fun M (z : State α) => Improved q M C V z ∧ Disjoint z.1 z.2)
      (Finite.next C V) (fun M hx y hy => ⟨improve (hc M hx) y hy,next_sep hd y⟩)
    rw [Nat.succ_mul k,Nat.succ_mul k,Nat.add_comm (k*(phaseDepth q*m)),
      Nat.add_comm (k*(phaseWork q*m^3)),Nat.cast_succ,add_mul,one_mul,
      add_comm (_ * phaseError _ _ _)]
    have he := mul_nonneg (Nat.cast_nonneg k) (phaseError_nonneg (Fintype.card α) q m)
    apply one.bind (e := k*(phaseDepth q*m)) (q := k*(phaseWork q*m^3)) _ he
    intro y
    let E (M : Rank α) := K M ∧ Improved q M C V y ∧ Disjoint y.1 y.2
    by_cases hs : ∃ M, E M
    · obtain ⟨M,hM⟩ := hs
      have small := (card_le_card hM.2.1.1.live).trans hv
      apply (ih (K := E) (fun _ hx => hx.2.1.1.ind) hM.2.2 small).map id
      intro M hx z hz
      refine ⟨⟨hx.2.1.1.trans hz.1.1,?_⟩,hz.2⟩
      change (k+1)*z.2.card + periods q*z.2.card ≤ periods q*V.card
      rw [Nat.succ_mul k]
      have := card_le_card hz.1.1.live
      have := hx.2.1.2
      have := hz.1.2
      omega
    · exact .pure (C,V) (fun M hx => (hs ⟨M,hx⟩).elim) he

def halfRounds (q m : ℕ) := periods q*(phaseDepth q*m)
def halfQueries (q m : ℕ) := periods q*(phaseWork q*m^3)
def halfError (n q m : ℕ) := periods q*phaseError n q m

theorem do_half (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) :
    Trial K (fun M (z : State α) => Advances M C V z.1 z.2 ∧ Disjoint z.1 z.2 ∧
      2*z.2.card ≤ V.card) (halfRounds q m) (halfQueries q m)
      (halfError (Fintype.card α) q m) := by
  apply (do_interval room hc hd hv (periods q)).map id
  intro M _ z hz
  refine ⟨hz.1.1,hz.2,?_⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : 0 < periods q := by unfold periods; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [two_mul,Nat.mul_add]
  exact hz.1.2

theorem halve_to_basis (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) (k : ℕ) (hk : V.card < 2^k) :
    Trial K (fun M => Residual M C V) (k*halfRounds q m) (k*halfQueries q m)
      (k*halfError (Fintype.card α) q m) := by
  induction k generalizing K C V with
  | zero =>
    have he : V = ∅ := by simpa using hk
    exact .pure ∅ (fun M hx => ⟨empty_subset _,by simpa using hc M hx,by rw [he]⟩) (by simp)
  | succ k ih =>
    rw [Nat.succ_mul k,Nat.succ_mul k,Nat.add_comm (k*halfRounds q m),
      Nat.add_comm (k*halfQueries q m),Nat.cast_succ,add_mul,one_mul,
      add_comm (_ * halfError _ _ _)]
    have he := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg (periods q))
      (phaseError_nonneg (Fintype.card α) q m))
    apply (do_half room hc hd hv).bind (e := k*halfRounds q m) (q := k*halfQueries q m) _ he
    intro y
    let E (M : Rank α) := K M ∧ Advances M C V y.1 y.2 ∧ Disjoint y.1 y.2 ∧ 2*y.2.card ≤ V.card
    by_cases hs : ∃ M, E M
    · obtain ⟨M,hM⟩ := hs
      rw [pow_succ] at hk
      have := hM.2.2.2
      exact (ih (K := E) (fun _ hx => hx.2.1.ind) hM.2.2.1 (by omega) (by omega)).map
        (assemble C y.1) (fun _ hx _ hb => assemble_basis hx.2.1 hb)
    · exact .pure ∅ (fun M hx => (hs ⟨M,hx⟩).elim) he

def basisRounds (q : ℕ) := q*periods q*phaseDepth q
def basisQueries (q : ℕ) := q*periods q*phaseWork q
def basisError (n q m : ℕ) := q*halfError n q m

theorem fast_basis (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) :
    Trial K (fun M => Residual M C V) (basisRounds q*m) (basisQueries q*m^3)
      (basisError (Fintype.card α) q m) := by
  refine (halve_to_basis room hc hd hv q (room.small V)).bound ?_ ?_ le_rfl
  · exact le_of_eq (by unfold basisRounds halfRounds; ring)
  · exact le_of_eq (by unfold basisQueries halfQueries; ring)

end BatchMI.Efficient
#print axioms BatchMI.Efficient.fast_basis
