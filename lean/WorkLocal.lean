import WorkVerify

/-! Use the same failure parameter but a local cube root at every node
of the prescribed-order recursion. In particular, work is proportional
to the size of the node, including the cost of verifying the candidate. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [Fintype α] {n q m k : ℕ}

theorem local_cube (hm : 0 < m) (hn : n ≤ m^3) :
    ∃ t, 0 < t ∧ t ≤ m ∧ n ≤ t^3 ∧ t^3 ≤ 8*(n+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨1,by decide,le_rfl,hn,by omega⟩
    by_cases hs : n ≤ m^3
    · obtain ⟨t,ht,hl,hu,hv⟩ := ih (by omega) hs
      exact ⟨t,ht,by omega,hu,hv⟩
    · refine ⟨m+1,hm,le_rfl,hn,?_⟩
      have hh := Nat.pow_le_pow_left (by omega : m+1 ≤ 2*m) 3
      rw [mul_pow] at hh
      omega

theorem Room.down (h : Room α q m) (hk : k ≤ m) : Room α q k :=
  ⟨h.size,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hk 2))).trans h.trials⟩

theorem basisError_nonneg (n q m : ℕ) : 0 ≤ basisError n q m :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (phaseError_nonneg _ _ _))

theorem basisError_mono (n q : ℕ) (hk : k ≤ m) : basisError n q k ≤ basisError n q m := by
  unfold basisError halfError phaseError
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (extractError_nonneg _ _) (gap_pos _).le)
  exact_mod_cast (show planLimit k ≤ planLimit m from Nat.mul_le_mul_left _ hk)

def nodeDepth (q m : ℕ) := basisRounds q*m+1
def nodeWork (q : ℕ) := 16*basisQueries q + 2

variable [LinearOrder α] {K : Rank α → Prop} {C V A : Finset α}

theorem single_order (w : α → ℤ) (hd : Disjoint C V) (hc : ∀ M, K M → M.Indep C)
    (hv : V.card ≤ 1) :
    Learns K (fun M => ordered M C V w) (fun _ => 1) (fun _ => 1) := by
  apply (learns_indep K (C ∪ V)).map (fun b => if b then V else ∅)
  rintro M hM _ rfl
  split
  · exact (ordered_of_ind ‹_› hd).symm
  · exact (ordered_of_single (hc M hM) hd ‹_› hv).symm

variable [NeZero q] [NeZero m]

theorem local_basis (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) (hp : 0 < V.card) (ha : A ⊆ V) :
    Checked K (fun M => Residual M C A) (nodeDepth q m) (nodeWork q*V.card)
      (V.card*basisError (Fintype.card α) q m) := by
  have hs := card_le_card ha
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨t,ht,hl,hu,ht'⟩ := local_cube hm (hs.trans hv)
  let _ : NeZero t := ⟨ht.ne'⟩
  refine (checked_basis (room.down hl) hc (hd.mono_right ha) hu).bound
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl)) ?_ ?_
  · have hw : t^3 ≤ 16*V.card := by omega
    unfold nodeWork
    nlinarith [Nat.mul_le_mul_left (basisQueries q) hw]
  · apply (basisError_mono _ _ hl).trans
    exact le_mul_of_one_le_left (basisError_nonneg _ _ _) (by exact_mod_cast hp)

def orderDepth (k q m : ℕ) := (k+1)*nodeDepth q m
def orderWork (k q n : ℕ) := (k+1)*nodeWork q*n
def orderError (k q m n s : ℕ) := ((k:ℝ)+1)*s*basisError n q m

theorem orderError_nonneg (k q m n s : ℕ) : 0 ≤ orderError k q m n s :=
  mul_nonneg (by positivity) (basisError_nonneg _ _ _)

theorem fast_order (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) (w : α → ℤ) (k : ℕ) (hk : V.card ≤ 2^k) :
    Checked K (fun M B => B = ordered M C V w) (orderDepth k q m) (orderWork k q V.card)
      (orderError k q m (Fintype.card α) V.card) := by
  induction k generalizing K C V with
  | zero =>
    rw [pow_zero] at hk
    rcases V.eq_empty_or_nonempty with rfl|he
    · exact .pure ∅ (by simp [ordered]) (orderError_nonneg _ _ _ _ _)
    · refine ((single_order w hd hc hk).checked
        (orderError_nonneg _ _ _ _ _)).bound ?_ ?_ le_rfl
      · simp [orderDepth,nodeDepth]
      · have := card_pos.mpr he
        simp only [orderWork,zero_add,one_mul,nodeWork]
        exact Nat.mul_pos (by omega) this
  | succ k ih =>
    rcases V.eq_empty_or_nonempty with rfl|he
    · exact .pure ∅ (by simp [ordered]) (orderError_nonneg _ _ _ _ _)
    obtain ⟨A,ha,h1,h2⟩ := bisect w hk
    have hleft := local_basis room hc hd hv (card_pos.mpr he) ha.1
    have hw : orderWork k q A.card + orderWork k q (V \ A).card = orderWork k q V.card := by
      unfold orderWork
      rw [← Nat.mul_add,Nat.add_comm A.card,card_sdiff_add_card_eq_card ha.1]
    have herr : orderError k q m (Fintype.card α) A.card +
        orderError k q m (Fintype.card α) (V \ A).card =
        orderError k q m (Fintype.card α) V.card := by
      have hs := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card ha.1)
      rw [Nat.cast_add] at hs
      unfold orderError
      rw [← hs]
      ring
    let R (M : Rank α) (B : Finset α) := B = ordered M C V w
    have branch (I : Finset α) :
        Checked (fun M => K M ∧ Residual M C A I) R (orderDepth k q m)
          (orderWork k q V.card) (orderError k q m (Fintype.card α) V.card) := by
      let E (M : Rank α) := K M ∧ Residual M C A I
      by_cases h : ∃ M, E M
      · obtain ⟨M,hM⟩ := h
        have l := ih (K := E) (fun M hx => hc M hx.1) (hd.mono_right ha.1)
          ((card_le_card ha.1).trans hv) h1
        have r := ih (K := E) (fun _ hx => hx.2.ind) (right_sep hd hM.2.sub)
          ((card_le_card sdiff_subset).trans hv) h2
        have both := l.zip (U := R) r (· ∪ ·) (by
          rintro M hx _ _ rfl rfl
          exact ordered_split ha hx.2)
        rw [max_self,hw,herr] at both
        exact both
      · exact .pure ∅ (fun M hx => (h ⟨M,hx⟩).elim) (orderError_nonneg _ _ _ _ _)
    apply (hleft.bind branch (orderError_nonneg _ _ _ _ _)).bound
    · exact le_of_eq (by unfold orderDepth; ring)
    · exact le_of_eq (by unfold orderWork; ring)
    · exact le_of_eq (by unfold orderError; push_cast; ring)

end BatchMI.Efficient
#print axioms BatchMI.Efficient.fast_order
