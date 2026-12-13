import WorkHalving

/-! Guess doubling without knowledge of the nullity. The stopping test
observes the amount of progress. Every successful guess gives a basis. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] {M : Rank α} {C V C' V' B : Finset α}

def assemble (C C' B : Finset α) := (C' ∪ B) \ C

theorem assemble_basis (h : Advances M C V C' V') (hb : Residual M C' V' B) :
    Residual M C V (assemble C C' B) := by
  have eq : C ∪ assemble C C' B = C' ∪ B := by
    rw [assemble,union_sdiff_self_eq_union,union_eq_right.mpr (h.keep.trans subset_union_left)]
  refine ⟨?_,by rw [eq]; exact hb.ind,by rw [eq,hb.eq,h.eq]⟩
  intro e he
  obtain ⟨he,hout⟩ := mem_sdiff.mp he
  exact (mem_union.mp (union_subset h.added
    (hb.sub.trans (h.live.trans subset_union_right)) he)).resolve_left hout

def Guess (C V : Finset α) (h : ℕ) (M : Rank α) : Option (Finset α) → Prop
  | none => h^2 < null M C V
  | some B => Residual M C V B

variable [Fintype α] {K : Rank α → Prop} {h L k : ℕ}

theorem try_guess (hh : 0 < h) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hk : V.card < 2^k) (hc : ∀ M, K M → M.Indep C) :
    Solves K (Guess C V h) (fun _ => k*(4*h*L)) (fun _ => k*(4*h*(h*L))) := by
  induction k generalizing C V K with
  | zero =>
    rw [pow_zero] at hk
    have he : V = ∅ := card_eq_zero.mp (by omega)
    exact .pure (some ∅) fun M hM => ⟨empty_subset _,by simpa using hc M hM,by rw [he]⟩
  | succ k ih =>
    rw [Nat.succ_mul k,Nat.add_comm (k*(4*h*L)),Nat.succ_mul k,Nat.add_comm (k*(4*h*(h*L)))]
    apply (paid_steps (4*h) hh hd hv le_rfl hc).bind
      (e := fun _ => k*(4*h*L)) (q := fun _ => k*(4*h*(h*L)))
    intro z
    let D (M : Rank α) := K M ∧ Paid h V.card (4*h) C V M z
    by_cases half : 2*z.2.card ≤ V.card
    · by_cases hx : ∃ M, D M
      · obtain ⟨M,hM⟩ := hx
        rw [pow_succ] at hk
        have recSol := ih (K := D) hM.2.1.sep (by omega) (by omega)
          (fun _ hx => hx.2.1.adv.ind)
        apply recSol.map (Option.map (assemble C z.1))
        intro M hx y hy
        cases y with
        | none => exact lt_of_lt_of_le hy hx.2.1.cost
        | some b => exact assemble_basis hx.2.1.adv hy
      · exact .pure none fun M hM => (hx ⟨M,hM⟩).elim
    · exact .pure none fun _ hx => lt_of_not_ge (fun hg => half (hx.2.half hh hg))

/-- The next guess can only run after a failed, hence too small, guess. -/
def Affordable (d h : ℕ) := h ≤ 2*(d.sqrt+1) ∧ h^2 ≤ 4*(d+1)

theorem double_affordable {d : ℕ} (hg : h^2 < d) : Affordable d (2*h) := by
  have hs := Nat.le_sqrt.mpr (show h*h ≤ d by simpa [sq] using hg.le)
  unfold Affordable
  rw [mul_pow]
  omega

theorem doubling (t : ℕ) (hh : 0 < h) (hd : Disjoint C V) (hv : V.card < 2^L)
    (ht : V.card ≤ 2^t*h) (hc : ∀ M, K M → M.Indep C)
    (ha : ∀ M, K M → Affordable (null M C V) h) :
    Solves K (fun M => Residual M C V)
      (fun M => (t+1)*(8*L^2*((null M C V).sqrt+1)))
      (fun M => (t+1)*(16*L^2*(null M C V+1))) := by
  induction t generalizing K h with
  | zero =>
    rw [pow_zero,one_mul] at ht
    apply (try_guess hh hd hv hv hc).change (fun y => y.getD ∅) (fun _ hx => hx)
    · intro M hM y hy
      cases y with
      | some B => exact hy
      | none =>
        have hl : null M C V ≤ h^2 := (null_le (hc M hM)).trans
          (ht.trans (Nat.le_self_pow (by decide) _))
        exact (not_lt_of_ge hl hy).elim
    · intro M hM
      nlinarith only [Nat.mul_le_mul_left (4*L^2) (ha M hM).1]
    · intro M hM
      nlinarith only [Nat.mul_le_mul_left (4*L^2) (ha M hM).2]
  | succ t ih =>
    rw [pow_succ,Nat.mul_assoc] at ht
    have one := try_guess hh hd hv hv hc
    refine one.seq
      (D := fun _ M => (t+1)*(8*L^2*((null M C V).sqrt+1)))
      (P := fun _ M => (t+1)*(16*L^2*(null M C V+1))) ?_ ?_ ?_
    · intro y
      cases y with
      | some B => exact .pure B fun _ hx => hx.2
      | none =>
        exact ih (K := fun M => K M ∧ Guess C V h M none) (by omega) ht
          (fun M hx => hc M hx.1) (fun _ hx => double_affordable hx.2)
    · intro M hM _ _
      nlinarith only [Nat.mul_le_mul_left (4*L^2) (ha M hM).1]
    · intro M hM _ _
      nlinarith only [Nat.mul_le_mul_left (4*L^2) (ha M hM).2]

def blockRate (L : ℕ) := (L+1)*(16*L^2)

theorem low_basis (hd : Disjoint C V) (hv : V.card < 2^L) (hc : ∀ M, K M → M.Indep C) :
    Solves K (fun M => Residual M C V)
      (fun M => blockRate L * ((null M C V).sqrt+1))
      (fun M => blockRate L * (null M C V+1)) := by
  apply (doubling L (h := 1) (by decide) hd hv (by simpa using hv.le) hc
    (by intro M _; unfold Affordable; omega)).bound
  · intro M _
    rw [blockRate,Nat.mul_assoc (L+1)]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · intro M _
    rw [blockRate,Nat.mul_assoc (L+1)]

end BatchMI.Efficient
#print axioms BatchMI.Efficient.low_basis
