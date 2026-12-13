import WorkBlocks

/-!
# Amortized progress for one nullity guess

With h blocks, charge contractions against the number of remaining elements
and deletions against the nullity. Four times h steps suffice to halve the
remaining set whenever its starting nullity is at most h².
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α} {C V : Finset α} {h r j N k : ℕ}

abbrev State (α : Type*) := Finset α × Finset α

structure StateOK (C V : Finset α) (M : Rank α) (z : State α) : Prop where
  adv : Advances M C V z.1 z.2
  sep : Disjoint z.1 z.2
  cost : null M z.1 z.2 ≤ null M C V

theorem StateOK.trans {y z : State α} (h : StateOK C V M y) (g : StateOK y.1 y.2 M z) :
    StateOK C V M z :=
  ⟨h.adv.trans g.adv,g.sep,g.cost.trans h.cost⟩

def Step (h : ℕ) (C V : Finset α) (M : Rank α) (z : State α) :=
  StateOK C V M z ∧
  (z.2.card + 2*h*z.2.card ≤ 2*h*V.card ∨ null M z.1 z.2 + h ≤ null M C V)

theorem drop_ratio {I : Finset α} (hi : I ⊆ V) (hsize : V.card ≤ 2*h*I.card) :
    (V \ I).card + 2*h*(V \ I).card ≤ 2*h*V.card := by
  rw [← card_sdiff_add_card_eq_card hi, Nat.mul_add]
  have := card_le_card (sdiff_subset (s := V) (t := I))
  omega

theorem apply_blocks (hc : M.Indep C) (hd : Disjoint C V)
    (hr : V.card ≤ 2*h*r) (hj : j = h ∨ V.card ≤ 2*h*j)
    (a : Action α) (ha : Blocks C V r j M a) : Step h C V M (Finite.next C V a) := by
  rcases a with I|D
  · have eq : C ∪ I ∪ (V \ I) = C ∪ V := by rw [union_assoc,union_sdiff_of_subset ha.1]
    refine ⟨⟨⟨subset_union_left,union_subset_union_right ha.1,sdiff_subset,ha.2.1,congrArg M.r eq⟩,
      disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset,disjoint_sdiff⟩,?_⟩,
      Or.inl (drop_ratio ha.1 (ha.2.2.symm ▸ hr))⟩
    change null M (C ∪ I) (V \ I) ≤ _
    unfold null
    rw [eq,card_union_of_disjoint (hd.mono_right ha.1)]
    have := card_sdiff_add_card_eq_card ha.1
    omega
  · have he : null M C (V \ D) + D.card = null M C V := by
      have h1 := null_sum M C (V \ D)
      rw [ha.1.2] at h1
      have := null_sum M C V
      have := card_sdiff_add_card_eq_card ha.1.1
      omega
    refine ⟨⟨⟨subset_rfl,subset_union_left,sdiff_subset,hc,ha.1.2⟩,hd.mono_right sdiff_subset,
      (Nat.le_add_right _ _).trans_eq he⟩,?_⟩
    rcases hj with rfl|hl
    · exact Or.inr (ha.2 ▸ he.le)
    · exact Or.inl (drop_ratio ha.1.1 (ha.2.symm ▸ hl))

theorem block_sizes (hh : 0 < h) (n : ℕ) :
    ∃ j r, j ≤ h ∧ j*r ≤ n ∧ n ≤ 2*h*r ∧ (j = h ∨ n ≤ 2*h*j) := by
  by_cases hn : h ≤ n
  · refine ⟨h,n/h,le_rfl,Nat.mul_div_le _ _,?_,Or.inl rfl⟩
    have h1 := Nat.lt_mul_div_succ n hh
    have h2 := Nat.mul_le_mul_left h ((Nat.le_div_iff_mul_le hh).mpr (by simpa : 1*h ≤ n))
    rw [Nat.mul_add,Nat.mul_one] at h1
    rw [Nat.mul_one] at h2
    rw [Nat.mul_assoc]
    omega
  · by_cases hz : n = 0
    · exact ⟨0,0,by simp [hz]⟩
    · exact ⟨1,1,by simp; omega⟩

/-- Charge nullity against a single fixed upper bound on the starting size. -/
def Paid (h N k : ℕ) (C V : Finset α) (M : Rank α) (z : State α) :=
  StateOK C V M z ∧
    k*h*z.2.card + 2*h^2*z.2.card + null M z.1 z.2*N ≤ 2*h^2*V.card + null M C V*N

theorem Step.paid {y : State α} (hy : Step h C V M y) (hn : V.card ≤ N) :
    Paid h N 1 C V M y := by
  have hs := card_le_card hy.1.adv.live
  refine ⟨hy.1,?_⟩
  rcases hy.2 with he|he
  · have hp := Nat.mul_le_mul_left h he
    have hx := Nat.mul_le_mul_right N hy.1.cost
    rw [one_mul]
    convert Nat.add_le_add hp hx using 1 <;> ring
  · have hp := Nat.mul_le_mul_right N he
    have hx := Nat.mul_le_mul_left h (hs.trans hn)
    have hw := Nat.mul_le_mul_left (2*h^2) hs
    rw [Nat.add_mul] at hp
    rw [one_mul]
    omega

theorem Paid.more {y z : State α} (hy : Paid h N 1 C V M y)
    (hz : Paid h N k y.1 y.2 M z) : Paid h N (k+1) C V M z := by
  refine ⟨hy.1.trans hz.1,?_⟩
  have he := Nat.mul_le_mul_left h (card_le_card hz.1.adv.live)
  have h1 := hy.2
  have h2 := hz.2
  rw [one_mul] at h1
  rw [Nat.succ_mul,Nat.add_mul]
  omega

theorem Paid.half {z : State α} (hy : Paid h V.card (4*h) C V M z)
    (hh : 0 < h) (hg : null M C V ≤ h^2) : 2*z.2.card ≤ V.card := by
  have hp := Nat.mul_le_mul_right V.card hg
  have h1 := hy.2
  apply le_of_mul_le_mul_left _ (show 0 < 3*h^2 by positivity)
  nlinarith only [h1,hp,Nat.zero_le (null M z.1 z.2*V.card)]

variable [Fintype α] {L : ℕ} {K : Rank α → Prop}

theorem one_step (hh : 0 < h) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hc : ∀ M, K M → M.Indep C) :
    Solves K (Step h C V) (fun _ => L) (fun _ => h*L) := by
  obtain ⟨j,r,hj,hb,hr,hj'⟩ := block_sizes hh V.card
  exact (blocks hc hv hb).change (Finite.next C V) (fun _ hx => hx)
    (fun M hM => apply_blocks (hc M hM) hd hr hj') (fun _ _ => le_rfl)
    (fun _ _ => Nat.mul_le_mul_right _ hj)

theorem paid_steps (k : ℕ) (hh : 0 < h) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hn : V.card ≤ N) (hc : ∀ M, K M → M.Indep C) :
    Solves K (Paid h N k C V) (fun _ => k*L) (fun _ => k*(h*L)) := by
  induction k generalizing K C V with
  | zero =>
    exact .pure (C,V) fun M hM => ⟨⟨Advances.refl (hc M hM) V,hd,le_rfl⟩,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (k*L),Nat.add_comm (k*(h*L))]
    apply (one_step hh hd hv hc).bind (e := fun _ => k*L) (q := fun _ => k*(h*L))
    intro y
    let D (M : Rank α) := K M ∧ Step h C V M y
    by_cases he : ∃ M, D M
    · obtain ⟨M,hM⟩ := he
      have hs := card_le_card hM.2.1.adv.live
      exact (ih (K := D) hM.2.1.sep (hs.trans_lt hv) (hs.trans hn)
        (fun _ hx => hx.2.1.adv.ind)).map id (fun _ hx _ hz => (hx.2.paid hn).more hz)
    · exact .pure (C,V) fun M hM => (he ⟨M,hM⟩).elim

end BatchMI.Efficient
