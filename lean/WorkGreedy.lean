import WorkOrder

/-!
# A deterministic nullity-sensitive greedy basis

Each dependent node computes an arbitrary basis of the left half.
The two ordered children then run concurrently. Independent nodes stop
immediately, so the extra unit per child can be charged to the parent.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V A I : Finset α}
  {L k : ℕ} {K : Rank α → Prop}

theorem bisect (w : α → ℤ) (hv : V.card ≤ 2^(k+1)) :
    ∃ A, Initial w V A ∧ A.card ≤ 2^k ∧ (V \ A).card ≤ 2^k := by
  refine ⟨_,take_initial w V (2^k),by simp,?_⟩
  rw [card_sdiff_of_subset (take_sub _ _ _),card_take]
  rw [pow_succ] at hv
  omega

def layer (L : ℕ) := blockRate L + 1
def deep (L k d : ℕ) := k * layer L * (d.sqrt + 1)
def volume (L k d : ℕ) := k * (2*layer L) * d

theorem deep_mono {a b : ℕ} (hab : a ≤ b) : deep L k a ≤ deep L k b :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt hab))

theorem deep_add {a b d : ℕ} (h : a + b = d) :
    blockRate L * (a.sqrt+1) + max (1 + deep L k a) (1 + deep L k b) ≤ deep L (k+1) d := by
  have hl : a ≤ d := by omega
  have hr : b ≤ d := by omega
  have hmax : max (1 + deep L k a) (1 + deep L k b) ≤ 1 + deep L k d :=
    max_le (Nat.add_le_add_left (deep_mono hl) _) (Nat.add_le_add_left (deep_mono hr) _)
  refine (Nat.add_le_add (Nat.mul_le_mul_left (blockRate L)
    (Nat.succ_le_succ (Nat.sqrt_le_sqrt hl))) hmax).trans ?_
  unfold deep layer
  nlinarith

theorem volume_add {a b d : ℕ} (h : a + b = d) (hd : 0 < d) :
    blockRate L * (a+1) + (1 + volume L k a + (1 + volume L k b)) ≤ volume L (k+1) d := by
  have he := Nat.mul_le_mul_left (blockRate L) (show a+1 ≤ 2*d by omega)
  have hsum := congrArg (fun z => k*(2*layer L)*z) h
  unfold volume
  nlinarith only [he,hd,h,show layer L = blockRate L + 1 from rfl,
    Nat.mul_le_mul_right d (show blockRate L + 1 ≤ layer L from le_rfl),hsum]

omit [Fintype α] in
theorem right_sep (hd : Disjoint C V) (hi : I ⊆ A) :
    Disjoint (C ∪ I) (V \ A) :=
  disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset,disjoint_sdiff.mono_left hi⟩

theorem low_order (w : α → ℤ) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hk : V.card ≤ 2^k) (hc : ∀ M, K M → M.Indep C) :
    Learns K (fun M => ordered M C V w)
      (fun M => 1 + deep L k (null M C V)) (fun M => 1 + volume L k (null M C V)) := by
  induction k generalizing K C V with
  | zero =>
    rw [pow_zero] at hk
    apply (learns_indep K (C ∪ V)).change (fun b => if b then V else ∅) (fun _ h => h)
    · rintro M hM _ rfl
      split
      · exact (ordered_of_ind ‹_› hd).symm
      · exact (ordered_of_single (hc M hM) hd ‹_› hk).symm
    · intros; omega
    · intros; omega
  | succ k ih =>
    obtain ⟨A,ha,h1,h2⟩ := bisect w hk
    have hda := hd.mono_right ha.1
    have hva := (card_le_card ha.1).trans_lt hv
    have hvb := (card_le_card (sdiff_subset (s := V) (t := A))).trans_lt hv
    apply (learns_indep K (C ∪ V)).bind (e := fun M => deep L (k+1) (null M C V))
      (q := fun M => volume L (k+1) (null M C V))
    intro b
    let D (M : Rank α) := K M ∧ b = M.Indep (C ∪ V)
    by_cases hb : b
    · exact .pure V (fun M hx => (ordered_of_ind (Eq.mp hx.2 hb) hd).symm)
    have one := low_basis (K := D) hda hva (fun M hM => hc M hM.1)
    refine one.seq (D := fun I M => max (1 + deep L k (null M C A))
      (1 + deep L k (null M (C ∪ I) (V \ A))))
      (P := fun I M => 1 + volume L k (null M C A) +
        (1 + volume L k (null M (C ∪ I) (V \ A)))) ?_ ?_ ?_
    · intro I
      let E (M : Rank α) := D M ∧ Residual M C A I
      by_cases he : ∃ M, E M
      · obtain ⟨M,hM⟩ := he
        have left := ih (K := E) hda hva h1 (fun M hx => hc M hx.1.1)
        have right := ih (K := E) (right_sep hd hM.2.sub) hvb h2 (fun _ hx => hx.2.ind)
        exact left.zip right (· ∪ ·) (by
          rintro M hx _ _ rfl rfl
          exact ordered_split ha hx.2)
      · exact .pure ∅ fun M hM => (he ⟨M,hM⟩).elim
    · exact fun _ _ _ hi => deep_add (null_split hi ha.1)
    · intro M hx I hi
      have hf : ¬M.Indep (C ∪ V) := fun h => hb (Eq.mpr hx.2 h)
      exact volume_add (null_split hi ha.1) (null_pos hf hd)

/-- One common budget coefficient for depth and work. -/
def greedyRate (L : ℕ) := 1 + L * (2*layer L)

theorem low_greedy (w : α → ℤ) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hc : ∀ M, K M → M.Indep C) :
    Learns K (fun M => ordered M C V w)
      (fun M => greedyRate L * ((null M C V).sqrt+1))
      (fun M => greedyRate L * (null M C V+1)) := by
  apply (low_order w hd hv hv.le hc).bound
  · intro M _
    unfold deep greedyRate
    nlinarith [Nat.zero_le (L * layer L * ((null M C V).sqrt+1))]
  · intro M _
    unfold volume greedyRate
    nlinarith

theorem learn_rejects {m : ℕ} (w : α → ℤ) (hd : Disjoint C V) (hv : V.card < 2^L)
    (hb : V.card ≤ m^2) (hc : ∀ M, K M → M.Indep C) :
    Learns K (fun M => rejects M C V w) (fun _ => greedyRate L * (m+1))
      (fun M => greedyRate L * ((rejects M C V w).card+1)) := by
  apply (low_greedy w hd hv hc).change (V \ ·) (fun _ hx => hx)
  · rintro M _ _ rfl; rfl
  · intro M hM
    have hp := Nat.sqrt_le_sqrt ((null_le (hc M hM)).trans hb)
    have h : (m^2).sqrt ≤ m := by
      have hs := Nat.sqrt_le (m^2)
      nlinarith
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (hp.trans h))
  · intro M hM
    rw [card_rejects (hc M hM) hd]

end BatchMI.Efficient
#print axioms BatchMI.Efficient.low_greedy
