import WorkCircuit
import WorkHarvest

/-!
# Querying a first circuit

After locating the first dependent prefix, each group test costs one bit.
A search that visits only children of positive nodes costs one initial
query and at most two queries per reported element per level.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V X D T : Finset α} {L k : ℕ} {Z : Rank α → Finset α}

def Testable (K : Rank α → Prop) (Z : Rank α → Finset α) :=
  ∀ T, Learns K (fun M => Hits (Z M) T) (fun _ => 1) (fun _ => 1)

omit [LinearOrder α] [Fintype α] in
theorem Testable.restrict {K' : Rank α → Prop} (h : Testable K Z) (hK : ∀ M, K' M → K M) :
    Testable K' Z := fun T => (h T).restrict hK

omit [Fintype α] in
theorem hits_iff : Hits X T ↔ (X ∩ T).Nonempty := by simp [Hits,Finset.Nonempty]

theorem list_hits (h : Testable K Z) (ht : T.card ≤ 2^k) :
    Learns K (fun M => Z M ∩ T) (fun _ => k+1)
      (fun M => 1 + 2*k*(Z M ∩ T).card) := by
  induction k generalizing K T with
  | zero =>
    rw [pow_zero] at ht
    apply (h T).change (fun b => if b then T else ∅) (fun _ hx => hx)
    · rintro M _ _ rfl
      split
      · rename_i ha
        exact (eq_of_subset_of_card_le inter_subset_right
          (ht.trans (card_pos.mpr (hits_iff.mp ha)))).symm
      · rename_i ha
        exact (not_nonempty_iff_eq_empty.mp (mt hits_iff.mpr ha)).symm
    · intros; omega
    · intros; omega
  | succ k ih =>
    obtain ⟨A,ha,h1,h2⟩ := bisect 0 ht
    apply (h T).seq (D := fun _ _ => k+1) (P := fun _ M => 2*(k+1)*(Z M ∩ T).card)
    · intro b
      let E (M : Rank α) := K M ∧ b = Hits (Z M) T
      by_cases hb : b
      · have he := h.restrict (K' := E) fun _ hx => hx.1
        have l := ih he h1
        have r := ih he h2
        have eq (M : Rank α) : Z M ∩ A ∪ Z M ∩ (T \ A) = Z M ∩ T := by
          rw [← inter_union_distrib_left,union_sdiff_of_subset ha.1]
        have both := l.zip (U := fun M y => y = Z M ∩ T) r (· ∪ ·)
          (by rintro M _ _ _ rfl rfl; exact eq M)
        refine both.bound (by simp) ?_
        intro M hx
        have hp : 0 < (Z M ∩ T).card := card_pos.mpr (hits_iff.mp (Eq.mp hx.2 hb))
        have hd : Disjoint (Z M ∩ A) (Z M ∩ (T \ A)) :=
          disjoint_sdiff.mono inter_subset_right inter_subset_right
        have hs := congrArg card (eq M)
        rw [card_union_of_disjoint hd] at hs
        nlinarith
      · exact .pure ∅ (fun _ hx => (not_nonempty_iff_eq_empty.mp
          (mt hits_iff.mpr fun hy => hb (Eq.mpr hx.2 hy))).symm)
    · intros; omega
    · exact fun _ _ _ _ => le_rfl

variable {q m : ℕ} [NeZero q] {r : Toss α q m}

theorem test_after (hd : Disjoint C V) (hc : ∀ M, K M → M.Indep C)
    (i : ℕ) (hi : ∀ M, K M → i = cutoff M C V r) :
    Testable K (fun M => circuit M C V r) := by
  intro T
  apply (learns_indep K (C ∪ (take (key r) (pool V r) (i+1) \ T))).map
    (fun b => i < (pool V r).card ∧ b)
  rintro M hM _ rfl
  rw [hi M hM]
  exact propext (circuit_test (hc M hM) hd).symm

theorem test_circuit (hd : Disjoint C V) (hc : ∀ M, K M → M.Indep C)
    (hv : V.card < 2^L) (r : Toss α q m) (T : Finset α) :
    Learns K (fun M => Hits (circuit M C V r) T) (fun _ => L+1) (fun _ => L+1) := by
  refine (learn_cutoff hc hv r).bind (e := fun _ => 1) (q := fun _ => 1) ?_
  intro i
  exact test_after hd (fun M hx => hc M hx.1) i (fun _ hx => hx.2) T

def occurrences (q m : ℕ) [NeZero q] (C V : Finset α) (M : Rank α) (r : Toss α q m)
    (X : Finset α) := circuit M C V r ∩ X

theorem occ_mono (M : Rank α) (C V D : Finset α) : Shrinking D (occurrences q m C V M) :=
  ⟨fun _ _ _ => inter_subset_right,fun _ _ _ h _ => inter_subset_inter subset_rfl h⟩

theorem list_circuit (hd : Disjoint C V) (hc : ∀ M, K M → M.Indep C)
    (hv : V.card < 2^L) (hs : D ⊆ V) :
    CanList K D (occurrences q m C V) (2*L+1) (2*L+1) := by
  intro r X hx
  refine (learn_cutoff hc hv r).seq (D := fun _ _ => L+1)
    (P := fun _ M => 1 + 2*L*(circuit M C V r ∩ X).card) ?_ ?_ ?_
  · intro i
    exact list_hits (test_after hd (fun M he => hc M he.1) i (fun _ he => he.2))
      ((card_le_card (hx.trans hs)).trans hv.le)
  · intros; omega
  · intros; unfold occurrences; nlinarith

end BatchMI.Efficient
#print axioms BatchMI.Efficient.list_circuit
