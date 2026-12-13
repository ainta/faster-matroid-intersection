import WorkPrefix
import Shrink

/-!
# Simultaneous tests on disjoint blocks

A batch either locates an independent block or safely removes one element
from every tested block. In the latter case the nullity pays for the batch.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α} {C V G D : Finset α}

def null (M : Rank α) (C V : Finset α) := C.card + V.card - M.r (C ∪ V)

theorem null_sum (M : Rank α) (C V : Finset α) :
    null M C V + M.r (C ∪ V) = C.card + V.card :=
  Nat.sub_add_cancel ((rank_le_card M _).trans (card_union_le _ _))

theorem null_le (hc : M.Indep C) : null M C V ≤ V.card := by
  have h := M.mono (subset_union_left (s₁ := C) (s₂ := V))
  rw [hc] at h
  unfold null
  omega

theorem safe_empty (M : Rank α) (C V : Finset α) : Safe M C V ∅ := by
  simp [Safe]

theorem safe_more (h : Safe M C G D) (hs : G ⊆ V) : Safe M C V D := by
  refine ⟨h.1.trans hs,?_⟩
  have he := spanning_union M (union_subset_union_right sdiff_subset) h.2 (V \ G)
  have eq : (G \ D) ∪ (V \ G) = V \ D := by
    ext e
    have hg : e ∈ G → e ∈ V := @hs e
    have hd : e ∈ D → e ∈ G := @h.1 e
    simp only [mem_union,mem_sdiff]
    grind
  simpa only [union_assoc,eq,union_sdiff_of_subset hs] using he

theorem safe_of_flat (hs : D ⊆ V) (h : ∀ x ∈ D, ¬Jump M (C ∪ (V \ D)) x) :
    Safe M C V D := by
  have hh := flat_union h
  rw [union_assoc,sdiff_union_of_subset hs] at hh
  exact ⟨hs,hh.symm⟩

def Blocks (C V : Finset α) (r h : ℕ) (M : Rank α) : Action α → Prop
  | .inl I => I ⊆ V ∧ M.Indep (C ∪ I) ∧ I.card = r
  | .inr Z => Safe M C V Z ∧ Z.card = h

variable [Fintype α] {K : Rank α → Prop} {L h r : ℕ}

def blockChoice (V : Finset α) (i : ℕ) : Action α :=
  if i = V.card then .inl V else .inr (take 0 V (i+1) \ take 0 V i)

theorem block_spec (hc : M.Indep C) (V : Finset α) :
    Blocks C V V.card 1 M (blockChoice V (stop M C V 0)) := by
  have hi := stop_ind (w := 0) (V := V) hc
  unfold blockChoice
  split
  · rename_i he
    rw [he,take_full] at hi
    exact ⟨subset_rfl,hi,rfl⟩
  · rename_i he
    have hl := lt_of_le_of_ne stop_le he
    obtain ⟨x,hx,hout,heq⟩ := take_succ 0 hl
    have hf := stop_next hl
    rw [heq,union_insert] at hf
    rw [heq,insert_sdiff_of_notMem _ hout,sdiff_self]
    refine ⟨safe_of_flat (singleton_subset_iff.mpr hx) ?_,card_singleton _⟩
    intro y hy hj
    obtain rfl := mem_singleton.mp hy
    apply hf
    refine (hj.sub (union_subset_union_right ?_)).add hi
    intro z hz
    exact mem_sdiff.mpr ⟨take_sub _ _ _ hz,fun hz' => hout ((mem_singleton.mp hz') ▸ hz)⟩

def joinBlocks : Action α → Action α → Action α
  | .inl I, _ => .inl I
  | .inr D, y => carry D y

theorem blocks (hc : ∀ M, K M → M.Indep C) (hv : V.card < 2^L) (hh : h*r ≤ V.card) :
    Solves K (Blocks C V r h) (fun _ => L) (fun _ => h*L) := by
  induction h generalizing V with
  | zero => exact .pure (.inr ∅) (fun M _ => ⟨safe_empty M C V,rfl⟩)
  | succ h ih =>
    rw [Nat.succ_mul] at hh
    obtain ⟨G,hg,hsize⟩ := exists_subset_card_eq (show r ≤ V.card by omega)
    have hs := card_sdiff_add_card_eq_card hg
    have first : Solves K (Blocks C G r 1) (fun _ => L) (fun _ => L) := by
      apply (learn_stop 0 ((card_le_card hg).trans_lt hv) hc).map (blockChoice G)
      rintro M hM _ rfl
      rw [← hsize]
      exact block_spec (hc M hM) G
    have rest := ih (V := V \ G) (by omega) (by omega)
    rw [Nat.succ_mul,Nat.add_comm (h*L)]
    have zipped := first.zip (U := Blocks C V r (h+1)) rest joinBlocks (by
      intro M _ y z hy hz
      rcases y with I|D
      · exact ⟨hy.1.trans hg,hy.2⟩
      rcases z with I|Z
      · exact ⟨hz.1.trans sdiff_subset,hz.2⟩
      have hd := hy.1.1
      have dis : Disjoint D Z :=
        disjoint_left.mpr fun _ he hm => (mem_sdiff.mp (hz.1.1 hm)).2 (hd he)
      refine ⟨combine_delete hg hd (safe_more hy.1 hg) hz.1,?_⟩
      rw [card_union_of_disjoint dis,hy.2,hz.2,Nat.add_comm])
    simpa using zipped

end BatchMI.Efficient
