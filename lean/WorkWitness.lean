import WorkPeel

/-!
# Rejection lists under one exclusion mask

Every prefix here avoids *all* the candidates. The candidates may occur
in many rejection lists. Removing their union is safe, as each rejection
is witnessed by prefix elements and earlier candidates.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V G D X Y : Finset α} {q m : ℕ} [NeZero q]

theorem advance_safe (hd : D ⊆ V) (hx : X ⊆ D) (hy : Y ⊆ X)
    (h : Safe M C V (D \ X))
    (hr : ∀ x ∈ X \ Y, ∃ P ⊆ V \ D, x ∈ rejects M (C ∪ P) X 0) :
    Safe M C V (D \ Y) := by
  have hh : X ⊆ V \ (D \ X) := fun _ hm =>
    mem_sdiff.mpr ⟨hd (hx hm),fun hn => (mem_sdiff.mp hn).2 hm⟩
  have hs : Safe M C (V \ (D \ X)) (X \ Y) := by
    apply safe_ordered (w := 0) (sdiff_subset.trans hh)
    intro x hx' hj
    obtain ⟨P,hp,hm⟩ := hr x hx'
    apply (mem_rejects.mp hm).2
    apply hj.sub
    intro e he
    rcases mem_union.mp he with he|he
    · apply mem_union_left
      rcases mem_union.mp he with he|he
      · exact mem_union_left _ he
      obtain ⟨hv,hn⟩ := mem_sdiff.mp (hp he)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,fun ht =>
        hn (mem_sdiff.mp ht).1⟩,fun ht => hn (hx (mem_sdiff.mp ht).1)⟩)
    · obtain ⟨he,hb⟩ := mem_inter.mp he
      by_cases ht : e ∈ X \ Y
      · exact mem_union_right _ (mem_inter.mpr ⟨ht,hb⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hh he,ht⟩))
  have heq : (D \ X) ∪ (X \ Y) = D \ Y := by
    ext e
    have hs : e ∈ Y → e ∈ X := @hy e
    have hd : e ∈ X → e ∈ D := @hx e
    simp only [mem_union,mem_sdiff]
    tauto
  rw [← heq]
  exact combine_delete h.1 subset_rfl h hs

def candidates (G : Finset α) (D : Mask α q) := G.filter fun x => D x = 0

def rejection (C V : Finset α) (i : Fin q) (D : Mask α q)
    (M : Rank α) (r : Toss α q m) (X : Finset α) :=
  rejects M (C ∪ front M C V (fixRow i D r)) X 0

theorem rejection_mono (C V G : Finset α) (M : Rank α) (i : Fin q) (D : Mask α q) :
    Shrinking (candidates G D) (rejection (m := m) C V i D M) :=
  ⟨fun _ _ _ => sdiff_subset,fun _ _ _ hs _ => rejects_mono hs⟩

theorem rejected_of_seen {x : α} {i : Fin q} {D : Mask α q} {r : Toss α q m}
    (hx : x ∈ X) (hm : D x = 0) (h : sees M C V x (fixRow i D r)) :
    x ∈ rejection C V i D M r X :=
  mem_rejects.mpr ⟨hx,fun hj => front_spans i D hm h (hj.sub subset_union_left)⟩

theorem report_safe (hg : G ⊆ V) (i : Fin q) (D : Mask α q) (j : ℕ)
    (z : Deck (Toss α q m) (j+1)) :
    Safe M C V (report (rejection C V i D M) (candidates G D) j z) := by
  let F := rejection (m := m) C V i D M
  let W := candidates G D
  have hw : W ⊆ V := (filter_subset _ _).trans hg
  apply active_induct (F := F) (D := W) (P := fun X => Safe M C V (W \ X)) _ _ z
  · simpa using safe_empty M C V
  intro X hx hs n r
  apply advance_safe hw hx sdiff_subset hs
  intro x hm
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hm
  have hit : ∃ k, x ∈ F (r k) X := by
    by_contra! h
    exact hn (mem_retire.mpr ⟨hx',h⟩)
  obtain ⟨k,hk⟩ := hit
  refine ⟨front M C V (fixRow i D (r k)),?_,hk⟩
  intro y hy
  exact mem_sdiff.mpr ⟨front_sub hy,fun ht => front_avoids _ _ _ _ _ _ hy (mem_filter.mp ht).2⟩

/-- Depth and per-entry coefficients for the masked rejection lists. -/
def listDepth (q m : ℕ) := q + greedyRate q * (m+1)
def listWork (q : ℕ) := q + greedyRate q

theorem list_rejections (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hg : G ⊆ V) (hb : G.card ≤ m^2) (i : Fin q) (D : Mask α q) :
    CanList K (candidates G D) (rejection (m := m) C V i D) (listDepth q m) (listWork q) := by
  intro r X hx
  have hs := hx.trans (filter_subset _ _)
  have hv := hs.trans hg
  let a := fixRow i D r
  refine (learn_front hc (room.small V) a).seq
    (D := fun _ _ => greedyRate q * (m+1))
    (P := fun P M => greedyRate q * ((rejects M (C ∪ P) X 0).card+1)) ?_ ?_ ?_
  · intro P
    by_cases h : Disjoint (C ∪ P) X
    · apply (learn_rejects (K := fun M => K M ∧ P = front M C V a) 0 h (room.small X)
        ((card_le_card hs).trans hb) ?_).map id
      · rintro M ⟨_,rfl⟩ _ rfl; rfl
      · rintro M ⟨hM,rfl⟩
        exact front_ind (hc M hM)
    · apply Solves.pure ∅
      rintro M ⟨_,rfl⟩
      exact (h (disjoint_union_left.mpr ⟨hd.mono_right hv,disjoint_left.mpr
        fun _ hy hx' => front_avoids M C V i D r hy (mem_filter.mp (hx hx')).2⟩)).elim
  · exact fun _ _ _ _ => le_rfl
  · rintro M _ _ rfl
    unfold rejection a listWork
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) le_rfl

end BatchMI.Efficient
#print axioms BatchMI.Efficient.list_rejections
