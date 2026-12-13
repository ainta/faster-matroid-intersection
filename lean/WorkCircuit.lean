import WorkWindow

/-!
# Using the first circuit without listing it

The circuit lives in the contracted matroid. A single test on the first
dependent prefix answers an intersection query. A vote with a circuit
avoiding all the other selected elements certifies a safe deletion.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V D G T : Finset α}
  {q m : ℕ} [NeZero q] {r : Toss α q m} {x : α}

def circuit (M : Rank α) (C V : Finset α) (r : Toss α q m) :=
  (window M C V r).filter fun x =>
    cutoff M C V r < (pool V r).card ∧ M.Indep ((C ∪ window M C V r).erase x)

@[simp] theorem mem_circuit :
    x ∈ circuit M C V r ↔ x ∈ window M C V r ∧
      cutoff M C V r < (pool V r).card ∧ M.Indep ((C ∪ window M C V r).erase x) := mem_filter

theorem circuit_sub : circuit M C V r ⊆ V := (filter_subset _ _).trans window_sub

def Hits (X T : Finset α) := ∃ x ∈ X, x ∈ T

theorem circuit_test (hc : M.Indep C) (hd : Disjoint C V) :
    Hits (circuit M C V r) T ↔
    cutoff M C V r < (pool V r).card ∧ M.Indep (C ∪ (window M C V r \ T)) := by
  constructor
  · rintro ⟨x,hx,ht⟩
    have hout := disjoint_right.mp hd (circuit_sub hx)
    obtain ⟨_,hl,hi⟩ := mem_circuit.mp hx
    refine ⟨hl,hi.subset ?_⟩
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · exact mem_erase.mpr ⟨fun h => hout (h ▸ hy),mem_union_left _ hy⟩
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun h => hn (h.symm ▸ ht),mem_union_right _ hw⟩
  · rintro ⟨hl,hi⟩
    obtain ⟨e,_,he⟩ := window_one hc hl
    obtain ⟨x,hx,hout,hx'⟩ := pivot_outside (window_bad hl) he hi
    have hw := (mem_union.mp hx).resolve_left (fun h => hout (mem_union_left _ h))
    exact ⟨x,mem_circuit.mpr ⟨hw,hl,hx'⟩,by
      by_contra hn
      exact hout (mem_union_right _ (mem_sdiff.mpr ⟨hw,hn⟩))⟩

theorem circuit_sees (hd : Disjoint C V) (hx : x ∈ circuit M C V r) : sees M C V x r := by
  have hout := disjoint_right.mp hd (circuit_sub hx)
  obtain ⟨hm,hl,hi⟩ := mem_circuit.mp hx
  obtain ⟨t,ht⟩ := initial_cut (take_initial (key r) (pool V r) (cutoff M C V r+1)) ⟨x,hm⟩
  change window M C V r = _ at ht
  refine ⟨t,?_,?_⟩
  · have he : testSet C V x r t = (C ∪ window M C V r).erase x := by
      ext y
      by_cases h : y = x
      · simp [testSet,h,hout]
      · simp [testSet,ht,h]
    exact he.symm ▸ hi
  · rw [testSet,← ht,← union_insert,insert_erase hm]
    exact window_bad hl

theorem direct_safe (hc : M.Indep C) (hd : Disjoint C V)
    (h : ∀ x ∈ D, ∃ r : Toss α q m,
      x ∈ circuit M C V r ∧ ¬Hits (circuit M C V r) (D.erase x)) : Safe M C V D := by
  have hs : D ⊆ V := by
    intro x hx
    obtain ⟨_,hh,_⟩ := h x hx
    exact circuit_sub hh
  apply safe_of_flat hs
  intro x hx hj
  obtain ⟨r,hm,hn⟩ := h x hx
  obtain ⟨_,hl,hi⟩ := mem_circuit.mp hm
  apply hn
  refine (circuit_test hc hd).mpr ⟨hl,?_⟩
  let S := (C ∪ (window M C V r \ D))
  have hi' : M.Indep S := by
    apply hi.subset
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_erase.mpr ⟨fun he => disjoint_right.mp hd (hs hx) (he ▸ h),mem_union_left _ h⟩
    obtain ⟨hy,hn⟩ := mem_sdiff.mp h
    exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ hx),mem_union_right _ hy⟩
  have hs' : S ⊆ C ∪ (V \ D) := union_subset_union_right
    (sdiff_subset_sdiff window_sub subset_rfl)
  apply ((hj.sub hs').add hi').subset
  intro y hy
  by_cases he : y = x
  · simp [he]
  apply mem_insert_of_mem
  rcases mem_union.mp hy with h|h
  · exact mem_union_left _ h
  obtain ⟨hy,hn⟩ := mem_sdiff.mp h
  exact mem_union_right _ (mem_sdiff.mpr ⟨hy,fun hh => hn (mem_erase.mpr ⟨he,hh⟩)⟩)

theorem early_hit (hc : M.Indep C) (hd : Disjoint C V) {j : ℕ} (hj : j ≤ 64*m)
    (h : ¬bad M C (arrives j G r) ∧ bad M C (arrives j (V \ G) r)) :
    ¬circuit M C V r ⊆ G := by
  have hs : arrives j (V \ G) r ⊆ arrives j V r := by
    intro y hy
    simp only [arrives,sample,mem_filter,mem_sdiff] at hy ⊢
    exact ⟨hy.1.1,hy.2⟩
  obtain ⟨hl,hw⟩ := reaches hc (earlier_initial hj) (bad_mono M C hs h.2)
  have hh : Hits (circuit M C V r) (V \ G) := by
    refine (circuit_test hc hd).mpr ⟨hl,(not_not.mp h.1).subset (union_subset_union_right ?_)⟩
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have hv := hw hy
    simp only [arrives,sample,mem_filter] at hv ⊢
    exact ⟨by_contra fun hg => hn (mem_sdiff.mpr ⟨hv.1,hg⟩),hv.2⟩
  obtain ⟨x,hx,hn⟩ := hh
  exact fun g => (mem_sdiff.mp hn).2 (g hx)

def uncovered (q m : ℕ) [NeZero q] (M : Rank α) (C V G : Finset α) :=
  pr (fun r : Toss α q m => ¬circuit M C V r ⊆ G)

def freq (q m : ℕ) [NeZero q] (M : Rank α) (C V : Finset α) (x : α) :=
  pr (fun r : Toss α q m => x ∈ circuit M C V r)

theorem captures (hc : M.Indep C) (hd : Disjoint C V) (hg : G ⊆ V)
    (ho : 1/2 ≤ chance q m (bad M C) V (64*m))
    (hu : uncovered q m M C V G ≤ 1/16) : Captured q m (bad M C) V G :=
  ⟨hg,ho,fun _ hj => (pr_mono fun _ h => early_hit hc hd hj h).trans hu⟩

end BatchMI.Efficient
