import Spacing
import Chances

/-!
# The information obtained from a single priority order

Testing every prefix with one element omitted, and then included, detects
all the required witnesses. The omitted element's own coin is irrelevant.
The first dependent prefix is needed only for the proof of progress.
-/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α} {C V W X : Finset α}

def bad (M : Rank α) (C T : Finset α) : Prop := ¬M.Indep (C ∪ T)

theorem bad_mono (M : Rank α) (C : Finset α) : Monotone (bad M C) :=
  fun _ _ h hd hi => hd (hi.subset (union_subset_union_right h))

theorem bad_empty (h : M.Indep C) : ¬bad M C ∅ := by simpa [bad]

/-- When removing one element breaks the unique dependence of W, there
is such an element outside any specified independent set X. -/
theorem pivot_outside {e : α} (hw : ¬M.Indep W) (he : M.Indep (W.erase e))
    (hi : M.Indep X) : ∃ x ∈ W, x ∉ X ∧ M.Indep (W.erase x) := by
  have hem : e ∈ W := by
    by_contra h
    rw [erase_eq_of_notMem h] at he
    exact hw he
  obtain ⟨B,hB⟩ := residual_exists M (U := W)
    (hi.subset (inter_subset_left (s₁ := X) (s₂ := W)))
  let T := X ∩ W ∪ B
  have ht : M.Indep T := hB.ind
  have hwt : ¬W ⊆ T := fun h => hw (ht.subset h)
  obtain ⟨x,hx,hn⟩ := not_subset.mp hwt
  have hn' : x ∉ X := fun h => hn (mem_union_left _ (mem_inter.mpr ⟨h,hx⟩))
  refine ⟨x,hx,hn',?_⟩
  have sub : T ⊆ W.erase x := by
    have hs : T ⊆ W := union_subset inter_subset_right hB.sub
    exact fun y hy => mem_erase.mpr ⟨fun heq => hn (heq ▸ hy),hs hy⟩
  have eq : M.r T = M.r W := hB.eq.trans (by rw [union_eq_right.mpr inter_subset_right])
  have h1 := M.mono sub
  have h2 := M.mono (erase_subset e W)
  have h3 := rank_le_card M (W.erase x)
  have h4 := card_erase_add_one hx
  have h5 := card_erase_add_one hem
  unfold Rank.Indep at he ⊢
  omega

abbrev Cut (α : Type*) (m : ℕ) := Fin (64*m+1) × α

variable {q m : ℕ} [NeZero q]

def prefixAt (V : Finset α) (r : Toss α q m) (t : Cut α m) :=
  V.filter fun y => tick (r y) < t.1.val ∨ (tick (r y) = t.1.val ∧ y ≤ t.2)

def testSet (C V : Finset α) (x : α) (r : Toss α q m) (t : Cut α m) :=
  C ∪ (prefixAt V r t).erase x

def sees (M : Rank α) (C V : Finset α) (x : α) (r : Toss α q m) :=
  ∃ t : Cut α m, M.Indep (testSet C V x r t) ∧ ¬M.Indep (insert x (testSet C V x r t))

theorem sees_ignore (M : Rank α) (C V : Finset α) (x : α) :
    Ignores (sees (q := q) (m := m) M C V x) x := by
  intro r r' he
  have eq (t : Cut α m) : testSet C V x r t = testSet C V x r' t := by
    unfold testSet
    congr 1
    ext y
    by_cases h : y = x
    · simp [h]
    · simp [prefixAt,h,he y h]
  simp only [sees,eq]

theorem outside_row {r : Toss α q m} {t : Cut α m} {D : Mask α q}
    {j : Fin q} {y : α} (h : y ∈ prefixAt V (fixRow j D r) t) : D y ≠ 0 := by
  have h1 := (mem_filter.mp h).2
  have h2 := t.1.isLt
  have live' := tick_live (c := fixRow j D r y) (by omega)
  simpa [fixRow] using live' j

variable [Fintype α]

def key (r : Toss α q m) (y : α) : ℤ := tick (r y)

theorem first_prefix (hc : M.Indep C) (r : Toss α q m) {j : ℕ} (hj : j ≤ 64*m)
    (hd : bad M C (arrives j V r)) :
    ∃ (t : Cut α m) (e : α), prefixAt V r t ⊆ arrives j V r ∧
      bad M C (prefixAt V r t) ∧ M.Indep ((C ∪ prefixAt V r t).erase e) := by
  let P := arrives j V r
  let w := key r
  have hp : IsPrefix w (univ.filter fun y => tick (r y) ≤ j) := by
    intro y hy z hz
    have hh := (mem_filter.mp hy).2
    rw [mem_before] at hz
    unfold w key at hz
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have init : ∀ e ∈ P, ∀ y ∈ V, y ∈ before w e → y ∈ P := by
    intro e he y hy hye
    simp only [P,arrives,sample,mem_filter] at he ⊢
    exact ⟨hy,(mem_filter.mp (hp e (mem_filter.mpr ⟨mem_univ _,he.2⟩) hye)).2⟩
  suffices h : ∀ W : Finset α, W ⊆ P →
      (∀ e ∈ W, ∀ y ∈ V, y ∈ before w e → y ∈ W) → bad M C W →
      ∃ (t : Cut α m) (e : α), prefixAt V r t ⊆ P ∧
        bad M C (prefixAt V r t) ∧ M.Indep ((C ∪ prefixAt V r t).erase e) from
    h P Subset.rfl init hd
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro sub hw hbad
    have ne : W.Nonempty := nonempty_iff_ne_empty.mpr (fun h => bad_empty hc (h ▸ hbad))
    obtain ⟨e,he,hmax⟩ := last_item w ne
    by_cases dep : bad M C (W.erase e)
    · apply ih (W.erase e) (erase_ssubset he) ((erase_subset _ _).trans sub) _ dep
      intro z hz y hy hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hz
      have hz' := (hmax z hm).resolve_left hne
      have hbe := prefix_before w e z hz' hb
      exact mem_erase.mpr ⟨by intro h; subst y; simp at hbe, hw z hm y hy hb⟩
    have he' := sub he
    simp only [P,arrives,sample,mem_filter] at he'
    let t : Cut α m := (⟨tick (r e),by omega⟩,e)
    have eq : prefixAt V r t = W := by
      ext y
      simp only [prefixAt,mem_filter,t]
      constructor
      · rintro ⟨hv,hv'⟩
        by_cases h : y = e
        · rwa [h]
        · apply hw e he y hv
          simp only [mem_before,w,key,Int.ofNat_lt,Int.ofNat_inj]
          exact hv'.imp_right (fun hh => ⟨hh.1, lt_of_le_of_ne hh.2 h⟩)
      · intro hy
        have h := sub hy
        simp only [P,arrives,sample,mem_filter] at h
        refine ⟨h.1,?_⟩
        rcases hmax y hy with h'|h'
        · simp [h']
        · simp only [mem_before,w,key,Int.ofNat_lt,Int.ofNat_inj] at h'
          exact h'.imp_right (fun hh => ⟨hh.1,hh.2.le⟩)
    refine ⟨t,e,?_⟩
    rw [eq]
    refine ⟨sub,hbad,?_⟩
    apply (not_not.mp dep).subset
    intro x hx
    obtain ⟨hn,hm⟩ := mem_erase.mp hx
    exact mem_union.mpr ((mem_union.mp hm).imp_right (fun w => mem_erase.mpr ⟨hn,w⟩))

theorem missed (hc : M.Indep C) (r : Toss α q m) {j : ℕ} (hj : j ≤ 64*m)
    {G : Finset α} (hd : bad M C (arrives j V r)) (hg : ¬bad M C (arrives j G r)) :
    ∃ x ∈ V, x ∉ G ∧ sees M C V x r := by
  obtain ⟨t,e,hs,hb,hr⟩ := first_prefix hc r hj hd
  obtain ⟨x,hx,hout,hi⟩ := pivot_outside hb hr (not_not.mp hg)
  have hn : x ∉ C := fun h => hout (mem_union_left _ h)
  have hpre := (mem_union.mp hx).resolve_left hn
  have hv := hs hpre
  simp only [arrives,sample,mem_filter] at hv
  have ng : x ∉ G := by
    intro h
    apply hout
    exact mem_union_right _ (show x ∈ arrives j G r by simp [arrives,sample,h,hv.2])
  refine ⟨x,hv.1,ng,t,?_,?_⟩
  · have he : testSet C V x r t = (C ∪ prefixAt V r t).erase x := by
      ext y
      by_cases h : y = x
      · simp [h,testSet,hn]
      · simp [testSet,h]
    rwa [he]
  · unfold testSet
    rw [← union_insert,insert_erase hpre]
    exact hb

end BatchMI.Finite

