import WorkGuess

/-! Ordered greedy after a known contraction. Rejection witnesses can
use earlier candidates even if those candidates are also rejected. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V A I X D : Finset α}
  {w : α → ℤ} {x y : α}

theorem before_smaller (h : y ∈ before w x) :
    (before w y).card < (before w x).card :=
  card_lt_card ⟨prefix_before w x y h,fun hs => by simpa using hs h⟩

theorem safe_ordered (hs : D ⊆ V)
    (h : ∀ x ∈ D, ¬Jump M ((C ∪ (V \ D)) ∪ (D ∩ before w x)) x) : Safe M C V D := by
  apply safe_of_flat hs
  intro x
  induction x using (measure (fun z => (before w z).card)).wf.induction with
  | h x ih =>
    intro hx hj
    apply h x hx
    apply jump_spanned hj
    intro y hy hj'
    rcases mem_union.mp hy with hm | hm
    · exact hj'.out hm
    · obtain ⟨hy',hb⟩ := mem_inter.mp hm
      exact ih y (before_smaller hb) hy' hj'

def ordered (M : Rank α) (C V : Finset α) (w : α → ℤ) :=
  V.filter fun x => Jump M (C ∪ (V ∩ before w x)) x

def rejects (M : Rank α) (C V : Finset α) (w : α → ℤ) := V \ ordered M C V w

@[simp] theorem mem_ordered :
    x ∈ ordered M C V w ↔ x ∈ V ∧ Jump M (C ∪ (V ∩ before w x)) x := mem_filter

@[simp] theorem mem_rejects :
    x ∈ rejects M C V w ↔ x ∈ V ∧ ¬Jump M (C ∪ (V ∩ before w x)) x := by
  simp only [rejects,mem_sdiff,mem_ordered]
  tauto

theorem rejects_mono (hs : X ⊆ V) : rejects M C X w ⊆ rejects M C V w := by
  intro e he
  obtain ⟨hx,hf⟩ := mem_rejects.mp he
  exact mem_rejects.mpr ⟨hs hx,fun hj => hf (hj.sub
    (union_subset_union_right (inter_subset_inter hs subset_rfl)))⟩

theorem ordered_ind (hc : M.Indep C) (hs : X ⊆ ordered M C V w) : M.Indep (C ∪ X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with h|h
    · simpa [h]
    obtain ⟨x,hx,hm⟩ := last_item w h
    have hj := (mem_ordered.mp (hs hx)).2
    have sub : X.erase x ⊆ V ∩ before w x := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact mem_inter.mpr ⟨(mem_ordered.mp (hs hy)).1,(hm y hy).resolve_left hne⟩
    have hi := ih (X.erase x) (erase_ssubset hx) ((erase_subset x X).trans hs)
    simpa only [← union_insert,insert_erase hx] using
      (hj.sub (union_subset_union_right sub)).add hi

theorem ordered_basis (hc : M.Indep C) : Residual M C V (ordered M C V w) := by
  have hs : ordered M C V w ⊆ V := filter_subset _ _
  refine ⟨hs,ordered_ind hc subset_rfl,?_⟩
  have hh : Safe M C V (rejects M C V w) := by
    refine safe_ordered (w := w) sdiff_subset ?_
    intro x hx hj
    apply (mem_rejects.mp hx).2
    apply hj.sub
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (mem_union_left _ hy)
    obtain ⟨hv,hb⟩ := mem_inter.mp hy
    by_cases h : y ∈ rejects M C V w
    · exact mem_union_right _ (mem_inter.mpr ⟨h,hb⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩))
  simpa only [rejects,Finset.sdiff_sdiff_eq_self hs] using hh.2

theorem card_rejects (hc : M.Indep C) (hd : Disjoint C V) :
    (rejects M C V w).card = null M C V := by
  have hr := ordered_basis (V := V) (w := w) hc
  have := hr.size hd
  rw [rejects,card_sdiff_of_subset hr.sub,null]
  omega

theorem ordered_of_ind (h : M.Indep (C ∪ V)) (hd : Disjoint C V) :
    ordered M C V w = V := by
  have hr := ordered_basis (V := V) (w := w) (h.subset subset_union_left)
  have he := hr.size hd
  rw [h,card_union_of_disjoint hd] at he
  exact eq_of_subset_of_card_le hr.sub (by omega)

omit [Fintype α] in
theorem null_pos (h : ¬M.Indep (C ∪ V)) (hd : Disjoint C V) : 0 < null M C V := by
  have hh := null_sum M C V
  unfold Rank.Indep at h
  rw [card_union_of_disjoint hd] at h
  omega

theorem ordered_of_single (hc : M.Indep C) (hd : Disjoint C V) (h : ¬M.Indep (C ∪ V))
    (hv : V.card ≤ 1) : ordered M C V w = ∅ := by
  have hr := ordered_basis (V := V) (w := w) hc
  have he := hr.size hd
  have := null_sum M C V
  have := null_pos h hd
  exact card_eq_zero.mp (by omega)

omit [Fintype α] in
theorem null_split (hi : Residual M C A I) (hs : A ⊆ V) :
    null M C A + null M (C ∪ I) (V \ A) = null M C V := by
  have he := spanning_union M (union_subset_union_right hi.sub) hi.eq (V \ A)
  rw [union_assoc C A,union_sdiff_of_subset hs] at he
  have ha := null_sum M C A
  have hb := null_sum M (C ∪ I) (V \ A)
  rw [he,← hi.ind,hi.eq] at hb
  have := card_sdiff_add_card_eq_card hs
  have := null_sum M C V
  omega

theorem Initial.left (ha : Initial w V A) (hx : x ∈ A) :
    V ∩ before w x = A ∩ before w x := by
  refine Subset.antisymm ?_ (inter_subset_inter ha.1 subset_rfl)
  intro y hy
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  exact mem_inter.mpr ⟨ha.2 x hx y hy hb,hb⟩

theorem Initial.right (ha : Initial w V A) (hx : x ∈ V \ A) :
    V ∩ before w x = A ∪ ((V \ A) ∩ before w x) := by
  have hb : A ⊆ before w x := by
    intro y hy
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    have hne : x ≠ y := by rintro rfl; contradiction
    have hout : x ∉ before w y := fun hh => hn (ha.2 y hy x hx' hh)
    simp only [mem_before] at *
    grind
  ext y
  have hv : y ∈ A → y ∈ V := @ha.1 y
  have hh : y ∈ A → y ∈ before w x := @hb y
  simp only [mem_inter,mem_union,mem_sdiff]
  tauto

theorem ordered_split (ha : Initial w V A) (hi : Residual M C A I) :
    ordered M C A w ∪ ordered M (C ∪ I) (V \ A) w = ordered M C V w := by
  ext x
  by_cases hx : x ∈ A
  · simp [hx,ha.1 hx,ha.left hx]
  by_cases hv : x ∈ V
  · let B := (V \ A) ∩ before w x
    have he := spanning_union M (union_subset_union_right hi.sub) hi.eq B
    have he' := spanning_union M (union_subset_union_right hi.sub) hi.eq (insert x B)
    rw [union_insert,union_insert] at he'
    simp only [mem_union,mem_ordered,hx,mem_sdiff,hv,not_false_eq_true,true_and,false_and,false_or,
      ha.right (mem_sdiff.mpr ⟨hv,hx⟩),← union_assoc,Jump,he,he',B]
  · simp [hx,hv]

end BatchMI.Efficient
