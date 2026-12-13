import WorkLocal

/-! Sequential greedy costs one query per element. It is used only at a
detected failure, so even the longest branch uses at most n extra queries. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Efficient.Tree
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {K : Rank α → Prop}
  {C V : Finset α}

theorem sequential (w : α → ℤ) (hc : ∀ M, K M → M.Indep C) (hd : Disjoint C V) :
    Learns K (fun M => ordered M C V w) (fun _ => V.card) (fun _ => V.card) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with he|he
    · exact .pure ∅ (by simp [he,ordered])
    obtain ⟨x,hx,hl⟩ := last_item w he
    let A := V.erase x
    have ha : Initial w V A := by
      refine ⟨erase_subset _ _,?_⟩
      intro y hy a hv hb
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      have h := prefix_before w x y ((hl y hy).resolve_left hn) hb
      exact mem_erase.mpr ⟨by rintro rfl; simp at h,hv⟩
    have hs : (V \ A).card ≤ 1 := by
      rw [card_sdiff_of_subset ha.1]
      have : A.card + 1 = V.card := card_erase_add_one hx
      omega
    have first := ih A (erase_ssubset hx) (hd.mono_right ha.1)
    rw [← card_erase_add_one hx]
    refine first.bind (e := fun _ => 1) (q := fun _ => 1) ?_
    intro I
    let D (M : Rank α) := K M ∧ I = ordered M C A w
    have hr (M) (hM : D M) : Residual M C A I :=
      hM.2.symm ▸ ordered_basis (hc M hM.1)
    by_cases h : ∃ M, D M
    · obtain ⟨M,hM⟩ := h
      apply (single_order (K := D) w (right_sep hd (hr M hM).sub) (fun _ hx => (hr _ hx).ind)
        hs).map (I ∪ ·)
      rintro M hx _ rfl
      have he := ordered_split ha (hr M hx)
      exact (congrArg (· ∪ ordered M (C ∪ I) (V \ A) w) hx.2).trans he
    · exact .pure ∅ fun M hx => (h ⟨M,hx⟩).elim

theorem ordered_ground (M : Rank α) (w : α → ℤ) : ordered M ∅ univ w = greedy M w := by
  ext x
  simp [Jump]

theorem fallback (w : α → ℤ) :
    ∃ t : Tree α (Finset α), Fits t (Fintype.card α) (Fintype.card α) ∧
      ∀ M, (run (bits M) t).out = greedy M w := by
  have hc (M : Rank α) (_ : True) : M.Indep ∅ := by simp [Rank.Indep,M.zero]
  obtain ⟨t,ht⟩ := sequential (V := univ) w hc (by simp)
  simp only [card_univ,ordered_ground] at ht
  let n := Fintype.card α
  let f (b : Option (Finset α)) := b.getD ∅
  refine ⟨Tree.map f (clip t n n),?_,?_⟩
  · simpa only [Tree.map,Nat.add_zero,n] using fits_bind (e := 0) (q := 0)
      (Tree.leaf ∘ f) (clip t n n) (fits_clip _ _ _) (fun _ => trivial)
  · intro M
    obtain ⟨he,hd,hp⟩ := ht M trivial
    rw [run_map]
    change f (run (bits M) (clip t n n)).out = _
    rw [clip_out,if_pos ⟨hd,hp⟩,he]
    rfl

end BatchMI.Efficient
#print axioms BatchMI.Efficient.fallback
