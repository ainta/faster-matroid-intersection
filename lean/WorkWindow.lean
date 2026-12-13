import WorkGreedy

/-!
# The first dependence on the finite arrival grid

Stop at the longest independent prefix of the elements arriving by the final
tick. If a next element exists, adjoining it gives the first dependent prefix.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V W X : Finset α}
  {q m L : ℕ} [NeZero q] {r : Toss α q m} {K : Rank α → Prop}

def pool (V : Finset α) (r : Toss α q m) := arrives (64*m) V r

omit [LinearOrder α] [Fintype α] in
@[simp] theorem mem_pool {x : α} : x ∈ pool V r ↔ x ∈ V ∧ tick (r x) ≤ 64*m := by
  simp [pool,arrives,sample]

omit [LinearOrder α] [Fintype α] in
theorem pool_sub (V : Finset α) (r : Toss α q m) : pool V r ⊆ V :=
  fun _ hx => (mem_pool.mp hx).1

theorem earlier_initial {j : ℕ} (hj : j ≤ 64*m) :
    Initial (key r) (pool V r) (arrives j V r) := by
  unfold Initial
  simp only [mem_pool,arrives,sample,mem_filter,mem_before,key,Int.ofNat_lt,Int.ofNat_inj]
  constructor
  · intro x hx
    simp only [mem_pool,mem_filter] at *
    exact ⟨hx.1,hx.2.trans hj⟩
  · intro y hy x hx hh
    exact ⟨hx.1,by omega⟩

theorem cut_initial (t : Cut α m) : Initial (key r) (pool V r) (prefixAt V r t) := by
  have ht := t.1.isLt
  constructor
  · intro x hx
    simp only [mem_pool,prefixAt,mem_filter] at *
    exact ⟨hx.1,by omega⟩
  · intro y hy x hx hb
    simp only [mem_pool,prefixAt,mem_filter,mem_before,key,Int.ofNat_lt,Int.ofNat_inj] at *
    refine ⟨hx.1,?_⟩
    grind

theorem initial_cut (h : Initial (key r) (pool V r) W) (hne : W.Nonempty) :
    ∃ t : Cut α m, W = prefixAt V r t := by
  obtain ⟨e,he,hmax⟩ := last_item (key r) hne
  have hv := mem_pool.mp (h.1 he)
  let t : Cut α m := (⟨tick (r e),by omega⟩,e)
  refine ⟨t,?_⟩
  ext y
  simp only [prefixAt,mem_filter,t]
  constructor
  · intro hy
    refine ⟨(mem_pool.mp (h.1 hy)).1,?_⟩
    rcases hmax y hy with rfl|hb
    · simp
    · simp only [mem_before,key,Int.ofNat_lt,Int.ofNat_inj] at hb
      exact hb.imp_right fun ht => ⟨ht.1,ht.2.le⟩
  · rintro ⟨hy,hb⟩
    by_cases heq : y = e
    · rwa [heq]
    · apply h.2 e he y (mem_pool.mpr ⟨hy,by omega⟩)
      simp only [mem_before,key,Int.ofNat_lt,Int.ofNat_inj]
      exact hb.imp_right fun ht => ⟨ht.1,lt_of_le_of_ne ht.2 heq⟩

def cutoff (M : Rank α) (C V : Finset α) (r : Toss α q m) := stop M C (pool V r) (key r)
def front (M : Rank α) (C V : Finset α) (r : Toss α q m) :=
  take (key r) (pool V r) (cutoff M C V r)
def window (M : Rank α) (C V : Finset α) (r : Toss α q m) :=
  take (key r) (pool V r) (cutoff M C V r + 1)

theorem front_ind (hc : M.Indep C) : M.Indep (C ∪ front M C V r) := stop_ind hc

theorem front_sub : front M C V r ⊆ V := (take_sub _ _ _).trans (pool_sub V r)

theorem window_sub : window M C V r ⊆ V := (take_sub _ _ _).trans (pool_sub V r)

theorem learn_cutoff (hc : ∀ M, K M → M.Indep C) (hv : V.card < 2^L) (r : Toss α q m) :
    Learns K (fun M => cutoff M C V r) (fun _ => L) (fun _ => L) :=
  learn_stop _ ((card_le_card (pool_sub V r)).trans_lt hv) hc

theorem learn_front (hc : ∀ M, K M → M.Indep C) (hv : V.card < 2^L) (r : Toss α q m) :
    Learns K (fun M => front M C V r) (fun _ => L) (fun _ => L) :=
  (learn_cutoff hc hv r).map (take (key r) (pool V r)) (by rintro _ _ _ rfl; rfl)

theorem before_stop (hi : Initial (key r) (pool V r) X) (hx : M.Indep (C ∪ X)) :
    X ⊆ front M C V r := by
  have hl := card_le_card hi.1
  have he : take (key r) (pool V r) X.card ⊆ X :=
    (take_initial _ _ _).compare hi (by simp)
  have hh : X.card ≤ cutoff M C V r := le_stop hl (hx.subset (union_subset_union_right he))
  exact hi.compare (take_initial _ _ _) (by rw [front,card_take]; omega)

theorem reaches (hc : M.Indep C) (hi : Initial (key r) (pool V r) X)
    (hx : bad M C X) :
    cutoff M C V r < (pool V r).card ∧ window M C V r ⊆ X := by
  have hd := bad_mono M C hi.1 hx
  have hl : cutoff M C V r < (pool V r).card := stop_lt hc hd
  have hsmall : cutoff M C V r < X.card := by
    by_contra! he
    exact hx ((front_ind (V := V) (r := r) hc).subset
      (union_subset_union_right (hi.compare (take_initial _ _ _) (by rw [front,card_take]; omega))))
  exact ⟨hl,(take_initial _ _ _).compare hi (by rw [card_take]; omega)⟩

theorem window_bad (h : cutoff M C V r < (pool V r).card) : bad M C (window M C V r) :=
  stop_next h

theorem window_one (hc : M.Indep C) (h : cutoff M C V r < (pool V r).card) :
    ∃ e ∈ window M C V r, M.Indep ((C ∪ window M C V r).erase e) := by
  obtain ⟨x,_,_,he⟩ := take_succ (key r) h
  change window M C V r = insert x (front M C V r) at he
  rw [he]
  refine ⟨x,mem_insert_self _ _,(front_ind (r := r) (V := V) hc).subset ?_⟩
  rw [union_insert]
  exact erase_insert_subset _ _

theorem front_avoids (M : Rank α) (C V : Finset α) (i : Fin q) (D : Mask α q)
    (r : Toss α q m) {x : α} (hx : x ∈ front M C V (fixRow i D r)) : D x ≠ 0 := by
  have ht := (mem_pool.mp (take_sub _ _ _ hx)).2
  simpa [fixRow] using tick_live ht i

theorem front_spans {x : α} (i : Fin q) (D : Mask α q) (hd : D x = 0)
    (h : sees M C V x (fixRow i D r)) : ¬Jump M (C ∪ front M C V (fixRow i D r)) x := by
  obtain ⟨t,hi,hn⟩ := h
  have hout : x ∉ prefixAt V (fixRow i D r) t := fun hx => outside_row hx hd
  unfold testSet at hi hn
  rw [erase_eq_of_notMem hout] at hi hn
  intro hj
  exact hn ((hj.sub (union_subset_union_right (before_stop (cut_initial _) hi))).add hi)

end BatchMI.Efficient
