import Batch

/-!
# A shortest augmenting path suffices

This file uses only the finite matroid rank axioms of Batch.lean. The relation
Walk encodes a walk in the standard exchange graph. Its last parameter records
the toggles before the final outside vertex. The proofs below show that absence
of a walk to a sink certifies optimality, and that every shortest walk to a sink
gives an augmentation. No computation of the oracle calls is encoded.
-/

namespace BatchMI
open Finset
variable {α : Type*} [LinearOrder α]

def Jump (M : Rank α) (S : Finset α) (e : α) := M.r S < M.r (insert e S)

theorem Jump.sub {M : Rank α} {U V : Finset α} {e : α}
    (h : Jump M V e) (s : U ⊆ V) : Jump M U e := M.diminishing s h

theorem Jump.out {M : Rank α} {S : Finset α} {e : α} (h : Jump M S e) :
    e ∉ S := by
  intro he
  unfold Jump at h
  rw [insert_eq_of_mem he] at h
  exact (lt_irrefl _ h)

theorem Jump.add {M : Rank α} {S : Finset α} {e : α} (h : Jump M S e)
    (hi : M.Indep S) : M.Indep (insert e S) := by
  have he := h.out
  have hu := M.unit S e
  unfold Jump at h
  unfold Rank.Indep at *
  rw [card_insert_of_notMem he]
  omega

theorem Rank.Indep.jump_of_mem {M : Rank α} {S : Finset α} {e : α}
    (hs : M.Indep S) (he : e ∈ S) : Jump M (S.erase e) e := by
  have h1 := hs.subset (erase_subset e S)
  have h2 := card_lt_card (erase_ssubset he)
  unfold Jump
  rw [insert_erase he]
  unfold Rank.Indep at *
  omega

theorem flat_eq {M : Rank α} {S : Finset α} {e : α} (h : ¬Jump M S e) :
    M.r (insert e S) = M.r S :=
  le_antisymm (le_of_not_gt h) (M.mono (subset_insert _ _))

theorem flat_union {M : Rank α} {S T : Finset α}
    (h : ∀ e ∈ T, ¬Jump M S e) : M.r (S ∪ T) = M.r S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T _ ih =>
    rw [union_insert, ← ih (fun _ hx => h _ (mem_insert_of_mem hx))]
    exact flat_eq fun hj => h e (mem_insert_self _ _) (hj.sub subset_union_left)

theorem jump_spanned {M : Rank α} {S T : Finset α} {e : α}
    (hj : Jump M S e) (h : ∀ x ∈ T, ¬Jump M S x) : Jump M T e := by
  suffices hh : Jump M (S ∪ T) e from hh.sub subset_union_right
  unfold Jump
  rw [flat_union h]
  exact lt_of_lt_of_le hj (M.mono (insert_subset_insert _ subset_union_left))

/-- If e is spanned by S, the set of exchanges of e in S suffices to span e. -/
theorem span_support {M : Rank α} {S U : Finset α} {e : α}
    (hs : M.Indep S) (he : ¬Jump M S e) (hu : U ⊆ S)
    (h : ∀ x ∈ S, Jump M (S.erase x) e → x ∈ U) : ¬Jump M U e := by
  intro hj
  have haux : ∀ T : Finset α, U ⊆ T → T ⊆ S → M.Indep (insert e T) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hut hts
      by_cases htu : T ⊆ U
      · exact (hj.add (hs.subset hu)).subset (insert_subset_insert _ htu)
      obtain ⟨x,hx,hxu⟩ := not_subset.mp htu
      have hxs := hts hx
      have hn : ¬Jump M (S.erase x) e := fun j => hxu (h x hxs j)
      have hstep : Jump M (insert e (S.erase x)) x := by
        unfold Jump
        rw [flat_eq hn]
        have hh := hs.jump_of_mem hxs
        exact lt_of_lt_of_le hh (M.mono (insert_subset_insert _ (subset_insert _ _)))
      have hh : U ⊆ T.erase x := by
        intro a ha
        exact mem_erase.mpr ⟨fun eq => hxu (eq ▸ ha), hut ha⟩
      have hi := ih (T.erase x) (erase_ssubset hx) hh ((erase_subset x T).trans hts)
      have hsub : T.erase x ⊆ S.erase x := by
        intro a ha
        exact mem_erase.mpr ⟨(mem_erase.mp ha).1, hts (mem_erase.mp ha).2⟩
      have hz := (hstep.sub (insert_subset_insert e hsub)).add hi
      rwa [insert_comm,insert_erase hx] at hz
  by_cases hep : e ∈ S
  · exact hj.out (h e hep (hs.jump_of_mem hep))
  have hi := haux S hu (Subset.rfl)
  have hcard := card_insert_of_notMem hep
  have heq := flat_eq he
  unfold Rank.Indep at *
  omega

/-- A replacement using the original exchange data is still sound after
other exchanges, provided the supporting set U was retained. -/
theorem transplant {M : Rank α} {T U : Finset α} {x y : α}
    (ht : M.Indep T) (hx : x ∈ U) (hu : U ⊆ T)
    (hy : ¬Jump M U y) (hj : Jump M (U.erase x) y) :
    M.Indep (insert y (T.erase x)) := by
  have hxu := hu hx
  have hr : ¬Jump M (insert y (U.erase x)) x := by
    have hi := ht.subset hu
    have hi' := hj.add (hi.subset (erase_subset _ _))
    have hcard := card_insert_of_notMem hj.out
    have hc := card_erase_add_one hx
    unfold Jump
    rw [insert_comm, insert_erase hx, flat_eq hy]
    unfold Rank.Indep at *
    omega
  have hsub : insert y (U.erase x) ⊆ insert y (T.erase x) := by
    apply insert_subset_insert
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,hu (mem_erase.mp ha).2⟩
  have heq := flat_eq (show ¬Jump M (insert y (T.erase x)) x from fun h => hr (h.sub hsub))
  rw [insert_comm,insert_erase hxu] at heq
  have hm := M.mono (subset_insert y T)
  have hb := rank_le_card M (insert y (T.erase x))
  have hc := card_erase_add_one hxu
  have hu' : (insert y (T.erase x)).card ≤ (T.erase x).card+1 := card_insert_le _ _
  unfold Rank.Indep at *
  omega

/-- All tests in Walk concern the *original* set S. The variables z and y
are outside items and x is an inside item. The source and sink are implicit. -/
inductive Walk (M N : Rank α) (S : Finset α) : ℕ → α → Finset α → Prop where
  | start {y : α} : Jump M S y → Walk M N S 0 y S
  | step {d : ℕ} {z x y : α} {W : Finset α} :
      Walk M N S d z W → x ∈ S → y ∉ S →
      Jump N (S.erase x) z → Jump M (S.erase x) y →
      Walk M N S (d+1) y ((insert z W).erase x)

def Early (M N : Rank α) (S : Finset α) (d : ℕ) (z : α) :=
  ∃ i < d, ∃ W, Walk M N S i z W

def Used (M N : Rank α) (S : Finset α) (d : ℕ) (x : α) :=
  ∃ z, Early M N S d z ∧ Jump N (S.erase x) z

variable {M N : Rank α} {S W : Finset α} {d : ℕ} {y : α}

theorem Walk.out (hw : Walk M N S d y W) : y ∉ S := by
  cases hw with
  | start hy => exact hy.out
  | step _ _ h _ _ => exact h

theorem Walk.facts (hs : M.Indep S) (ht : N.Indep S)
    (hw : Walk M N S d y W) (short : ¬Early M N S d y) :
    W.card = S.card ∧ y ∉ W ∧ N.Indep W ∧ M.Indep (insert y W) ∧
    (∀ e ∈ W, e ∈ S ∨ Early M N S d e) ∧
    (∀ x ∈ S, x ∉ W → Used M N S d x) := by
  classical
  induction hw with
  | start h =>
    exact ⟨rfl,h.out,ht,h.add hs, fun _ hx => .inl hx,fun _ hx hn => (hn hx).elim⟩
  | @step d z x y W hw hx hy hz hj ih =>
    have hblock : ¬Used M N S d x := by
      rintro ⟨a,⟨i,hi,V,hv⟩,ha⟩
      exact short ⟨i+1,by omega,_,Walk.step hv hx hy ha hj⟩
    have hprev : ¬Early M N S d z := fun h => hblock ⟨z,h,hz⟩
    obtain ⟨hc,hzw,hn,hm,hwsub,hwused⟩ := ih hprev
    have hxw : x ∈ W := by
      by_contra h
      exact hblock (hwused x hx h)
    have hxz : x ∈ insert z W := mem_insert_of_mem hxw
    have hsz : M.r (insert y S) = M.r S := by
      apply flat_eq
      exact fun h => short ⟨0,by omega,S,Walk.start h⟩
    let U := S.filter (fun a => ¬Used M N S d a)
    have us : U ⊆ S := filter_subset _ _
    have xu : x ∈ U := mem_filter.mpr ⟨hx,hblock⟩
    have uw : U ⊆ W := by
      intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      by_contra h
      exact h2 (hwused a h1 h)
    have hu : ¬Jump M U y := by
      apply span_support hs (by unfold Jump; omega) us
      intro a ha j
      apply mem_filter.mpr
      refine ⟨ha,?_⟩
      rintro ⟨b,⟨i,hi,V,hv⟩,hb⟩
      exact short ⟨i+1,by omega,_,Walk.step hv ha hy hb j⟩
    have hsx : U.erase x ⊆ S.erase x := by
      intro a ha
      exact mem_erase.mpr ⟨(mem_erase.mp ha).1,us (mem_erase.mp ha).2⟩
    have hm' := transplant hm xu (uw.trans (subset_insert z W)) hu (hj.sub hsx)
    have hn' : N.Indep ((insert z W).erase x) := by
      have hspan : ∀ e ∈ W.erase x, ¬Jump N (S.erase x) e := by
        intro e he heJ
        obtain ⟨hne,hew⟩ := mem_erase.mp he
        rcases hwsub e hew with hes | hearly
        · exact heJ.out (mem_erase.mpr ⟨hne,hes⟩)
        · exact hblock ⟨e,hearly,heJ⟩
      have hz' := (jump_spanned hz hspan).add (hn.subset (erase_subset x W))
      have hne : x ≠ z := fun h => hw.out (h ▸ hx)
      rwa [erase_insert_of_ne hne.symm]
    have hsub : ∀ e ∈ (insert z W).erase x, e ∈ S ∨ Early M N S (d+1) e := by
      intro e he
      rcases mem_insert.mp (mem_erase.mp he).2 with h | h
      · subst e
        exact .inr ⟨d,by omega,W,hw⟩
      rcases hwsub e h with h | ⟨i,hi,V,hv⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,V,hv⟩
    refine ⟨?_,?_,hn',hm',hsub,?_⟩
    · have h1 := card_insert_of_notMem hzw
      have h2 := card_erase_add_one hxz
      omega
    · intro h
      exact short ((hsub y h).resolve_left hy)
    · intro a ha h
      by_cases heq : a = x
      · subst a
        exact ⟨z,⟨d,by omega,W,hw⟩,hz⟩
      have haw : a ∉ W := fun haw => h (mem_erase.mpr ⟨heq,mem_insert_of_mem haw⟩)
      obtain ⟨b,⟨i,hi,V,hv⟩,hb⟩ := hwused a ha haw
      exact ⟨b,⟨i,by omega,V,hv⟩,hb⟩

def ReachesSink (M N : Rank α) (S : Finset α) (d : ℕ) :=
  ∃ y W, Walk M N S d y W ∧ Jump N S y

/-- Every shortest path to a sink augments the original common set. -/
theorem shortest_augment (hs : M.Indep S) (ht : N.Indep S)
    (hw : Walk M N S d y W) (hy : Jump N S y)
    (short : ∀ i < d, ¬ReachesSink M N S i) :
    M.Indep (insert y W) ∧ N.Indep (insert y W) ∧ (insert y W).card = S.card+1 := by
  have h0 : ∀ e, Early M N S d e → ¬Jump N S e := by
    rintro e ⟨i,hi,V,hv⟩ j
    exact short i hi ⟨e,V,hv,j⟩
  obtain ⟨hc,hn,hi,hm,hwsub,_⟩ := hw.facts hs ht (fun h => h0 y h hy)
  refine ⟨hm,?_,by rw [card_insert_of_notMem hn,hc]⟩
  apply Jump.add _ hi
  apply jump_spanned hy
  intro e he j
  rcases hwsub e he with h | h
  · exact j.out h
  · exact h0 e h j

def Reach (M N : Rank α) (S : Finset α) (e : α) := ∃ i T, Walk M N S i e T

theorem span_card {U T : Finset α} (hi : M.Indep T)
    (h : ∀ e ∈ T, ¬Jump M U e) : T.card ≤ U.card := by
  have hm := M.mono (subset_union_right (s₁ := U) (s₂ := T))
  rw [flat_union h] at hm
  exact hi.symm.le.trans (hm.trans (rank_le_card M U))

/-- Reachability gives the two sets of a cover certifying optimality. -/
theorem no_path_optimal (hs : M.Indep S) (ht : N.Indep S)
    (no : ∀ i, ¬ReachesSink M N S i) {J : Finset α}
    (hj : M.Indep J) (hk : N.Indep J) : J.card ≤ S.card := by
  classical
  let D := S.filter fun x => ∃ z, Reach M N S z ∧ Jump N (S.erase x) z
  let L := J.filter fun e => e ∉ D ∧ ¬Reach M N S e
  have hd : D ⊆ S := filter_subset _ _
  have hl : L ⊆ J := filter_subset _ _
  have h1 : L.card ≤ (S \ D).card := by
    apply span_card (hj.subset hl)
    intro e he
    obtain ⟨_,hend,hner⟩ := mem_filter.mp he
    by_cases hes : e ∈ S
    · exact fun h => h.out (mem_sdiff.mpr ⟨hes,hend⟩)
    apply span_support hs (fun h => hner ⟨0,S,Walk.start h⟩) sdiff_subset
    intro x hx hjump
    apply mem_sdiff.mpr
    refine ⟨hx,?_⟩
    intro hxd
    obtain ⟨_,z,⟨i,V,hv⟩,hz⟩ := mem_filter.mp hxd
    exact hner ⟨i+1,_, Walk.step hv hx hes hz hjump⟩
  have h2 : (J \ L).card ≤ D.card := by
    apply span_card (hk.subset sdiff_subset)
    intro e he
    obtain ⟨hej,henl⟩ := mem_sdiff.mp he
    by_cases hed : e ∈ D
    · exact fun h => h.out hed
    have hr : Reach M N S e := by
      by_contra h
      exact henl (mem_filter.mpr ⟨hej,hed,h⟩)
    obtain ⟨i,V,hv⟩ := hr
    apply span_support ht (fun h => no i ⟨e,V,hv,h⟩) hd
    intro x hx hjump
    exact mem_filter.mpr ⟨hx,e,⟨i,V,hv⟩,hjump⟩
  have h3 := card_sdiff_add_card_eq_card hl
  have h4 := card_sdiff_add_card_eq_card hd
  omega

/-- The alternatives needed by the final phase. The second disjunct
specifies a walk that can be identified from the exchange graph alone. -/
theorem optimal_or_augment (hs : M.Indep S) (ht : N.Indep S) :
    (∀ J, M.Indep J → N.Indep J → J.card ≤ S.card) ∨
    ∃ d y W, Walk M N S d y W ∧ Jump N S y ∧
       (∀ i < d, ¬ReachesSink M N S i) ∧
       M.Indep (insert y W) ∧ N.Indep (insert y W) ∧ (insert y W).card = S.card+1 := by
  classical
  by_cases h : ∃ d, ReachesSink M N S d
  · right
    obtain ⟨a,T,hw,hj⟩ := Nat.find_spec h
    have hmin : ∀ i < Nat.find h, ¬ReachesSink M N S i :=
      fun _ hi => Nat.find_min h hi
    exact ⟨Nat.find h,a,T,hw,hj,hmin,shortest_augment hs ht hw hj hmin⟩
  · exact .inl fun _ hj hk => no_path_optimal hs ht (not_exists.mp h) hj hk

/-- A sequence of shortest augmentations ending at a failed graph search. -/
inductive Finish (M N : Rank α) : Finset α → ℕ → Finset α → Prop where
  | done {A} : (∀ i, ¬ReachesSink M N A i) → Finish M N A 0 A
  | more {A d e V t B} :
      Walk M N A d e V → Jump N A e → (∀ i < d, ¬ReachesSink M N A i) →
      Finish M N (insert e V) t B → Finish M N A (t+1) B

theorem finish_correct {T : Finset α} {t : ℕ}
    (hs : M.Indep S) (ht : N.Indep S) (hf : Finish M N S t T) :
    M.Indep T ∧ N.Indep T ∧ S.card + t = T.card ∧
      ∀ J, M.Indep J → N.Indep J → J.card ≤ T.card := by
  induction hf with
  | done h =>
    exact ⟨hs,ht,by omega,fun _ hj hk => no_path_optimal hs ht h hj hk⟩
  | more hw hj hmin _ ih =>
    obtain ⟨h1,h2,hc⟩ := shortest_augment hs ht hw hj hmin
    obtain ⟨h3,h4,he,hm⟩ := ih h1 h2
    exact ⟨h3,h4,by omega,hm⟩

variable [Fintype α]

theorem finish_exists (hs : M.Indep S) (ht : N.Indep S) :
    ∃ t T, Finish M N S t T := by
  classical
  suffices h : ∀ l : ℕ, ∀ A, M.Indep A → N.Indep A →
      Fintype.card α ≤ A.card + l → ∃ t T, Finish M N A t T from
    h (Fintype.card α) S hs ht (by omega)
  intro l
  induction l with
  | zero =>
    intro A ha hb h
    have hno : ¬∃ i, ReachesSink M N A i := by
      intro hex
      obtain ⟨e,V,hw,hj⟩ := Nat.find_spec hex
      have hh := (shortest_augment ha hb hw hj (fun _ hi => Nat.find_min hex hi)).2.2
      have := card_le_univ (insert e V)
      omega
    exact ⟨0,A,Finish.done (not_exists.mp hno)⟩
  | succ l ih =>
    intro A ha hb h
    by_cases hex : ∃ i, ReachesSink M N A i
    · obtain ⟨e,V,hw,hj⟩ := Nat.find_spec hex
      have hmin : ∀ i < Nat.find hex, ¬ReachesSink M N A i :=
        fun _ hi => Nat.find_min hex hi
      obtain ⟨h1,h2,hc⟩ := shortest_augment ha hb hw hj hmin
      obtain ⟨t,T,hf⟩ := ih _ h1 h2 (by omega)
      exact ⟨t+1,T,Finish.more hw hj hmin hf⟩
    · exact ⟨0,A,Finish.done (not_exists.mp hex)⟩

theorem auction_exists (M N : Rank α) {H k : ℕ} (hk : 0 < k) :
    ∃ t p, Run M N H k t p ∧ (active M N H p).card < k := by
  suffices h : ∀ l t p, Run M N H k t p → Fintype.card α * (2*H) ≤ t*k+l →
      ∃ s q, Run M N H k s q ∧ (active M N H q).card < k from
    h (Fintype.card α * (2*H)) 0 _ Run.start (by simp)
  intro l
  induction l with
  | zero =>
    intro t p hr ht
    refine ⟨t,p,hr,?_⟩
    by_contra! ha
    obtain ⟨X,_,_,hr'⟩ := can_step M N hr ha
    have hb := iterations M N hr'
    rw [Nat.add_mul,Nat.one_mul] at hb
    omega
  | succ l ih =>
    intro t p hr ht
    by_cases ha : (active M N H p).card < k
    · exact ⟨t,p,hr,ha⟩
    obtain ⟨X,_,_,hr'⟩ := can_step M N hr (le_of_not_gt ha)
    apply ih _ _ hr'
    rw [Nat.add_mul,Nat.one_mul]
    omega

def Execution (M N : Rank α) (m t u : ℕ) (T : Finset α) : Prop :=
  ∃ p, Run M N m (m^3) t p ∧ (active M N m p).card < m^3 ∧
       Finish M N (common M N p) u T

theorem execution_exists (M N : Rank α) {m : ℕ} (hm : 0 < m) :
    ∃ t u T, Execution M N m t u T := by
  obtain ⟨t,p,hr,ha⟩ := auction_exists M N (H := m) (pow_pos hm 3)
  obtain ⟨h1,h2⟩ := common_indep M N p
  obtain ⟨u,T,hf⟩ := finish_exists h1 h2
  exact ⟨t,u,T,p,hr,ha,hf⟩

/-- Exactness and the two operation counts for *every* completed execution.
This theorem counts auction updates and augmentations, not queries inside them. -/
theorem exact_and_counts {m t u : ℕ} {T : Finset α} (hm : 0 < m)
    (hn : Fintype.card α ≤ m^4) (h : Execution M N m t u T) :
    M.Indep T ∧ N.Indep T ∧ (∀ J, M.Indep J → N.Indep J → J.card ≤ T.card) ∧
    t ≤ 2*m^2 ∧ u ≤ 2*m^3 := by
  obtain ⟨p,hr,ha,hf⟩ := h
  obtain ⟨h1,h2⟩ := common_indep M N p
  obtain ⟨h3,h4,hc,hmax⟩ := finish_correct h1 h2 hf
  obtain ⟨ht,hu⟩ := fourth_power M N hm hn hr ha h3 h4
  exact ⟨h3,h4,hmax,ht,by omega⟩

end BatchMI

#print axioms BatchMI.shortest_augment
#print axioms BatchMI.no_path_optimal
#print axioms BatchMI.execution_exists
#print axioms BatchMI.exact_and_counts
