import Progress

/-! Translate a finite uniform experiment into a randomized parallel
decision tree. Count the queries of one extraction explicitly. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

theorem trial_of_prob {S Ω Q A β : Type*} [Fintype S] [Nonempty S]
    {O : Access Ω Q A} {K : Ω → Prop} {T : Ω → β → Prop} {D err p d : ℕ}
    (hd : 0 < D) (G : S → Ω → Prop)
    (hg : ∀ x, K x → pr (fun z => ¬G z x) ≤ (err:ℝ)/D)
    (ht : ∀ z, O.Solves p T d (fun x => K x ∧ G z x)) :
    O.Trial D (Fintype.card S) err p d T K := by
  let e := (Fintype.equivFin S).symm
  refine ⟨fun i => G (e i),?_,fun i => ht (e i)⟩
  intro x hx
  have small := hg x hx
  rw [pr_def,div_le_div_iff₀ (by positivity) (by positivity)] at small
  rw [e.sum_comp (fun z => penalty D (G z x))]
  have eq (z : S) : penalty D (G z x) = if ¬G z x then D else 0 := by
    by_cases h : G z x <;> simp [h,penalty]
  simp only [eq,← sum_filter,sum_const,smul_eq_mul]
  norm_cast at small
  convert small using 4

variable {α : Type*} [LinearOrder α] [Fintype α] {q m R : ℕ} [NeZero q]

def pool (z : Samples α q m R) : Finset (Toss α q m) :=
  (univ.image z.1) ∪ (univ.image fun p : Fin (R^6) × Fin (R^13) =>
    fixRow (z.2 p.1).1 (z.2 p.1).2.1 ((z.2 p.1).2.2 p.2))

def questions (C V : Finset α) (r : Toss α q m) : Finset (Finset α) :=
  insert (C ∪ arrives (64*m) V r)
    (univ.image fun p : Bool × α × Cut α m =>
      let X := testSet C V p.2.1 r p.2.2
      if p.1 then insert p.2.1 X else X)

def tests (i : Bool) (C V : Finset α) (z : Samples α q m R) : Finset (IQuery α) :=
  ((pool z).biUnion (questions C V)).image (fun X => (i,X))

def queryWidth (n m R : ℕ) :=
  (R^4+R^6*R^13) * (2*(n*((64*m+1)*n))+1)

theorem tests_card (i : Bool) (C V : Finset α) (z : Samples α q m R) :
    (tests i C V z).card ≤ queryWidth (Fintype.card α) m R := by
  have h : (pool z).card ≤ R^4+R^6*R^13 := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp
  apply card_image_le.trans
  apply (card_biUnion_le_card_mul (pool z) (questions C V)
    (2*(Fintype.card α*((64*m+1)*Fintype.card α))+1) _).trans
  · exact Nat.mul_le_mul_right _ h
  · intro r _
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    simp [Cut]

variable {a x : World α} {i : Bool} {C V : Finset α} {z : Samples α q m R}

def sameTests (i : Bool) (C V : Finset α) (z : Samples α q m R)
    (a x : World α) :=
  ∀ p ∈ tests i C V z, (independenceAccess α).reply x p = (independenceAccess α).reply a p

theorem answers {r : Toss α q m} (hs : sameTests i C V z a x)
    (hr : r ∈ pool z) {T : Finset α} (ht : T ∈ questions C V r) :
    (x i).M.Indep T = (a i).M.Indep T := by
  exact hs (i,T) (mem_image.mpr ⟨T,mem_biUnion.mpr ⟨r,hr,ht⟩,rfl⟩)

theorem same_large (hs : sameTests i C V z a x) (j : Fin (R^4)) :
    large (x i).M C V (z.1 j) ↔ large (a i).M C V (z.1 j) := by
  have hr : z.1 j ∈ pool z := mem_union_left _ (mem_image_of_mem z.1 (mem_univ j))
  have he := answers hs hr (T := C ∪ arrives (64*m) V (z.1 j)) (mem_insert_self _ _)
  unfold large
  rw [he]

theorem same_sees (hs : sameTests i C V z a x) {r : Toss α q m} (hr : r ∈ pool z)
    (e : α) : sees (x i).M C V e r ↔ sees (a i).M C V e r := by
  apply exists_congr
  intro t
  have h1 := answers hs hr (T := testSet C V e r t)
    (mem_insert_of_mem (mem_image.mpr ⟨(false,e,t),mem_univ _,rfl⟩))
  have h2 := answers hs hr (T := insert e (testSet C V e r t))
    (mem_insert_of_mem (mem_image.mpr ⟨(true,e,t),mem_univ _,rfl⟩))
  rw [h1,h2]

theorem same_group (hs : sameTests i C V z a x) :
    group (x i).M C V z.1 = group (a i).M C V z.1 := by
  apply filter_congr
  intro e _
  apply exists_congr
  intro j
  exact same_sees hs (mem_union_left _ (mem_image_of_mem z.1 (mem_univ j))) e

theorem same_deleted (hs : sameTests i C V z a x) (G : Finset α) (t : Fin (R^6)) :
    deletions (x i).M C V G (z.2 t) = deletions (a i).M C V G (z.2 t) := by
  apply filter_congr
  intro e _
  apply and_congr_right'
  apply exists_congr
  intro j
  exact same_sees hs (mem_union_right _ (mem_image.mpr ⟨(t,j),mem_univ _,rfl⟩)) e

end BatchMI.Finite


namespace BatchMI.Finite
open Finset
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {q m R : ℕ} [NeZero q] [NeZero m]

abbrev Choice (α : Type*) := Finset α ⊕ (Finset α × Finset α)

def StepOK (q m : ℕ) [NeZero q] [NeZero m] (M : Rank α) (C V : Finset α) :
    Choice α → Prop
  | .inl I => I ⊆ V ∧ M.Indep (C ∪ I) ∧ V.card ≤ 2 * I.card
  | .inr (G,D) => G ⊆ V ∧ D ⊆ G ∧ Safe M C V D ∧ enough q G D ∧
    fuel q m (bad M C) (V \ G) < fuel q m (bad M C) V

def seeds (α : Type*) [LinearOrder α] [Fintype α] (q m R : ℕ) := Fintype.card (Samples α q m R)

theorem seeds_pos (α : Type*) [LinearOrder α] [Fintype α] (q m R : ℕ) [NeZero q] [NeZero m] :
    0 < seeds α q m R := Fintype.card_pos

theorem extraction {K : World α → Prop} (b : Budget α q R) (i : Bool)
    (C V : Finset α) (hc : ∀ x, K x → (x i).M.Indep C) :
    (independenceAccess α).Trial R (seeds α q m R) 4
      (queryWidth (Fintype.card α) m R) 1 (fun x => StepOK q m (x i).M C V) K := by
  unfold seeds
  refine trial_of_prob (O := independenceAccess α) (K := K) (err := 4) (d := 1)
    (T := fun x => StepOK q m (x i).M C V)
    (lt_of_lt_of_le (by decide : 0 < 64) b.floor)
    (fun (z : Samples α q m R) x => Ready (x i).M C V z) ?_ ?_
  · intro x hx
    simpa using ready_prob (m := m) (hc x hx) b V
  intro z
  refine ⟨tests i C V z,tests_card i C V z,fun _ _ _ _ => trivial,?_⟩
  intro a ha
  by_cases hl : ∃ j, large (a i).M C V (z.1 j)
  · obtain ⟨j,hj⟩ := hl
    refine ⟨.inl (arrives (64*m) V (z.1 j)),?_⟩
    intro x hx
    have h := (same_large (a := a) (x := x) (z := z) hx.2 j).mpr hj
    refine ⟨?_,h.2,h.1⟩
    intro e he
    simp only [arrives,sample,mem_filter] at he
    exact he.1
  · obtain ⟨_,t,ht⟩ := ha.2.resolve_left hl
    let G := group (a i).M C V z.1
    let D := deletions (a i).M C V G (z.2 t)
    refine ⟨.inr (G,D),?_⟩
    intro x hx
    have hs : sameTests i C V z a x := hx.2
    have no : ¬∃ j, large (x i).M C V (z.1 j) := by
      rintro ⟨j,hj⟩
      exact hl ⟨j,(same_large hs j).mp hj⟩
    have hcap := (hx.1.2.resolve_left no).1
    rw [same_group hs] at hcap
    have safe : Safe (x i).M C V D := by
      unfold D
      rw [← same_deleted hs G t]
      exact delete_safe _ _ hcap.sub _
    exact ⟨hcap.sub,delete_sub _,safe,ht,
      fuel_step (bad_empty (hc x hx.1.1)) (bad_mono _ _) hcap⟩

end BatchMI.Finite
#print axioms BatchMI.Finite.extraction

