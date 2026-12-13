import Phase

/-! Combine phases until a basis is available. The invariant permits
both contraction and deletion. Every 128q² phases halve the live set. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {M : Rank α}
    {C U C' U' C'' U'' : Finset α} {q m R : ℕ}

structure Advances (M : Rank α) (C U C' U' : Finset α) : Prop where
  keep : C ⊆ C'
  added : C' ⊆ C ∪ U
  live : U' ⊆ U
  ind : M.Indep C'
  eq : M.r (C' ∪ U') = M.r (C ∪ U)

theorem Advances.trans (h : Advances M C U C' U') (h' : Advances M C' U' C'' U'') :
    Advances M C U C'' U'' :=
  ⟨h.keep.trans h'.keep,
    h'.added.trans (union_subset h.added (h.live.trans subset_union_right)),
    h'.live.trans h.live,h'.ind,h'.eq.trans h.eq⟩

theorem Advances.refl (h : M.Indep C) (U : Finset α) : Advances M C U C U :=
  ⟨subset_rfl,subset_union_left,subset_rfl,h,rfl⟩

def periods (q : ℕ) := 128*q^2

def next (C U : Finset α) : Action α → Finset α × Finset α
  | .inl I => (C ∪ I,U \ I)
  | .inr D => (C,U \ D)

def Improved (q : ℕ) (M : Rank α) (C U : Finset α) (z : Finset α × Finset α) :=
  Advances M C U z.1 z.2 ∧ z.2.card + periods q * z.2.card ≤ periods q * U.card

theorem drop_enough {A : Finset α} (ha : A ⊆ U) (h : U.card ≤ periods q * A.card) :
    (U \ A).card + periods q * (U \ A).card ≤ periods q * U.card := by
  have hsub := card_le_card (sdiff_subset (s := U) (t := A))
  rw [← card_sdiff_add_card_eq_card ha,Nat.mul_add]
  omega

variable [NeZero q]

theorem improve (hc : M.Indep C) (y : Action α) (hy : Phase q U.card M C U y) :
    Improved q M C U (next C U y) := by
  rcases y with I|D
  · have hq : 4 ≤ periods q := by
      have hp : 0 < q^2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _
      unfold periods
      omega
    refine ⟨⟨subset_union_left,union_subset_union_right hy.1,sdiff_subset,hy.2.1,?_⟩,
      drop_enough hy.1 (hy.2.2.trans (Nat.mul_le_mul_right _ hq))⟩
    change M.r (C ∪ I ∪ (U \ I)) = _
    rw [union_assoc,union_sdiff_of_subset hy.1]
  · refine ⟨⟨subset_rfl,subset_union_left,sdiff_subset,hc,hy.1.2⟩,
      drop_enough hy.1.1 ?_⟩
    have h := hy.2
    unfold periods
    omega

variable [Fintype α] [NeZero m] {K : World α → Prop}

def Interval (k q : ℕ) (M : Rank α) (C U : Finset α) (z : Finset α × Finset α) :=
  Advances M C U z.1 z.2 ∧ k*z.2.card + periods q * z.2.card ≤ periods q * U.card

theorem interval (b : Budget α q R) (i : Bool) (C U : Finset α) (k : ℕ)
    (hc : ∀ x, K x → (x i).M.Indep C) (hu : ∀ x, K x → U.card ≤ m^3) :
    Run q m R (len m * k) (fun x => Interval k q (x i).M C U) K := by
  induction k generalizing K C U with
  | zero =>
    apply Run.done (C,U)
    exact fun x hx => ⟨Advances.refl (hc x hx) _,by simp⟩
  | succ k ih =>
    have one : Run q m R (len m) (fun x => Improved q (x i).M C U) K :=
      (phase b i C U hc hu).map (next C U) (fun x hx y hy => improve (hc x hx) y hy)
    rw [Nat.mul_succ]
    apply one.bind
    rintro ⟨C',U'⟩
    let L (x : World α) := K x ∧ Improved q (x i).M C U (C',U')
    have small (x : World α) (hx : L x) : U'.card ≤ m^3 :=
      (card_le_card hx.2.1.live).trans (hu x hx.1)
    apply (ih (K := L) C' U' (fun _ hx => hx.2.1.ind) small).map id
    intro x hx z hz
    refine ⟨hx.2.1.trans hz.1,?_⟩
    change (k+1)*z.2.card + periods q * z.2.card ≤ periods q * U.card
    rw [Nat.succ_mul]
    have hsub : z.2.card ≤ U'.card := card_le_card hz.1.live
    have h1 : U'.card + periods q * U'.card ≤ periods q * U.card := hx.2.2
    have h2 := hz.2
    omega

def halfDepth (q m : ℕ) := len m * periods q

theorem half (b : Budget α q R) (i : Bool) (C U : Finset α)
    (hc : ∀ x, K x → (x i).M.Indep C) (hu : ∀ x, K x → U.card ≤ m^3) :
    Run q m R (halfDepth q m) (fun x (z : Finset α × Finset α) =>
      Advances (x i).M C U z.1 z.2 ∧ 2*z.2.card ≤ U.card) K := by
  apply (interval b i C U (periods q) hc hu).map id
  intro x _ z hz
  refine ⟨hz.1,?_⟩
  have hp : 0 < periods q := Nat.mul_pos (by decide : 0 < 128) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _)
  apply le_of_mul_le_mul_left _ hp
  rw [two_mul,Nat.mul_add]
  exact hz.2

end BatchMI.Finite
#print axioms BatchMI.Finite.half

