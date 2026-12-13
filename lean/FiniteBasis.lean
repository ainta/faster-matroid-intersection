import Shrink

/-! An explicit randomized finite-seed basis routine with ordinary
independence queries. No algorithmic premise is needed here. -/
noncomputable section
namespace BatchMI
open Finset
open scoped Classical

theorem Access.Trial.totalize {Ω Q A β : Type*} [Nonempty β] {O : Access Ω Q A}
    {R s a p d D : ℕ} {K : Ω → Prop} {P : Ω → β → Prop}
    (h : O.Trial R s a p d P K) (hl : ∀ x q, O.legal x q)
    (hp : 0 < R) (hd : a*D ≤ R) :
    ∃ out : Fin s → Ω → β, (∀ i, O.Solves p (fun x y => y = out i x) d K) ∧
      ∀ x, K x → ∑ i, penalty D (P x (out i x)) ≤ s := by
  obtain ⟨G,hg,ht⟩ := h
  choose f hf hs using fun i => ((ht i).extend hl).functional
  refine ⟨f,fun i => (hs i).restrict (fun _ _ => trivial),?_⟩
  intro x hx
  have cost (i : Fin s) : R * penalty D (P x (f i x)) ≤ D * penalty R (G i x) := by
    by_cases hi : G i x
    · simp [hf i x trivial ⟨hx,hi⟩]
    · rw [penalty_no hi]
      by_cases ho : P x (f i x)
      · simp [ho]
      · rw [penalty_no ho,Nat.mul_comm]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ D * ∑ i, penalty R (G i x) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun i _ => cost i)
    _ ≤ D * (a*s) := Nat.mul_le_mul_left _ (hg x hx)
    _ = (a*D)*s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd

namespace Finite

variable {α : Type*} [LinearOrder α] [Fintype α] {q m R : ℕ} [NeZero q] [NeZero m]
    {K : World α → Prop}

theorem halve_many (b : Budget α q R) (i : Bool) (C U : Finset α) (k : ℕ)
    (hc : ∀ x, K x → (x i).M.Indep C) (hu : ∀ x, K x → U.card ≤ m^3)
    (ht : ∀ x, K x → U.card < 2^k) :
    Run q m R (halfDepth q m * k) (fun x A => Advances (x i).M C U A ∅) K := by
  induction k generalizing C U K with
  | zero =>
    apply Run.done C
    intro x hx
    have he : U = ∅ := by simpa using ht x hx
    rw [he]
    exact Advances.refl (hc x hx) _
  | succ k ih =>
    rw [Nat.mul_succ]
    apply (half b i C U hc hu).bind
    rintro ⟨C',U'⟩
    let L (x : World α) := K x ∧ Advances (x i).M C U C' U' ∧ 2*U'.card ≤ U.card
    have hs (x : World α) (hx : L x) : U'.card < 2^k := by
      have h := ht x hx.1
      rw [pow_succ'] at h
      exact lt_of_mul_lt_mul_left (hx.2.2.trans_lt h) (by decide : 0 ≤ 2)
    have hu' (x : World α) (hx : L x) : U'.card ≤ m^3 :=
      (card_le_card hx.2.1.live).trans (hu x hx.1)
    apply (ih (K := L) C' U' (fun _ hx => hx.2.1.ind) hu' hs).map id
    exact fun _ hx _ ha => hx.2.1.trans ha

def basisDepth (q m : ℕ) := halfDepth q m * q
def basisSeeds (α : Type*) [LinearOrder α] [Fintype α] (q m R : ℕ) :=
  (seeds α q m R)^(basisDepth q m)

theorem trial_basis (b : Budget α q R) (i : Bool) (C U : Finset α)
    (hc : ∀ x, K x → (x i).M.Indep C) (hu : ∀ x, K x → U.card ≤ m^3) :
    Run q m R (basisDepth q m) (fun x => Residual (x i).M C U) K := by
  have ht : U.card < 2^q := by
    have h1 : R ≤ R^10 := Nat.le_self_pow (by decide) _
    exact (U.card_le_univ.trans b.ground).trans_lt (h1.trans_lt
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt b.volume))
  apply (halve_many b i C U q hc hu (fun _ _ => ht)).map (fun A => A \ C)
  intro x _ A hA
  have he : C ∪ (A \ C) = A := union_sdiff_of_subset hA.keep
  constructor
  · intro e he'
    exact (mem_union.mp (hA.added (mem_sdiff.mp he').1)).resolve_left (mem_sdiff.mp he').2
  · rw [he]
    exact hA.ind
  · rw [he]
    simpa using hA.eq

theorem basis_routine {k D : ℕ} (b : Budget α q R) (hk : 2*k ≤ m^3)
    (hd : 4 * basisDepth q m * D ≤ R) :
    BasisRoutine α k D (basisSeeds α q m R)
      (queryWidth (Fintype.card α) m R) (basisDepth q m) := by
  rintro ⟨i,C,U⟩
  let K := fun x => (basisAccess α k).legal x (i,C,U)
  have trial := trial_basis (m := m) (K := K) b i C U
    (fun _ h => h.1) (fun _ h => h.2.2.trans hk)
  exact Access.Trial.totalize trial (fun _ _ => trivial)
    (lt_of_lt_of_le (by decide) b.floor) hd

end Finite
end BatchMI
#print axioms BatchMI.Finite.basis_routine

