import Partners
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! # A common two-coloring for two matchings

Complete both involutions on a second copy of the labels.
In a union of perfect matchings, alternating walks of even length
cannot connect the two ends of a matched edge. The cycles of the
product permutation therefore come in disjoint pairs.
-/
noncomputable section
namespace BatchMI.Smooth.Partner
open Equiv.Perm
open scoped Classical
variable {α : Type*} (f g : Partner α)

def proper (c : α → Prop) := ∀ i, f.mate i ≠ i → (c (f.mate i) ↔ ¬ c i)

def lift : Partner (α × Bool) where
  mate x := (f.mate x.1,if f.mate x.1 = x.1 then !x.2 else x.2)
  twice := by
    rintro ⟨i,b⟩
    by_cases h : f.mate i = i
    · simp [h]
    simp [f.inv,h,Ne.symm h]

theorem lift_moves (x : α × Bool) : f.lift.mate x ≠ x := by
  rcases x with ⟨i,b⟩
  by_cases h : f.mate i = i
  · cases b <;> simp [lift,h]
  simp [lift,h]

theorem no_power (hf : ∀ i, f.mate i ≠ i) (hg : ∀ i, g.mate i ≠ i)
    (n : ℕ) (i : α) : ((f.perm*g.perm)^n) i ≠ f.mate i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simpa using Ne.symm (hf i)
  | one =>
      rw [pow_one]
      exact f.twice.injective.ne (hg i)
  | more n ih _ =>
      let p := f.perm*g.perm
      intro he
      rw [pow_succ',mul_apply] at he
      have ha : g.mate ((p^(n+1)) i) = i := f.twice.injective he
      apply ih (p i)
      change (p^n) (p i) = f.mate (f.mate (g.mate i))
      rw [← mul_apply,← pow_succ, f.inv,← congrArg g.mate ha, g.inv]

variable [Fintype α]
theorem perfect (hf : ∀ i, f.mate i ≠ i) (hg : ∀ i, g.mate i ≠ i) :
    ∃ c : α → Prop, f.proper c ∧ g.proper c := by
  let p := f.perm*g.perm
  let s := SameCycle.setoid p
  let t := Quotient.mk s
  let := Fintype.ofFinite (Quotient s)
  let u := Fintype.equivFin (Quotient s)
  have hd (i) : u (t i) ≠ u (t (f.mate i)) := by
    intro he
    have he' : p.SameCycle i (f.mate i) := Quotient.exact (u.injective he)
    obtain ⟨n,_,_,hn⟩ := SameCycle.exists_pow_eq p he'
    exact f.no_power g hf hg n i hn
  have hp (i) : t (p i) = t i :=
    Quotient.sound (SameCycle.refl p i).apply_left
  refine ⟨fun i => u (t i) < u (t (f.mate i)),?_,?_⟩
  · intro i _
    simp only [f.inv, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hd i).symm⟩
  intro i _
  have he : t (g.mate i) = t (f.mate i) := by
    rw [← hp (g.mate i)]
    change t (f.mate (g.mate (g.mate i))) = _
    rw [g.inv]
  change u (t (g.mate i)) < u (t (p i)) ↔ _
  rw [he,hp,not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hd i).symm⟩

theorem two_color : ∃ c : α → Prop, f.proper c ∧ g.proper c := by
  obtain ⟨c,h,k⟩ := f.lift.perfect g.lift f.lift_moves g.lift_moves
  have hr (m : Partner α) (hm : m.lift.proper c) :
      m.proper (fun i => c (i,false)) := by
    intro i hi
    simpa [lift,hi] using hm (i,false) (m.lift_moves _)
  exact ⟨_,hr _ h,hr _ k⟩

end BatchMI.Smooth.Partner
#print axioms BatchMI.Smooth.Partner.two_color

