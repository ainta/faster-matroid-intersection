import PairFit

/-! # Encoding a matching as an involution

Singletons are fixed points. Replacing a symmetric subfamily of pairs
by singletons preserves the involution. A bound on the sum of the
two errors on each original pair can be summed without choosing a
representative.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

structure Partner (α : Type*) where
  mate : α → α
  twice : Function.Involutive mate

namespace Partner
variable {α : Type*} (m : Partner α)

theorem inv (i : α) : m.mate (m.mate i) = i := m.twice i

def perm : Equiv.Perm α := m.twice.toPerm m.mate

def prune (g : α → α → Prop) (h : ∀ i j, g i j → g j i) : Partner α where
  mate i := if g i (m.mate i) then m.mate i else i
  twice i := by
    by_cases hx : g i (m.mate i)
    · simp [hx,m.inv,h _ _ hx]
    simp [hx]

variable [Fintype α]
theorem total (w : α → ℝ) : ∑ i, w (m.mate i) = ∑ i, w i :=
  Equiv.sum_comp m.perm w

theorem add_partner (u w : α → ℝ)
    (h : ∀ i, u i + u (m.mate i) ≤ w i + w (m.mate i)) :
    ∑ i, u i ≤ ∑ i, w i := by
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,m.total,m.total] at hh
  linarith

end Partner
namespace Frame
variable {α : Type*} [Fintype α] (E : Frame α)

def chosenPartner (s : Bool) (i : α) := if h : ∃ j, E.pair s i j then h.choose else i

theorem found {s : Bool} {i j : α} (h : E.pair s i j) :
    E.chosenPartner s i = j := by
  have he : ∃ k, E.pair s i k := ⟨j,h⟩
  rw [chosenPartner,dif_pos he]
  exact E.pair_unique he.choose_spec h

def partner (s : Bool) : Partner α where
  mate := E.chosenPartner s
  twice i := by
    by_cases h : ∃ j, E.pair s i j
    · obtain ⟨j,hj⟩ := h
      rw [E.found hj,E.found (E.pair_sym hj)]
    simp [chosenPartner,h]

theorem mate_self (s : Bool) (i : α) :
    (E.partner s).mate i = i ↔ E.alone s i := by
  constructor
  · intro he h
    obtain ⟨j,hj⟩ := h
    exact hj.1 (he.symm.trans (E.found hj))
  intro h
  exact dif_neg h

theorem mate_pair {s : Bool} {i : α} (h : (E.partner s).mate i ≠ i) :
    E.pair s i ((E.partner s).mate i) := by
  obtain ⟨j,hj⟩ := not_not.mp (show ¬E.alone s i from mt (E.mate_self _ _).mpr h)
  change E.pair s i (E.chosenPartner s i)
  rw [E.found hj]
  exact hj

def local_cost (s : Bool) (A : Network α) (ν : α → ℝ) (i : α) :=
  ν i * flag (E.alone s i) + ∑ j, A.w i j * flag (i≠j ∧ ¬E.pair s i j)

theorem edge_total (s : Bool) (A : Network α) (ν : α → ℝ) :
    ∑ i, E.local_cost s A ν i = E.burden s A ν := by
  unfold local_cost
  rw [sum_add_distrib]
  rfl

theorem unmatched_le (s : Bool) (A : Network α) (ν : α → ℝ) {i : α}
    (h : E.alone s i) : ν i ≤ E.local_cost s A ν i := by
  rw [local_cost,flag_yes h,mul_one]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (A.pos _ _) (flag_nonneg _))

variable [LinearOrder α]
theorem paired_le (A : Network α) (ν : α → ℝ) {s : Bool} {i j : α}
    (h : E.pair s i j) : A.out {i,j} i = E.local_cost s A ν i := by
  have hn : ¬ E.alone s i := fun hu => hu ⟨j,h⟩
  rw [local_cost,flag_no hn,mul_zero,zero_add,Network.out,
    show univ \ ({i,j} : Finset α) = univ.filter (fun k => k ∉ ({i,j} : Finset α)) by
      ext; simp, sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases he : k = i
  · subst k; simp
  by_cases he' : k = j
  · subst k; simp [h]
  have hk : ¬ E.pair s i k := fun ht => he' (E.pair_unique ht h)
  simp [he,he',Ne.symm he,hk]

end Frame
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Frame.mate_pair
#print axioms BatchMI.Smooth.Frame.paired_le
