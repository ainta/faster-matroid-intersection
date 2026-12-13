import Partners

/-! # Rules with small error under computed scores

The matching comes from the ideal center. Each matched edge can be
replaced by two fixed decisions if these predict the computed basis
better. No participation of the ideal center in the algorithm is
required.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores Bits
open scoped Classical

structure Rule (α : Type*) where
  pair : Partner α
  fixed : α → Prop

variable {α S : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]

namespace Rule
def decision (R : Rule α) (y : α → S → ℝ) (i : α) : (α → S) → Prop :=
  if R.pair.mate i = i then point (R.fixed i) else beats y i (R.pair.mate i)

def error_at (R : Rule α) (M : Rank α) (y : α → S → ℝ) (i : α) :=
  dist (event M y i) (R.decision y i)

def error (R : Rule α) (M : Rank α) (y : α → S → ℝ) := ∑ i, R.error_at M y i

def constant (M : Rank α) (y : α → S → ℝ) (i : α) : Prop :=
  fixed_cost M y i True ≤ fixed_cost M y i False

def alone (M : Rank α) (y : α → S → ℝ) (i : α) :=
  fixed_cost M y i (constant M y i)

omit [Nonempty S] in
theorem better (M : Rank α) (y : α → S → ℝ) (i : α) (b : Prop) :
    alone M y i ≤ fixed_cost M y i b := by
  by_cases h : constant M y i
  · rw [alone,show constant M y i = True from eq_true h]
    by_cases hb : b
    · rw [eq_true hb]
    rw [eq_false hb]
    exact h
  rw [alone,show constant M y i = False from eq_false h]
  by_cases hb : b
  · rw [eq_true hb]
    exact (not_le.mp h).le
  rw [eq_false hb]

def economical (M : Rank α) (y : α → S → ℝ) (i j : α) :=
  win_cost M y i j + win_cost M y j i ≤ alone M y i + alone M y j

omit [Nonempty S] in
theorem reversible (M : Rank α) (y : α → S → ℝ) (i j : α) :
    economical M y i j → economical M y j i := by
  unfold economical; rw [add_comm,add_comm (alone M y i)]
  exact id

def trim (m : Partner α) (M : Rank α) (y : α → S → ℝ) : Rule α where
  pair := m.prune (economical M y) (reversible M y)
  fixed := constant M y

variable {M : Rank α} {y : α → S → ℝ} {i j : α} {m : Partner α}

omit [Nonempty S] in
theorem trimmed_single (h : m.mate i = i) :
    (trim m M y).error_at M y i = alone M y i := by
  simp [trim,Partner.prune,error_at,decision,h,alone,fixed_cost]

omit [Nonempty S] in
theorem trimmed_pair {d : ℝ} (h : m.mate i = j) (hne : i ≠ j)
    (ht : fits M y i j d) :
    (trim m M y).error_at M y i + (trim m M y).error_at M y j ≤ d := by
  have hj : m.mate j = i := h ▸ m.inv i
  by_cases he : economical M y i j
  · have he' := reversible M y i j he
    have hw : win_cost M y i j + win_cost M y j i ≤ d := by
      rcases ht with ⟨b,c,hbc⟩|hh
      · exact (show _ ≤ _ from he).trans ((add_le_add (better M y i b) (better M y j c)).trans hbc)
      exact hh
    simpa [trim,Partner.prune,error_at,decision,h,hj,he,he',hne,hne.symm,win_cost] using hw
  have he' := mt (reversible M y j i) he
  have hf : alone M y i + alone M y j ≤ d := by
    rcases ht with ⟨b,c,hbc⟩|hh
    · exact (add_le_add (better M y i b) (better M y j c)).trans hbc
    exact (not_le.mp he).le.trans hh
  simpa [trim,Partner.prune,error_at,decision,h,hj,he,he',alone,fixed_cost] using hf

theorem fit (E : Frame α) (s : Bool) (M : Rank α) (z y : α → S → ℝ)
    (A : Network α) (ha : dominates A (bits M z)) :
    ∃ R : Rule α, R.error M y ≤
      10*E.burden s A (Frame.variance_row (Law.uniform _) (bits M z)) +
      4*∑ i, moved_cost M z y i := by
  let m := E.partner s
  let ν := Frame.variance_row (Law.uniform _) (bits M z)
  let R := trim m M y
  let W := fun i => 10*E.local_cost s A ν i + 4*moved_cost M z y i
  refine ⟨R,?_⟩
  have hh (i : α) : R.error_at M y i + R.error_at M y (m.mate i) ≤
      W i + W (m.mate i) := by
    by_cases ht : m.mate i = i
    · rw [ht]
      have he : R.error_at M y i ≤ W i := by
        rw [show R = trim m M y from rfl,trimmed_single ht]
        obtain ⟨b,hb⟩ := fit_single M z y i
        have hu := E.unmatched_le s A ν ((E.mate_self s i).mp ht)
        have hv : 0 ≤ ν i := (Frame.var_range (robust_of_swap M z A ha) i).1
        have hd : 0 ≤ moved_cost M z y i := dist_nn _ _
        change fixed_cost M y i b ≤ 2*ν i + moved_cost M z y i at hb
        unfold W
        linarith only [hu,hv,hd,hb,better M y i b]
      exact add_le_add he he
    have hp : E.pair s i (m.mate i) := E.mate_pair ht
    have hu := trimmed_pair (m:=m) (i:=i) rfl hp.1 (fit_pair M z y A ha hp.1)
    have hl := E.paired_le A ν hp
    have hr := E.paired_le A ν (E.pair_sym hp)
    rw [pair_comm] at hr
    rw [hl,hr] at hu
    unfold R W
    linarith only [hu]
  apply (m.add_partner _ _ hh).trans_eq
  unfold W
  rw [sum_add_distrib,← mul_sum,← mul_sum,E.edge_total]

end Rule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Rule.fit
