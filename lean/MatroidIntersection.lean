import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Matroid Intersection via Directed Shortcuts

Single-file version of the Lean proof. It imports only mathlib v4.33.1.
Check with `lake env lean -DwarningAsError=true MatroidIntersection.lean`.

The main theorem is `Oracle.sequential_bound`. For every finite type V
and natural c, one randomized independence-query tree works for all
matroid pairs on V with equal ground sets. Every execution gives an
optimum and a rank certificate. The expected query count and the tail
probability are bounded for this same tree, with no input value of r.

Each section below corresponds to a source module in the proof package.
Later sections discharge the hypotheses of the intermediate estimates.
The last theorem, `exact_matroid_intersection`, spells out the query set,
optimum, certificate, and both bounds for the labeled ground set Fin n.
-/

-- ShortcutCore.lean
section

/-!
# Combinatorial core of the two-round reachability argument

This section uses explicit finite sums. No asymptotic or algorithmic claim is
imported as an axiom. The accompanying paper explains how the statements
apply to truncated directed distances and original independence queries.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Product weight of one sample of a finite set of possible pivots. -/
def mass (p : ℝ) (X Z : Finset V) : ℝ :=
  ∏ x ∈ X, if x ∈ Z then p else 1-p

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (X Z : Finset V) :
    0 ≤ mass p X Z := by
  unfold mass
  apply prod_induction _ (fun r : ℝ => 0 ≤ r)
  · exact fun a b ha hb => mul_nonneg ha hb
  · exact zero_le_one
  · intro x _
    by_cases hx : x ∈ Z
    · simp [hx, hp]
    · simp [hx, hp']

/-- Expose one independent coin at a specified candidate. -/
theorem split_coin (p : ℝ) {x : V} {X : Finset V} (hx : x ∉ X)
    (f : Finset V → ℝ) :
    (∑ Z ∈ (insert x X).powerset, mass p (insert x X) Z * f Z) =
    ∑ Z ∈ X.powerset, mass p X Z * ((1-p) * f Z + p * f (insert x Z)) := by
  have no : ∀ Z ∈ X.powerset, x ∉ Z :=
    fun Z hZ hxZ => hx (mem_powerset.mp hZ hxZ)
  have dis : Disjoint X.powerset (X.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro Z hZ hm
    obtain ⟨W, _, rfl⟩ := mem_image.mp hm
    exact no _ hZ (mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑X.powerset : Set (Finset V)) := by
    intro U hU W hW h
    have h' := congrArg (fun Z : Finset V => Z.erase x) h
    simpa [no U hU, no W hW] using h'
  rw [powerset_insert, sum_union dis, sum_image inj, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro Z hZ
  have he : mass p X (insert x Z) = mass p X Z := by
    unfold mass
    apply prod_congr rfl
    intro y hy
    have ne : y ≠ x := by
      rintro rfl
      exact hx hy
    simp [ne]
  have a : mass p (insert x X) Z = (1-p) * mass p X Z := by
    simp [mass, prod_insert hx, no Z hZ]
  have b : mass p (insert x X) (insert x Z) = p * mass p X Z := by
    rw [← he]
    simp [mass, prod_insert hx]
  rw [a, b]
  ring

theorem mass_total (p : ℝ) (X : Finset V) :
    (∑ Z ∈ X.powerset, mass p X Z) = 1 := by
  induction X using Finset.induction_on with
  | empty => simp [mass]
  | @insert x X hx ih =>
    have h := split_coin p hx (fun _ => 1)
    have a : 1-p+p = 1 := by ring
    simpa only [mul_one, a, ih] using h

/-- Numerical indicator of a proposition. -/
def oneIf (h : Prop) : ℝ := if h then 1 else 0

theorem mark_coin (p : ℝ) {x : V} {X : Finset V} (hx : x ∈ X)
    (event : Finset V → Prop) (ind : ∀ Z, event (insert x Z) ↔ event Z) :
    p * (∑ Z ∈ X.powerset, mass p X Z * oneIf (event Z)) =
    ∑ Z ∈ X.powerset, mass p X Z * oneIf (x ∈ Z ∧ event Z) := by
  have erase : insert x (X.erase x) = X := insert_erase hx
  have split1 := split_coin p (notMem_erase x X) (fun Z => oneIf (event Z))
  have split2 := split_coin p (notMem_erase x X) (fun Z => oneIf (x ∈ Z ∧ event Z))
  rw [erase] at split1 split2
  rw [split1, split2, mul_sum]
  refine sum_congr rfl ?_
  intro Z hZ
  have hn : x ∉ Z := fun h => notMem_erase x X (mem_powerset.mp hZ h)
  simp only [ind, hn, false_and, mem_insert_self, true_and]
  have hfalse : oneIf False = 0 := by simp [oneIf]
  rw [hfalse]
  ring


/-- The output of interest may depend on the full sample, including the
candidate's own coin. Only this auxiliary event ignores its own coin. -/
def clear (ok : Finset V → V → Prop) (Z : Finset V) (z : V) : Prop :=
  ∀ x ∈ Z, x ≠ z → ¬(∀ W : Finset V, x ∈ W → ¬ ok W z)

theorem clear_own (ok : Finset V → V → Prop) (Z : Finset V) (z : V) :
    clear ok (insert z Z) z ↔ clear ok Z z := by
  constructor
  · intro h x hx
    exact h _ (mem_insert_of_mem hx)
  · intro h x hx ne
    exact h x ((mem_insert.mp hx).resolve_left ne) ne

omit [DecidableEq V] in
theorem ok_clear (ok : Finset V → V → Prop) (Z : Finset V) (z : V) :
    ok Z z → clear ok Z z := by
  intro good x hx _ kill
  exact kill Z hx good

/-- Every unordered candidate pair has a fixed winner that eliminates the
other candidate whenever the winner is sampled. -/
def PairRule (A : Finset V) (ok : Finset V → V → Prop) : Prop :=
  ∀ x ∈ A, ∀ z ∈ A, x ≠ z →
    (∀ W, x ∈ W → ¬ ok W z) ∨ (∀ W, z ∈ W → ¬ ok W x)

theorem unique_clear {A : Finset V} {ok : Finset V → V → Prop} (rule : PairRule A ok)
    (Z : Finset V) :
    (∑ z ∈ A, oneIf (z ∈ Z ∧ clear ok Z z)) ≤ 1 := by
  have small : (A.filter (fun z => z ∈ Z ∧ clear ok Z z)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx z hz
    obtain ⟨hxA, hxZ, hxC⟩ := mem_filter.mp hx
    obtain ⟨hzA, hzZ, hzC⟩ := mem_filter.mp hz
    by_contra hne
    rcases rule x hxA z hzA hne with kill | kill
    · exact hzC x hxZ hne kill
    · exact hxC z hzZ (Ne.symm hne) kill
  calc
    _ = ∑ z ∈ A, if z ∈ Z ∧ clear ok Z z then (1:ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro z _
      by_cases h : z ∈ Z ∧ clear ok Z z
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    _ ≤ 1 := by
      rw [sum_boole (R := ℝ) (fun z => z ∈ Z ∧ clear ok Z z) A]
      simpa using (Nat.cast_le (α := ℝ)).mpr small

def expectation (p : ℝ) (X : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ Z ∈ X.powerset, mass p X Z * f Z

def expectedCount (p : ℝ) (X A : Finset V) (ok : Finset V → V → Prop) : ℝ :=
  expectation p X (fun Z => ∑ z ∈ A, oneIf (ok Z z))

theorem expectedCount_flip (p : ℝ) (X A : Finset V) (ok : Finset V → V → Prop) :
    expectedCount p X A ok =
    ∑ z ∈ A, ∑ Z ∈ X.powerset, mass p X Z * oneIf (ok Z z) := by
  unfold expectedCount expectation
  simp only [mul_sum]
  rw [sum_comm]

/-- Lemma 5. Independent sampling at rate p from X gives at most 1/p
expected surviving candidates from A. The universe can exceed A. -/
theorem elimination {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {X A : Finset V} (sub : A ⊆ X) {ok : Finset V → V → Prop}
    (rule : PairRule A ok) :
    p * expectedCount p X A ok ≤ 1 := by
  calc
    _ ≤ p * expectedCount p X A (clear ok) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      unfold expectedCount expectation
      apply sum_le_sum
      intro Z _
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.le hp' X Z)
      apply sum_le_sum
      intro z _
      by_cases good : ok Z z
      · simp [oneIf, good, ok_clear ok Z z good]
      · by_cases hc : clear ok Z z <;> simp [oneIf, good, hc]
    _ = expectedCount p X A (fun Z z => z ∈ Z ∧ clear ok Z z) := by
      rw [expectedCount_flip, expectedCount_flip, mul_sum]
      refine sum_congr rfl ?_
      intro z hz
      exact mark_coin p (sub hz) (fun Z => clear ok Z z) (fun Z => clear_own ok Z z)
    _ ≤ ∑ Z ∈ X.powerset, mass p X Z := by
      unfold expectedCount expectation
      apply sum_le_sum
      intro Z _
      exact mul_le_of_le_one_right (mass_nonneg hp.le hp' X Z) (unique_clear rule Z)
    _ = 1 := mass_total _ _


theorem expectedCount_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {X A : Finset V} {ok good : Finset V → V → Prop}
    (h : ∀ Z, ∀ x ∈ A, ok Z x → good Z x) :
    expectedCount p X A ok ≤ expectedCount p X A good := by
  unfold expectedCount expectation
  refine sum_le_sum ?_
  intro Z _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hp' X Z)
  refine sum_le_sum ?_
  intro x hx
  by_cases h1 : ok Z x
  · simp [oneIf, h1, h Z x hx h1]
  · by_cases h2 : good Z x <;> simp [oneIf, h1, h2]

end
end ShortcutCore

end

-- DecisionTree.lean
section

/-!
# Adaptive Boolean query trees

The input is hidden. Every branch depending on the input must ask a
permitted predicate. A random branch uses a finite probability distribution
fixed at that node. Every branch must give a correct result, including
branches of weight zero. An impossible leaf is permitted only on histories
inconsistent with every promised input.

Budgets may depend on input and output. The predicate Can uses a
deterministic tree. Later we bound the expected excess over a budget
for trees with random branches.
-/
namespace Oracle
open Finset
open scoped Classical
noncomputable section
variable {I A D : Type} {Q : Set (I → Prop)}

inductive Tree (Q : Set (I → Prop)) (A : Type) : Type 1
  | impossible
  | done (a : A)
  | ask (q : I → Prop) (permitted : q ∈ Q) (yes no : Tree Q A)
  | mix {Ω : Type} (U : Finset Ω) (w : Ω → ℝ)
      (pos : ∀ o ∈ U, 0 ≤ w o) (norm : ∑ o ∈ U, w o = 1) (next : Ω → Tree Q A)

namespace Tree

def safe (i : I) (R : A → Prop) : Tree Q A → Prop
  | .impossible => False
  | .done a => R a
  | .ask q _ u v => if q i then safe i R u else safe i R v
  | .mix U _ _ _ f => ∀ o ∈ U, safe i R (f o)

/-- Expected terminal reward minus the number of queries. -/
def value (i : I) (b : A → ℝ) : Tree Q A → ℝ
  | .impossible => 0
  | .done a => b a
  | .ask q _ u v => (if q i then value i b u else value i b v) - 1
  | .mix U w _ _ f => ∑ o ∈ U, w o * value i b (f o)

def cost (i : I) : Tree Q A → ℝ
  | .impossible => 0
  | .done _ => 0
  | .ask q _ u v => 1 + (if q i then cost i u else cost i v)
  | .mix U w _ _ f => ∑ o ∈ U, w o * cost i (f o)

def bind (t : Tree Q A) (f : A → Tree Q D) : Tree Q D :=
  match t with
  | .impossible => .impossible
  | .done a => f a
  | .ask q h u v => .ask q h (u.bind f) (v.bind f)
  | .mix U w h a g => .mix U w h a (fun o => (g o).bind f)

def single : Tree Q A → Prop
  | .impossible => True
  | .done _ => True
  | .ask _ _ u v => u.single ∧ v.single
  | .mix _ _ _ _ _ => False

theorem single_bind (t : Tree Q A) (f : A → Tree Q D) (a : t.single)
    (b : ∀ x, (f x).single) : (t.bind f).single := by
  induction t with
  | impossible => trivial
  | done x => exact b x
  | ask _ _ _ _ il ir => exact ⟨il a.1,ir a.2⟩
  | mix => exact a.elim

variable {i : I} {R : A → Prop} {t : Tree Q A}

theorem shift (ht : safe i R t) (b : A → ℝ) (x : ℝ) :
    value i (fun a => b a - x) t = value i b t - x := by
  induction t with
  | impossible => exact ht.elim
  | done => rfl
  | ask q h u v iu iv =>
    simp only [value,safe] at *
    split <;> rename_i e
    · rw [iu (by simpa [e] using ht)]
      ring
    · rw [iv (by simpa [e] using ht)]
      ring
  | mix U w pos norm f ih =>
    simp only [value]
    have eq := sum_congr (s₁:=U) (s₂:=U) rfl
      (fun o ho => congrArg (w o * ·) (ih o (ht o ho)))
    rw [eq]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul]

theorem constant (ht : safe i R t) (x : ℝ) :
    value i (fun _ => x) t = x - cost i t := by
  induction t with
  | impossible => exact ht.elim
  | done => simp [value,cost]
  | ask q h u v iu iv =>
    simp only [value,cost,safe] at *
    split <;> rename_i e
    · rw [iu (by simpa [e] using ht)]
      ring
    · rw [iv (by simpa [e] using ht)]
      ring
  | mix U w pos norm f ih =>
    simp only [value,cost]
    have eq := sum_congr (s₁:=U) (s₂:=U) rfl
      (fun o ho => congrArg (w o * ·) (ih o (ht o ho)))
    rw [eq]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul]

theorem follow {b : A → ℝ} {S : D → Prop} {c : D → ℝ} (f : A → Tree Q D)
    (ht : safe i R t)
    (step : ∀ a, R a → safe i S (f a) ∧ b a ≤ value i c (f a)) :
    safe i S (t.bind f) ∧ value i b t ≤ value i c (t.bind f) := by
  induction t with
  | impossible => exact ht.elim
  | done a => exact step a ht
  | ask q h u v iu iv =>
    simp only [bind,value,safe] at *
    by_cases e : q i
    · simp only [if_pos e] at *
      exact ⟨(iu ht).1,sub_le_sub (iu ht).2 le_rfl⟩
    · simp only [if_neg e] at *
      exact ⟨(iv ht).1,sub_le_sub (iv ht).2 le_rfl⟩
  | mix U w pos norm g ih =>
    refine ⟨fun o ho => (ih o (ht o ho)).1,?_⟩
    simp only [bind,value]
    exact sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (ih o (ht o ho)).2 (pos o ho)

end Tree

def Can (Q : Set (I → Prop)) (P : I → Prop) (R : I → A → Prop) (b : I → A → ℝ) : Prop :=
  ∃ t : Tree Q A, t.single ∧ ∀ i, P i → t.safe i (R i) ∧ 0 ≤ t.value i (b i)

namespace Can
variable {P P' : I → Prop} {R R' : I → A → Prop} {b b' : I → A → ℝ}
variable {S : I → D → Prop} {c : I → D → ℝ}

theorem result {limit : I → ℝ} (h : Can Q P R (fun i _ => limit i)) :
    ∃ t : Tree Q A, ∀ i, P i → t.safe i (R i) ∧ t.cost i ≤ limit i := by
  obtain ⟨t,_,H⟩ := h
  refine ⟨t,fun i hi => ⟨(H i hi).1,?_⟩⟩
  have hp := H i hi
  have hb := hp.2
  rw [Tree.constant hp.1] at hb
  exact sub_nonneg.mp hb

theorem absurd (h : ∀ i, ¬ P i) : Can Q P R b :=
  ⟨.impossible, trivial, fun i hi => (h i hi).elim⟩

theorem done (a : A) (h : ∀ i, P i → R i a ∧ 0 ≤ b i a) : Can Q P R b :=
  ⟨.done a, trivial, h⟩

theorem ask {q : I → Prop} (hq : q ∈ Q)
    (yes : Can Q (fun i => P i ∧ q i) R (fun i a => b i a - 1))
    (no : Can Q (fun i => P i ∧ ¬q i) R (fun i a => b i a - 1)) : Can Q P R b := by
  obtain ⟨u,su,hu⟩ := yes
  obtain ⟨v,sv,hv⟩ := no
  refine ⟨.ask q hq u v,⟨su,sv⟩,fun i hi => ?_⟩
  simp only [Tree.safe,Tree.value]
  by_cases e : q i
  · obtain ⟨hs,hc⟩ := hu i ⟨hi,e⟩
    simp only [if_pos e]
    exact ⟨hs,by rw [← Tree.shift hs]; exact hc⟩
  · obtain ⟨hs,hc⟩ := hv i ⟨hi,e⟩
    simp only [if_neg e]
    exact ⟨hs,by rw [← Tree.shift hs]; exact hc⟩

theorem bind (h : Can Q P R b)
    (step : ∀ a, Can Q (fun i => P i ∧ R i a) S (fun i d => c i d - b i a)) :
    Can Q P S c := by
  obtain ⟨t,st,ht⟩ := h
  choose f sf hf using step
  refine ⟨t.bind f,Tree.single_bind t f st sf, fun i hi => ?_⟩
  obtain ⟨hs,hc⟩ := ht i hi
  have aux : ∀ a, R i a → (f a).safe i (S i) ∧ b i a ≤ (f a).value i (c i) := by
    intro a ha
    obtain ⟨sf,cf⟩ := hf a i ⟨hi,ha⟩
    exact ⟨sf,sub_nonneg.mp ((Tree.shift sf (c i) (b i a)) ▸ cf)⟩
  have r := Tree.follow f hs aux
  exact ⟨r.1,hc.trans r.2⟩

theorem thenDo (h : Can Q P R b) {T : A → I → D → Prop} {d : A → I → D → ℝ}
    (step : ∀ a, Can Q (fun i => P i ∧ R i a) (T a) (d a))
    (glue : ∀ i, P i → ∀ a, R i a → ∀ x, T a i x → S i x ∧ b i a + d a i x ≤ c i x) :
    Can Q P S c := by
  apply h.bind
  intro a
  apply (step a).bind
  intro x
  exact done x fun i hi => ⟨(glue i hi.1.1 a hi.1.2 x hi.2).1,
     sub_nonneg.mpr (le_sub_iff_add_le'.mpr (glue i hi.1.1 a hi.1.2 x hi.2).2)⟩

theorem map (h : Can Q P R b) (f : A → D)
    (g : ∀ i, P i → ∀ a, R i a → S i (f a) ∧ b i a ≤ c i (f a)) :
    Can Q P S c := by
  apply h.bind
  exact fun a => done (f a) fun i hi =>
    ⟨(g i hi.1 a hi.2).1,sub_nonneg.mpr (g i hi.1 a hi.2).2⟩

theorem mono (h : Can Q P R b) (g : ∀ i, P i → ∀ a, R i a → R' i a ∧ b i a ≤ b' i a) :
    Can Q P R' b' := h.map id g

theorem restrict (h : Can Q P R b) (sub : ∀ i, P' i → P i) : Can Q P' R b :=
  by
    obtain ⟨t,st,ht⟩ := h
    exact ⟨t,st,fun i hi => ht i (sub i hi)⟩

end Can
end
end Oracle

end

-- QueryTools.lean
section

namespace Oracle
open Finset
open scoped Classical
noncomputable section
variable {I A V : Type} {Q : Set (I → Prop)}
    {P : I → Prop} {R : I → A → Prop} {b : I → A → ℝ}

/-- One answer can be reused for arbitrarily many computations. -/
def Test (Q : Set (I → Prop)) (P : I → Prop) (a : I → Prop) :=
  Can Q P (fun i v => v ↔ a i) (fun _ _ => 1)

theorem Test.query {a : I → Prop} (h : a ∈ Q) : Test Q P a := by
  apply Can.ask h
  · exact Can.done True fun i hi => ⟨iff_of_true trivial hi.2, by simp⟩
  · exact Can.done False fun i hi => ⟨iff_of_false id hi.2, by simp⟩

theorem Test.fixed (a : Prop) : Test Q P (fun _ => a) :=
  Can.done a fun _ _ => ⟨Iff.rfl,zero_le_one⟩

theorem Test.congr {a c : I → Prop} (t : Test Q P a) (eq : ∀ i, P i → (a i ↔ c i)) :
    Test Q P c := Can.mono t fun i h _ he => ⟨he.trans (eq i h),le_rfl⟩

theorem Test.restrict {a P' : I → Prop} (t : Test Q P a) (sub : ∀ i, P' i → P i) :
    Test Q P' a := Can.restrict t sub

theorem Test.cases {a : I → Prop} (t : Test Q P a)
    (yes : Can Q (fun i => P i ∧ a i) R (fun i x => b i x - 1))
    (no : Can Q (fun i => P i ∧ ¬ a i) R (fun i x => b i x - 1)) :
    Can Q P R b := by
  apply Can.bind t
  intro answer
  by_cases v : answer
  · exact yes.restrict fun _ h => ⟨h.1,h.2.mp v⟩
  · exact no.restrict fun _ h => ⟨h.1,fun ha => v (h.2.mpr ha)⟩

/-- Resolve an ambiguity with no queries if one alternative has been ruled out
for all promised inputs. Inconsistency can be handled by an unreachable leaf. -/
theorem Can.byWitness (h : ∀ i, P i → Can Q P R b) : Can Q P R b := by
  by_cases some : ∃ i, P i
  · obtain ⟨i,hi⟩ := some
    exact h i hi
  · exact Can.absurd fun i hi => some ⟨i,hi⟩

/-- Independent calls on a known finite set of indices, with costs allowed
to depend on the results of the calls. -/
theorem Can.gather [Inhabited A] (U : Finset V) (S : V → I → A → Prop)
    (c : V → I → A → ℝ)
    (each : ∀ v ∈ U, Can Q P (S v) (c v)) :
    Can Q P (fun i (f : V → A) => ∀ v ∈ U, S v i (f v))
            (fun i f => ∑ v ∈ U, c v i (f v)) := by
  induction U using Finset.induction_on with
  | empty => exact Can.done (fun _ => default) fun _ _ => by simp
  | @insert a s ha ih =>
    apply (each a (mem_insert_self _ _)).bind
    intro x
    have rest := ih fun v hv => each v (mem_insert_of_mem hv)
    apply (rest.restrict (fun _ h => h.1)).map (fun f => Function.update f a x)
    intro i hi f hf
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · simpa using hi.2
      · simpa [show v ≠ a from by rintro rfl; contradiction] using hf v hv
    · simp only [sum_insert ha,Function.update_self,add_sub_cancel_left]
      apply sum_le_sum
      intro v hv
      rw [Function.update_of_ne (show v ≠ a from by rintro rfl; contradiction)]

/-- Read one bit per index. -/
theorem readSet (U : Finset V) (f : I → V → Prop)
    (each : ∀ v ∈ U, Test Q P (fun i => f i v)) :
    Can Q P (fun i s => s = U.filter (f i)) (fun _ _ => (U.card:ℝ)) := by
  have h := Can.gather U (fun v i a => a ↔ f i v) (fun _ _ _ => 1) each
  apply h.map (fun a => U.filter a)
  intro i _ a ha
  exact ⟨filter_congr ha, by simp⟩

/-- An OR on any subfamily of U can be asked in one query. -/
def Group (Q : Set (I → Prop)) (P : I → Prop) (U : Finset V) (e : I → V → Prop) : Prop :=
  ∀ D ⊆ U, Test Q P (fun i => ∃ x ∈ D, e i x)

theorem Group.restrict {U D : Finset V} {e : I → V → Prop} {P' : I → Prop}
    (h : Group Q P U e) (sub : D ⊆ U) (imp : ∀ i, P' i → P i) :
    Group Q P' D e :=
  fun T t => (h T (t.trans sub)).restrict imp

theorem bisect (U : Finset V) {l : ℕ} (h : U.card ≤ 2^(l+1)) :
    ∃ A B : Finset V, A ∪ B = U ∧ A.card ≤ 2^l ∧ B.card ≤ 2^l := by
  obtain ⟨A,hA,c⟩ := exists_subset_card_eq (s:=U) (show min (2^l) U.card ≤ U.card by simp)
  refine ⟨A,U \ A,union_sdiff_of_subset hA,by omega,?_⟩
  rw [card_sdiff_of_subset hA,c]
  rw [pow_succ] at h
  omega

/-- Binary search on a nonempty set of hits, in l additional queries. -/
theorem Group.find {U : Finset V} {e : I → V → Prop}
    (h : Group Q P U e) (pos : ∀ i, P i → ∃ x ∈ U, e i x)
    (l : ℕ) (bound : U.card ≤ 2^l) :
    Can Q P (fun i x => x ∈ U ∧ e i x) (fun _ _ => (l:ℝ)) := by
  induction l generalizing P U with
  | zero =>
    apply Can.byWitness
    intro i hi
    obtain ⟨x,hx,_⟩ := pos i hi
    refine Can.done x ?_
    intro j hj
    obtain ⟨y,hy,hj'⟩ := pos j hj
    rw [pow_zero] at bound
    have eq := card_le_one_iff.mp bound hx hy
    exact ⟨⟨hx,eq.symm ▸ hj'⟩,by simp⟩
  | succ l ih =>
    obtain ⟨A,B,eq,ca,cb⟩ := bisect U bound
    subst U
    apply (h A subset_union_left).cases
    · apply (ih (h.restrict subset_union_left (fun _ u => u.1)) (fun _ u => u.2) ca).mono
      exact fun i _ x hx => ⟨⟨mem_union_left _ hx.1,hx.2⟩,by simp⟩
    · have pB : ∀ i, P i ∧ ¬(∃ x ∈ A, e i x) → ∃ x ∈ B, e i x := by
        intro i hi
        obtain ⟨x,hx,ex⟩ := pos i hi.1
        exact ⟨x,(mem_union.mp hx).resolve_left (fun a => hi.2 ⟨x,a,ex⟩),ex⟩
      apply (ih (h.restrict subset_union_right (fun _ u => u.1)) pB cb).mono
      exact fun i _ x hx => ⟨⟨mem_union_right _ hx.1,hx.2⟩,by simp⟩

/-- List all hits. Only the final negative test costs a query independently
of the number of reported elements. -/
theorem Group.list {U : Finset V} {e : I → V → Prop} (h : Group Q P U e)
    (l : ℕ) (bound : U.card ≤ 2^l) :
    Can Q P (fun i S => S = U.filter (e i))
      (fun _ S => 1 + ((l:ℝ)+1)*S.card) := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    apply (h U (Subset.refl _)).cases
    · have g := h.restrict (Subset.refl _) (P':=fun i => P i ∧ ∃ x ∈ U, e i x) (fun _ u => u.1)
      apply (g.find (fun _ u => u.2) l bound).bind
      intro x
      by_cases hx : x ∈ U
      · have sub := erase_ssubset hx
        have next := ih _ sub (h.restrict sub.1
          (P':=fun i => (P i ∧ ∃ x ∈ U, e i x) ∧ x ∈ U ∧ e i x) (fun _ u => u.1.1))
          ((card_le_card sub.1).trans bound)
        apply next.map (insert x)
        intro i hi S hs
        have ex := hi.2.2
        have nx : x ∉ S := by rw [hs]; simp
        have he : insert x S = U.filter (e i) := by
          rw [hs]
          ext y
          by_cases a : y = x <;> simp [a,hx,ex]
        refine ⟨he,?_⟩
        rw [card_insert_of_notMem nx,Nat.cast_add,Nat.cast_one]
        linarith
      · exact Can.absurd fun _ u => hx u.2.1
    · apply Can.done ∅
      intro i hi
      refine ⟨?_,by simp⟩
      exact (filter_eq_empty_iff.mpr fun x hx ex => hi.2 ⟨x,hx,ex⟩).symm

end
end Oracle

end

-- Reporting.lean
section

/-!
# Reporting distinct neighbors

For each source, list its still undiscovered targets. A positive answer
can also require a witness, obtainable at additional cost l per discovery.
The output relation covers every reported target with a true witness.
-/

namespace Oracle
open Finset
open scoped Classical
noncomputable section

variable {I A V W : Type} {Q : Set (I → Prop)}
    {P : I → Prop} {U : Finset A} {T : Finset V} {L l : ℕ}

def hits (U : Finset A) (T : Finset V) (e : I → A → V → Prop) (i : I) :=
  T.filter (fun y => ∃ x ∈ U, e i x y)

def Covered (T : Finset V) (good : W → Prop) (witness : V → W → Prop) (D : Set W) :=
  (∀ w ∈ D, good w) ∧ ∀ v ∈ T, ∃ w ∈ D, witness v w

theorem hits_insert (a : A) (U : Finset A) (T : Finset V) (e : I → A → V → Prop) (i : I) :
    hits (insert a U) T e i =
      T.filter (e i a) ∪ hits U (T \ T.filter (e i a)) e i := by
  ext y
  simp [hits]
  tauto

theorem hits_card (a : A) (U : Finset A) (T : Finset V) (e : I → A → V → Prop) (i : I) :
    (hits (insert a U) T e i).card =
      (T.filter (e i a)).card + (hits U (T \ T.filter (e i a)) e i).card := by
  rw [hits_insert, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 hx

theorem cover_report [Inhabited W]
    (e : I → A → V → Prop) (good : I → W → Prop) (witness : V → W → Prop)
    (bound : T.card ≤ 2^L)
    (groups : ∀ x ∈ U, Group Q P T (fun i => e i x))
    (locate : ∀ x ∈ U, ∀ y ∈ T,
      Can Q (fun i => P i ∧ e i x y)
        (fun i w => good i w ∧ witness y w) (fun _ _ => (l:ℝ))) :
    Can Q P (fun i D => Covered (hits U T e i) (good i) witness D)
      (fun i _ => (U.card:ℝ) + ((L:ℝ)+1+l)*(hits U T e i).card) := by
  induction U using Finset.induction_on generalizing T P with
  | empty =>
    refine Can.done ∅ fun i _ => ?_
    simp [Covered,hits]
  | @insert a U ha ih =>
    apply ((groups a (mem_insert_self _ _)).list L bound).bind
    intro S
    by_cases sub : S ⊆ T
    · let P' := fun i => P i ∧ S = T.filter (e i a)
      have each : ∀ y ∈ S, Can Q P' (fun i w => good i w ∧ witness y w)
            (fun _ _ => (l:ℝ)) := by
        intro y hy
        apply (locate a (mem_insert_self _ _) y (sub hy)).restrict
        intro i hi
        exact ⟨hi.1,(mem_filter.mp (show y ∈ T.filter (e i a) by rw [← hi.2]; exact hy)).2⟩
      apply (Can.gather S (fun y i w => good i w ∧ witness y w)
        (fun _ _ _ => (l:ℝ)) each).bind
      intro f
      have rest := ih (P:=fun i => P' i ∧ ∀ y ∈ S, good i (f y) ∧ witness y (f y))
        (T:=T \ S) ((card_le_card sdiff_subset).trans bound)
        (fun x hx => (groups x (mem_insert_of_mem hx)).restrict sdiff_subset
          (fun _ h => h.1.1))
        (fun x hx y hy => (locate x (mem_insert_of_mem hx) y (mem_sdiff.mp hy).1).restrict
          (fun _ h => ⟨h.1.1.1,h.2⟩))
      apply rest.map (fun D => {w | ∃ y ∈ S, f y = w} ∪ D)
      intro i hi D hD
      have eq := hi.1.2
      have ready := hi.2
      constructor
      · constructor
        · rintro w (⟨y,hy,rfl⟩|hw)
          · exact (ready _ hy).1
          · exact hD.1 _ hw
        · intro v hv
          rw [hits_insert,←eq] at hv
          rcases mem_union.mp hv with hs|hs
          · exact ⟨f v,.inl ⟨v,hs,rfl⟩,(ready v hs).2⟩
          · obtain ⟨w,hw,he⟩ := hD.2 v hs
            exact ⟨w,.inr hw,he⟩
      · rw [hits_card,←eq,card_insert_of_notMem ha]
        simp only [Nat.cast_add,Nat.cast_one,sum_const,nsmul_eq_mul]
        linarith
    · exact Can.absurd fun i hi => sub (by rw [hi.2]; exact filter_subset _ _)

theorem list_all (U : Finset A) (T : A → Finset V) (e : I → A → V → Prop)
    (bounds : ∀ x ∈ U, (T x).card ≤ 2^L)
    (groups : ∀ x ∈ U, Group Q P (T x) (fun i => e i x)) :
    Can Q P (fun i (f : A → Finset V) => ∀ x ∈ U, f x = (T x).filter (e i x))
      (fun _ f => (U.card:ℝ) + ((L:ℝ)+1)*∑ x ∈ U, ((f x).card:ℝ)) := by
  apply (Can.gather U (fun x i t => t = (T x).filter (e i x))
    (fun _ _ t => 1 + ((L:ℝ)+1)*(t.card:ℝ))
    (fun x hx => (groups x hx).list L (bounds x hx))).mono
  intro i _ f hf
  exact ⟨hf,by simp [sum_add_distrib, ←mul_sum]⟩

end
end Oracle

end

-- LabelBounds.lean
section

/-!
# Applying sampling to the two label rounds

A directed distance table can be capped at any integer strictly above 5B,
including for an unreachable pair. Capping preserves the triangle inequality.
Distances to and from a vertex are separate. All statements are for one
direction and apply equally to the reversed graph and reversed path.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

abbrev Dist (V : Type*) := V → V → ℕ

/-- The first argument u is the exact representative of a label.
The vertex v is to be admitted in the enlarged region of that label. -/
def allows (B T a b : ℕ) : Prop :=
  (a ≤ T → b ≤ T+B) ∧ (T < a → T < b+B)

def enlarged (d : Dist V) (B T : ℕ) (Z : Finset V) (u v : V) : Prop :=
  ∀ x ∈ Z, allows B T (d x u) (d x v) ∧ allows B T (d u x) (d v x)

def valid (d : Dist V) (T : ℕ) (Z : Finset V) (u : V) : Prop :=
  ∀ x ∈ Z, ¬(d x u ≤ T ∧ d u x ≤ T)

def same (d : Dist V) (T : ℕ) (Z : Finset V) (u v : V) : Prop :=
  ∀ x ∈ Z, (d x u ≤ T ↔ d x v ≤ T) ∧ (d u x ≤ T ↔ d v x ≤ T)

def eligible (d : Dist V) (B T : ℕ) (v : V) (Z : Finset V) (z : V) : Prop :=
  valid d T Z z ∧ enlarged d B T Z z v

theorem same_zero {d : Dist V} {T : ℕ} {Z : Finset V} {u v : V}
    (h : same d T Z u v) : enlarged d 0 T Z u v := by
  intro x hx
  obtain ⟨a,b⟩ := h x hx
  unfold allows
  omega

/-- The two one-sided triangle inequalities along a directed path. -/
structure DirectedSegment (d : Dist V) (Q : ℕ → V) (B : ℕ) : Prop where
  forward : ∀ x i j, i ≤ j → j ≤ B → d x (Q j) ≤ d x (Q i) + (j-i)
  backward : ∀ x i j, i ≤ j → j ≤ B → d (Q i) x ≤ d (Q j) x + (j-i)

theorem segment_of_arcs {d : Dist V} {Q : ℕ → V} {B : ℕ}
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (arc : ∀ i < B, d (Q i) (Q (i+1)) ≤ 1) : DirectedSegment d Q B := by
  constructor
  · intro x i j hij hj
    induction j with
    | zero => have : i = 0 := by omega
              simp [this]
    | succ j ih =>
      by_cases e : i = j+1
      · simp [e]
      have a := ih (by omega) (by omega)
      have b := triangle x (Q j) (Q (j+1))
      have c := arc j (by omega)
      omega
  · intro x i j hij hj
    induction j with
    | zero => have : i = 0 := by omega
              simp [this]
    | succ j ih =>
      by_cases e : i = j+1
      · simp [e]
      have a := ih (by omega) (by omega)
      have b := triangle (Q j) (Q (j+1)) x
      have c := arc j (by omega)
      omega

/-- Lemma 4. A and C can be nonconsecutive visits to the label of u. -/
theorem excursion {d : Dist V} {Q : ℕ → V} {B T : ℕ} {Z : Finset V}
    (path : DirectedSegment d Q B) {u : V} {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ B)
    (ha : same d T Z u (Q i)) (hc : same d T Z u (Q l)) :
    enlarged d B T Z u (Q j) := by
  intro x hx
  obtain ⟨ai,ia⟩ := ha x hx
  obtain ⟨al,la⟩ := hc x hx
  have h₁ := path.forward x i j hij (by omega)
  have h₂ := path.forward x j l hjl hl
  have h₃ := path.backward x i j hij (by omega)
  have h₄ := path.backward x j l hjl hl
  unfold allows
  omega

/-- The visit tournament, including margin B=0 for exact final classes. -/
theorem vertex_rule {d : Dist V} {v : V} {B T : ℕ} {A : Finset V}
    (near : ∀ z ∈ A, d z v + B ≤ T) :
    PairRule A (eligible d B T v) := by
  intro x hx z hz _
  by_cases h : d x z ≤ T
  · right
    intro Z hs ok
    have must : d z x ≤ T := by
      by_contra hn
      have a := (ok.2 z hs).1.2 (by omega)
      have b := near z hz
      omega
    exact ok.1 z hs ⟨must,h⟩
  · left
    intro Z hs ok
    have a := (ok.2 x hs).1.2 (by omega)
    have b := near x hx
    omega

variable [DecidableEq V]

/-- Expected number of eligible second-search origins in a forward ball. -/
theorem vertex_survivors {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {X A : Finset V} (sub : A ⊆ X)
    {d : Dist V} {v : V} {B T : ℕ} (large : 3*B ≤ T)
    (near : ∀ z ∈ A, d z v ≤ 2*B) :
    p * expectedCount p X A (eligible d B T v) ≤ 1 := by
  apply elimination hp hp' sub
  apply vertex_rule
  intro z hz
  have := near z hz
  omega

/-- Expected number of incoming edges that must be learned at one row.
For this application, distances are taken in a shared enlarged region. -/
theorem leaf_survivors {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    {X A : Finset V} (sub : A ⊆ X) {d : Dist V} {v : V} {S : ℕ}
    (positive : 1 ≤ S) (arc : ∀ z ∈ A, d z v ≤ 1) :
    q * expectedCount q X A (fun Z z => valid d S Z z ∧ same d S Z z v) ≤ 1 := by
  have rule : PairRule A (eligible d 0 S v) := vertex_rule (by
    intro z hz
    have := arc z hz
    omega)
  refine le_trans ?_ (elimination hq hq' sub rule)
  apply mul_le_mul_of_nonneg_left _ hq.le
  exact expectedCount_mono hq.le hq' (fun _ _ _ h => ⟨h.1, same_zero h.2⟩)

omit [DecidableEq V] in
/-- If the path touches a pivot in both directions then both required
witnesses were found. No ordering of the two contact indices is needed. -/
theorem star_bridge {d : Dist V} {B T : ℕ} {Q : ℕ → V}
    (path : DirectedSegment d Q B) (ht : T ≤ 4*B)
    {x : V} {i j : ℕ} (hi : i ≤ B) (hj : j ≤ B)
    (a : d (Q i) x ≤ T) (b : d x (Q j) ≤ T) :
    d (Q 0) x ≤ 5*B ∧ d x (Q B) ≤ 5*B := by
  have h₁ := path.backward x 0 i (by omega) hi
  have h₂ := path.forward x j B hj (by omega)
  omega


/-- Baseline candidate pool, found from unrestricted distances. -/
def canHit (d : Dist V) (Q : ℕ → V) (B : ℕ) (x : V) : Prop :=
  ∃ i, i ≤ B ∧ d x (Q i) ≤ 2*B

def bridge (d : Dist V) (Q : ℕ → V) (B T : ℕ) (Z : Finset V) : Prop :=
  ∃ x ∈ Z, ∃ i ≤ B, ∃ j ≤ B, d (Q i) x ≤ T ∧ d x (Q j) ≤ T

/-- This is a superset of the origins affecting a second bit on the path,
because we allow distances in the original graph. -/
def pathCandidate (d : Dist V) (Q : ℕ → V) (B T : ℕ)
    (Z : Finset V) (x : V) : Prop :=
  ¬ bridge d Q B T Z ∧
  ∃ j ≤ B, d x (Q j) ≤ 2*B ∧ same d T Z x (Q j)

omit [DecidableEq V] in
theorem ordered_elimination {d : Dist V} {B T : ℕ} {Q : ℕ → V}
    (path : DirectedSegment d Q B) (large : 3*B ≤ T)
    {x z : V} (hx : canHit d Q B x) (hz : canHit d Q B z)
    (order : Nat.find hx ≤ Nat.find hz) :
    (∀ Z, x ∈ Z → ¬ pathCandidate d Q B T Z z) ∨
    (∀ Z, z ∈ Z → ¬ pathCandidate d Q B T Z x) := by
  by_cases h : d x z ≤ T
  · -- Near case. If z was sampled, any path vertex sharing x's label
    -- would reach z. Since z can hit Q, this would be a bridge.
    right
    intro Z sampled ok
    obtain ⟨noBridge,i,hi,_,matches'⟩ := ok
    obtain ⟨j,hj,hit⟩ := hz
    have touch : d (Q i) z ≤ T := (matches' z sampled).2.mp h
    exact noBridge ⟨z,sampled,i,hi,j,hj,touch,by omega⟩
  · -- Far case. Every possible matching vertex is after the first
    -- contact of x. The bit for being reached by x must differ.
    left
    intro Z sampled ok
    obtain ⟨_,j,hj,hit,matches'⟩ := ok
    have h₀ : Nat.find hz ≤ j := Nat.find_min' hz ⟨hj,hit⟩
    have h₁ : d x (Q (Nat.find hx)) ≤ 2*B := (Nat.find_spec hx).2
    have h₂ := path.forward x (Nat.find hx) j (le_trans order h₀) hj
    exact h ((matches' x sampled).1.mpr (by omega))

omit [DecidableEq V] in
theorem path_rule {d : Dist V} {B T : ℕ} {Q : ℕ → V}
    (path : DirectedSegment d Q B) (large : 3*B ≤ T)
    {A : Finset V} (candidates : ∀ x ∈ A, canHit d Q B x) :
    PairRule A (pathCandidate d Q B T) := by
  intro x hx z hz _
  have ax := candidates x hx
  have az := candidates z hz
  rcases le_total (Nat.find ax) (Nat.find az) with h | h
  · exact ordered_elimination path large ax az h
  · exact (ordered_elimination path large az ax h).symm

/-- A restricted distance table may depend on the entire first sample
and on the origin, because each origin is searched inside its own region. -/
def pathRelevant (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V)
    (B T : ℕ) (Z : Finset V) (x : V) : Prop :=
  ¬ bridge d Q B T Z ∧ valid d T Z x ∧
  ∃ j ≤ B, r Z x (Q j) ≤ 2*B ∧ same d T Z x (Q j)

/-- Lemma 7 for one direction. Count over the whole sampling universe, not
over classes separately. This includes arbitrary repeated class visits. -/
theorem path_survivors {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {d : Dist V} {B T : ℕ} {Q : ℕ → V}
    (path : DirectedSegment d Q B) (large : 3*B ≤ T)
    (X : Finset V) (r : Finset V → Dist V)
    (restriction : ∀ Z x j, j ≤ B → d x (Q j) ≤ r Z x (Q j)) :
    p * expectedCount p X X (pathRelevant d r Q B T) ≤ 1 := by
  let A := X.filter (canHit d Q B)
  have sub : A ⊆ X := filter_subset _ _
  have candidates : ∀ x ∈ A, canHit d Q B x := fun _ hx => (mem_filter.mp hx).2
  have hsurv : ∀ Z x, pathRelevant d r Q B T Z x → pathCandidate d Q B T Z x := by
    intro Z x h
    obtain ⟨nb,_,j,hj,hit,hmatch⟩ := h
    exact ⟨nb,j,hj,le_trans (restriction Z x j hj) hit,hmatch⟩
  have hcount : expectedCount p X X (pathRelevant d r Q B T) =
      expectedCount p X A (pathRelevant d r Q B T) := by
    unfold expectedCount expectation
    refine sum_congr rfl ?_
    intro Z _
    congr 1
    symm
    apply sum_subset sub
    intro x hx hn
    have hbad : ¬ pathRelevant d r Q B T Z x := by
      intro h
      obtain ⟨_,j,hj,hit,_⟩ := hsurv Z x h
      exact hn (mem_filter.mpr ⟨hx,j,hj,hit⟩)
    simp [oneIf,hbad]
  rw [hcount]
  refine le_trans ?_ (elimination hp hp' sub (path_rule path large candidates))
  exact mul_le_mul_of_nonneg_left
    (expectedCount_mono hp.le hp' (fun Z x _ h => hsurv Z x h)) hp.le

end
end ShortcutCore

end

-- Threshold.lean
section

/-!
# Changes of a threshold bit

All sums here are over natural numbers. An average over B possible thresholds
is at most three exactly when its numerator is at most 3B, for B positive.
No independence across pivots is used in this argument.
-/
namespace ShortcutCore
open Finset

def bitAt (t d : ℕ) : ℕ := if d ≤ t then 1 else 0
def down (t a b : ℕ) : ℕ := if a ≤ t ∧ t < b then 1 else 0
def flipAt (t a b : ℕ) : ℕ := if bitAt t a = bitAt t b then 0 else 1

theorem account_flip (t a b : ℕ) :
    bitAt t a + flipAt t a b = bitAt t b + 2 * down t a b := by
  unfold flipAt bitAt down
  by_cases h : a ≤ t <;> by_cases g : b ≤ t <;> simp [h,g]

def changes (d : ℕ → ℕ) (n t : ℕ) : ℕ :=
  ∑ i ∈ range n, flipAt t (d i) (d (i+1))

theorem count_flips (d : ℕ → ℕ) (n t : ℕ) :
    bitAt t (d 0) + changes d n t =
    bitAt t (d n) + 2 * ∑ i ∈ range n, down t (d i) (d (i+1)) := by
  unfold changes
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := account_flip t (d n) (d (n+1))
    omega

/-- Count the threshold offsets at which a decrease of the bit occurs. -/
theorem count_down (a b s B : ℕ) :
    (∑ k ∈ range B, down (s+k) a b) ≤ b-a := by
  unfold down
  rw [sum_boole (R := ℕ) (fun k => a ≤ s+k ∧ s+k < b) (range B)]
  simp only [Nat.cast_id]
  rw [← card_range (b-a)]
  apply card_le_card_of_injOn (fun k => s+k-a)
  · intro k hk
    have h : a ≤ s+k ∧ s+k < b := (mem_filter.mp hk).2
    apply mem_range.mpr
    change s+k-a < b-a
    omega
  · intro k hk j hj equal
    have h : a ≤ s+k ∧ s+k < b := (mem_filter.mp hk).2
    have g : a ≤ s+j ∧ s+j < b := (mem_filter.mp hj).2
    change s+k-a = s+j-a at equal
    omega

theorem gaps_sum (pos : ℕ → ℕ) (n : ℕ)
    (inOrder : ∀ i < n, pos i ≤ pos (i+1)) :
    pos 0 + (∑ i ∈ range n, (pos (i+1) - pos i)) = pos n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := ih (fun i hi => inOrder i (by omega))
    have k := inOrder n (by omega)
    omega

/-- Lemma 6. Any subsequence along a directed path is allowed. The step
sizes pos(i+1)-pos(i) can vary, and distances may fall arbitrarily far. -/
theorem threshold_changes (d pos : ℕ → ℕ) (s B n : ℕ)
    (inOrder : ∀ i < n, pos i ≤ pos (i+1))
    (length : pos n ≤ B)
    (growth : ∀ i < n, d (i+1) ≤ d i + (pos (i+1) - pos i)) :
    (∑ k ∈ range B, changes d n (s+k)) ≤ 3*B := by
  have downSum : (∑ k ∈ range B, ∑ i ∈ range n,
      down (s+k) (d i) (d (i+1))) ≤ B := by
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ range n, (pos (i+1) - pos i) := by
        apply sum_le_sum
        intro i hi
        have h := growth i (mem_range.mp hi)
        exact le_trans (count_down _ _ _ _) (by omega)
      _ ≤ B := by
        have := gaps_sum pos n inOrder
        omega
  calc
    _ ≤ ∑ k ∈ range B, (1 + 2 * ∑ i ∈ range n,
        down (s+k) (d i) (d (i+1))) := by
      apply sum_le_sum
      intro k _
      have h := count_flips d n (s+k)
      have h₁ : bitAt (s+k) (d n) ≤ 1 := by unfold bitAt; split <;> omega
      omega
    _ ≤ 3*B := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
      omega

end ShortcutCore

end

-- SecondRound.lean
section

/-!
# Expected second-round label changes

The variables Z and W denote independent first and second Bernoulli samples.
One can toss the second coins even for invalid columns and then ignore them.
We sum over the common threshold offsets, not over per-pivot thresholds.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- A list of visits to a fixed class. -/
def visit (d : Dist V) (Q : ℕ → V) (T : ℕ) (Z : Finset V) (z : V) (j : ℕ) :=
  same d T Z z (Q j)

/-- Between the first and last visits we use actual distances capped at 2B.
Before the first visit take 2B and after the last take 0. The drop at either
end is harmless for the one-sided inequality. -/
def filled (f : ℕ → ℕ) (v : ℕ → Prop) (B i : ℕ) : ℕ :=
  if ∃ l ≤ i, v l then
    if ∃ j, i ≤ j ∧ j ≤ B ∧ v j then min (f i) (2*B) else 0
  else 2*B

theorem filled_at_visit {f : ℕ → ℕ} {v : ℕ → Prop} {B i : ℕ} (h : i ≤ B) (hv : v i) :
    filled f v B i = min (f i) (2*B) := by
  unfold filled
  rw [if_pos (show ∃ l ≤ i, v l from ⟨i, le_rfl, hv⟩),
      if_pos (show ∃ j, i ≤ j ∧ j ≤ B ∧ v j from ⟨i,le_rfl,h,hv⟩)]

theorem filled_step {f : ℕ → ℕ} {v : ℕ → Prop} {B i : ℕ}
    (step : ∀ l j, l ≤ i → i+1 ≤ j → j ≤ B → v l → v j → f (i+1) ≤ f i + 1) :
    filled f v B (i+1) ≤ filled f v B i + 1 := by
  by_cases left : ∃ l ≤ i, v l
  · obtain ⟨l,hl,vl⟩ := left
    have a : ∃ r ≤ i+1, v r := ⟨l,by omega,vl⟩
    have b : ∃ r ≤ i, v r := ⟨l,hl,vl⟩
    simp only [filled, if_pos a, if_pos b]
    by_cases right : ∃ j, i+1 ≤ j ∧ j ≤ B ∧ v j
    · obtain ⟨j,hj,hB,vj⟩ := right
      have c : ∃ r, i+1 ≤ r ∧ r ≤ B ∧ v r := ⟨j,hj,hB,vj⟩
      have e : ∃ r, i ≤ r ∧ r ≤ B ∧ v r := ⟨j,by omega,hB,vj⟩
      have := step l j hl hj hB vl vj
      rw [if_pos c, if_pos e]
      omega
    · rw [if_neg right]
      omega
  · unfold filled
    rw [if_neg left]
    split_ifs <;> omega

/-- A distance table r for a search origin z is only required to obey
one-step growth along arcs whose two endpoints lie in its enlarged region. -/
def localSteps (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V) (B T : ℕ) :=
  ∀ Z z i, i < B → enlarged d B T Z z (Q i) → enlarged d B T Z z (Q (i+1)) →
    r Z z (Q (i+1)) ≤ r Z z (Q i) + 1

def profile (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V)
    (B T : ℕ) (Z : Finset V) (z : V) : ℕ → ℕ :=
  filled (fun i => r Z z (Q i)) (visit d Q T Z z) B

theorem profile_step {d : Dist V} {r : Finset V → Dist V} {Q : ℕ → V}
    {B T : ℕ} (path : DirectedSegment d Q B) (step : localSteps d r Q B T)
    (Z : Finset V) (z : V) (i : ℕ) (hi : i < B) :
    profile d r Q B T Z z (i+1) ≤ profile d r Q B T Z z i + 1 := by
  apply filled_step
  intro l j hl hj hB vl vj
  exact step Z z i hi (excursion path hl (by omega) hB vl vj)
    (excursion path (by omega) hj hB vl vj)

/-- The bit is counted only inside runs of the column's exact class. -/
def innerFlips (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V)
    (B T : ℕ) (Z : Finset V) (z : V) (S : ℕ) : ℕ :=
  ∑ i ∈ range B, if ¬ bridge d Q B T Z ∧ valid d T Z z ∧
      same d T Z z (Q i) ∧ same d T Z z (Q (i+1))
    then flipAt S (r Z z (Q i)) (r Z z (Q (i+1))) else 0

theorem cap_flip {B S : ℕ} (hS : S < 2*B) (a b : ℕ) :
    flipAt S (min a (2*B)) (min b (2*B)) = flipAt S a b := by
  have e : ∀ u, bitAt S (min u (2*B)) = bitAt S u := by
    intro u
    unfold bitAt
    split_ifs <;> omega
  unfold flipAt
  rw [e, e]

theorem changes_cover {d : Dist V} {r : Finset V → Dist V} {Q : ℕ → V}
    {B T S : ℕ} (hs : S < 2*B) (Z : Finset V) (z : V) :
    innerFlips d r Q B T Z z S ≤ changes (profile d r Q B T Z z) B S := by
  unfold innerFlips changes
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  split
  · next v =>
      unfold profile
      rw [filled_at_visit (by omega) (show visit d Q T Z z i from v.2.2.1),
          filled_at_visit (by omega) (show visit d Q T Z z (i+1) from v.2.2.2),
          cap_flip hs]
  · exact Nat.zero_le _

theorem irrelevant_zero {d : Dist V} {r : Finset V → Dist V} {Q : ℕ → V}
    {B T S : ℕ} (hs : S < 2*B) (Z : Finset V) (z : V)
    (h : ¬ pathRelevant d r Q B T Z z) :
    innerFlips d r Q B T Z z S = 0 := by
  unfold innerFlips
  apply sum_eq_zero
  intro i hi
  have len := mem_range.mp hi
  split
  · next v =>
      have a : ¬ r Z z (Q i) ≤ S :=
        fun h₁ => h ⟨v.1,v.2.1,i,by omega,by omega,v.2.2.1⟩
      have b : ¬ r Z z (Q (i+1)) ≤ S :=
        fun h₂ => h ⟨v.1,v.2.1,i+1,by omega,by omega,v.2.2.2⟩
      simp [flipAt, bitAt, a, b]
  · rfl

def thresholdSum (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V)
    (B T : ℕ) (Z : Finset V) (z : V) : ℝ :=
  ↑(∑ s ∈ range B, innerFlips d r Q B T Z z (B+s))

theorem conditional_changes {d : Dist V} {r : Finset V → Dist V} {Q : ℕ → V}
    {B T : ℕ} (path : DirectedSegment d Q B) (step : localSteps d r Q B T)
    (Z : Finset V) (z : V) :
    thresholdSum d r Q B T Z z ≤ (3*(B:ℝ)) * oneIf (pathRelevant d r Q B T Z z) := by
  by_cases rel : pathRelevant d r Q B T Z z
  · have bound : (∑ s ∈ range B, innerFlips d r Q B T Z z (B+s)) ≤ 3*B := by
      refine le_trans ?_ (threshold_changes (profile d r Q B T Z z) (fun i => i) B B B
        (fun _ _ => Nat.le_succ _) le_rfl ?_)
      · apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact changes_cover (by omega) Z z
      · intro i hi
        simpa using profile_step path step Z z i hi
    simp only [oneIf, if_pos rel, mul_one, thresholdSum]
    simpa using (Nat.cast_le (α := ℝ)).mpr bound
  · have zero : (∑ s ∈ range B, innerFlips d r Q B T Z z (B+s)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact irrelevant_zero (by omega) Z z rel
    simp [oneIf,rel,thresholdSum,zero]


variable [DecidableEq V]

def sampleScore (X : Finset V) (f : V → ℝ) (Z : Finset V) : ℝ :=
  ∑ z ∈ X, oneIf (z ∈ Z) * f z

theorem sampleScore_mean (p : ℝ) (X : Finset V) (f : V → ℝ) :
    expectation p X (sampleScore X f) = p * ∑ z ∈ X, f z := by
  unfold expectation sampleScore
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have e : (∑ Z ∈ X.powerset, mass p X Z * oneIf (z ∈ Z)) = p := by
    have h := mark_coin p hz (fun _ => True) (by simp)
    have t : oneIf True = 1 := by simp [oneIf]
    simpa only [t, and_true, mul_one, mass_total] using h.symm
  simp_rw [← mul_assoc]
  rw [← sum_mul,e]

/-- For one direction the sum of first-round changes, averaged over the
pivots and summed over all B threshold offsets, is at most 3Bmp. -/
theorem first_changes_mean {p : ℝ} (hp : 0 ≤ p)
    {d : Dist V} {Q : ℕ → V} {B : ℕ} (path : DirectedSegment d Q B) (X : Finset V) :
    expectation p X (sampleScore X (fun x =>
      ↑(∑ t ∈ range B, changes (fun i => d x (Q i)) B (3*B+t)))) ≤
      p * (X.card * (3*(B:ℝ))) := by
  rw [sampleScore_mean]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    _ ≤ ∑ _ ∈ X, 3*(B:ℝ) := by
      apply sum_le_sum
      intro x _
      have bound := threshold_changes (fun i => d x (Q i)) (fun i => i) (3*B) B B
        (fun _ _ => Nat.le_succ _) le_rfl (fun i hi =>
          path.forward x i (i+1) (Nat.le_succ _) hi)
      simpa using (Nat.cast_le (α := ℝ)).mpr bound
    _ = _ := by simp [nsmul_eq_mul]

/-- Main second-round calculation. For a fixed first threshold T, sum the
changes of every sampled second bit along all adjacent pairs in the exact
class. The expectation over both samples and the uniform second threshold
is at most 3q/p in one direction. We clear both denominators p and B. -/
theorem second_changes_mean {p q : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    {d : Dist V} {r : Finset V → Dist V} {Q : ℕ → V} {B T : ℕ}
    (path : DirectedSegment d Q B) (large : 3*B ≤ T)
    (step : localSteps d r Q B T) (X : Finset V)
    (restriction : ∀ Z x j, j ≤ B → d x (Q j) ≤ r Z x (Q j)) :
    p * expectation p X (fun Z => expectation q X
       (sampleScore X (thresholdSum d r Q B T Z))) ≤ q * (3*(B:ℝ)) := by
  let ok := pathRelevant d r Q B T
  let c := q * (3*(B:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have mean_bound : expectation p X (fun Z => expectation q X
        (sampleScore X (thresholdSum d r Q B T Z))) ≤ c * expectedCount p X X ok := by
    unfold expectedCount expectation
    rw [mul_sum]
    apply sum_le_sum
    intro Z _
    rw [mul_left_comm c (mass p X Z)]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.le hp' X Z)
    change expectation q X (sampleScore X (thresholdSum d r Q B T Z)) ≤ _
    rw [sampleScore_mean]
    unfold c ok
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    rw [mul_sum]
    exact sum_le_sum (fun z _ => conditional_changes path step Z z)
  calc
    _ ≤ p * (c * expectedCount p X X ok) := mul_le_mul_of_nonneg_left mean_bound hp.le
    _ = c * (p * expectedCount p X X ok) := mul_left_comm _ _ _
    _ ≤ c := mul_le_of_le_one_right hc (path_survivors hp hp' path large X r restriction)

end
end ShortcutCore

end

-- TrialAccounting.lean
section

/-!
# Query and progress accounting

Finite-sum estimates for visits and the geometric contraction of distances.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A second coin is tossed independently, even when the set of eligible
candidates is an arbitrary function of the entire first sample. -/
theorem thinned_count (p q : ℝ) (A : Finset V) (ok : Finset V → V → Prop)
    (X : Finset V) (sub : A ⊆ X) :
    expectation p X (fun Z => expectation q X
       (sampleScore X (fun x => oneIf (x ∈ A ∧ ok Z x)))) =
      q * expectedCount p X A ok := by
  unfold expectedCount
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro Z _
  rw [mul_left_comm q (mass p X Z)]
  congr 1
  change expectation q X (sampleScore X (fun x => oneIf (x ∈ A ∧ ok Z x))) = _
  rw [sampleScore_mean]
  congr 1
  calc
    _ = ∑ x ∈ A, oneIf (x ∈ A ∧ ok Z x) := by
      symm
      apply sum_subset sub
      intro x _ hx
      simp [oneIf,hx]
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      simp [hx]

/-- One direction at a fixed vertex, including second-round sampling. -/
theorem second_visits_mean {p q : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    {X A : Finset V} (sub : A ⊆ X) {d : Dist V} {v : V} {B T : ℕ}
    (large : 3*B ≤ T) (near : ∀ z ∈ A, d z v ≤ 2*B) :
    p * expectation p X (fun Z => expectation q X
       (sampleScore X (fun x => oneIf (x ∈ A ∧ eligible d B T v Z x)))) ≤ q := by
  rw [thinned_count p q A (eligible d B T v) X sub, mul_left_comm p q]
  exact mul_le_of_le_one_right hq (vertex_survivors hp hp' sub large near)

/-- A finite weighted sum, used here for the sample space of a whole trial. -/
def mean {Ω : Type*} (U : Finset Ω) (w f : Ω → ℝ) := ∑ o ∈ U, w o * f o

/-- Conditional contraction for a long shortest path, given the per-segment
guarantee. There is no independence assumption on its different segments. -/
theorem path_contraction {d B m next : ℝ}
    (hm : d ≤ m*B+B) (hm' : 1 ≤ m) (hB : 0 ≤ B)
    (combine : next ≤ d - m*B/4) :
    next ≤ 7*d/8 := by
  linarith [mul_le_mul_of_nonneg_right hm' hB]

/-- If the expectation of the nonnegative potential contracts in each step,
iterate that inequality. -/
theorem contract_steps (F : ℕ → ℝ) (initial : ℝ) (start : F 0 ≤ initial)
    (step : ∀ i, F (i+1) ≤ (7/8)*F i) (n : ℕ) :
    F n ≤ (7/8)^n * initial := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    refine (step n).trans ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)


/-- The sum of changes of a sequence of labels. -/
def cutsAt {C : Type*} [DecidableEq C] (label : ℕ → C) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if label i = label (i+1) then 0 else 1

end
end ShortcutCore

end

-- TrialDistribution.lean
section

/-!
# Joint trial distribution

The common threshold offsets are t and s. The samples are Z and W.
Second distances may depend on t, Z and the origin of the search. Coins
in W for columns with invalid first labels are tossed and then ignored.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

abbrev Outcome (V : Type*) := ℕ × Finset V × Finset V × ℕ

def outcomes (X : Finset V) (B : ℕ) : Finset (Outcome V) :=
  range B ×ˢ X.powerset ×ˢ X.powerset ×ˢ range B

abbrev Restricted (V : Type*) := ℕ → Finset V → Dist V

variable [DecidableEq V]

def weight (p q : ℝ) (X : Finset V) (B : ℕ) (o : Outcome V) : ℝ :=
  mass p X o.2.1 * mass q X o.2.2.1 / (B:ℝ)^2

structure TrialParameters (X : Finset V) (B : ℕ) (k p q : ℝ) : Prop where
  positive : 0 < B
  scale : (B:ℝ) = 64*k
  kmin : 1/2 ≤ k
  ppos : 0 < p
  pone : p ≤ 1
  qpos : 0 < q
  qone : q ≤ 1
  first : p * X.card = k
  ratio : q = p*k

variable {X : Finset V} {B : ℕ} {k p q : ℝ}

theorem weight_nonneg (par : TrialParameters X B k p q) (o : Outcome V) :
    0 ≤ weight p q X B o := by
  exact div_nonneg (mul_nonneg (mass_nonneg par.ppos.le par.pone _ _)
    (mass_nonneg par.qpos.le par.qone _ _)) (sq_nonneg _)

theorem joint_sum (X : Finset V) {B : ℕ} (pos : 0 < B) (p q : ℝ) (f : Outcome V → ℝ) :
    (B:ℝ)^2 * mean (outcomes X B) (weight p q X B) f =
      ∑ t ∈ range B, expectation p X (fun Z => expectation q X (fun W =>
        ∑ s ∈ range B, f (t,Z,W,s))) := by
  unfold mean outcomes expectation weight
  simp only [sum_product,mul_sum]
  refine sum_congr rfl ?_
  intro t _
  refine sum_congr rfl ?_
  intro Z _
  refine sum_congr rfl ?_
  intro W _
  refine sum_congr rfl ?_
  intro s _
  rw [← mul_assoc, mul_div_cancel₀ _ (show (B:ℝ)^2 ≠ 0 by positivity),mul_assoc]

theorem const_expectation (p : ℝ) (X : Finset V) (a : ℝ) :
    expectation p X (fun _ => a) = a := by
  simp only [expectation,← sum_mul,mass_total,one_mul]

theorem weight_total (par : TrialParameters X B k p q) :
    ∑ o ∈ outcomes X B, weight p q X B o = 1 := by
  have a := joint_sum X par.positive p q (fun _ => 1)
  simp only [mean,mul_one,sum_const,card_range,nsmul_eq_mul,const_expectation] at a
  have pos := par.positive
  apply mul_left_cancel₀ (show (B:ℝ)^2 ≠ 0 by positivity)
  rw [a]
  ring

theorem mean_plus {Ω : Type*} (U : Finset Ω) (w f g : Ω → ℝ) :
    mean U w (fun o => f o + g o) = mean U w f + mean U w g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_mono {Ω : Type*} {U : Finset Ω} {w f g : Ω → ℝ}
    (hw : ∀ o ∈ U, 0 ≤ w o) (h : ∀ o ∈ U, f o ≤ g o) :
    mean U w f ≤ mean U w g := by
  exact sum_le_sum (fun o ho => mul_le_mul_of_nonneg_left (h o ho) (hw o ho))

omit [DecidableEq V] in
theorem sampleScore_sum (X Z : Finset V) (B : ℕ) (f : V → ℕ → ℝ) :
    (∑ i ∈ range B, sampleScore X (fun x => f x i) Z) =
      sampleScore X (fun x => ∑ i ∈ range B, f x i) Z := by
  simp only [sampleScore,mul_sum]
  exact sum_comm

def firstScore (X : Finset V) (d : Dist V) (Q : ℕ → V) (B : ℕ) (o : Outcome V) : ℝ :=
  sampleScore X (fun x => ↑(changes (fun i => d x (Q i)) B (3*B+o.1))) o.2.1

def secondScore (X : Finset V) (d : Dist V) (r : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) : ℝ :=
  sampleScore X (fun z =>
    ↑(innerFlips d (r o.1) Q B (3*B+o.1) o.2.1 z (B+o.2.2.2))) o.2.2.1

theorem firstScore_bound (par : TrialParameters X B k p q)
    {d : Dist V} {Q : ℕ → V} (path : DirectedSegment d Q B) :
    mean (outcomes X B) (weight p q X B) (firstScore X d Q B) ≤ 3*k := by
  have pos := par.positive
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)^2 by positivity)
  rw [joint_sum X pos]
  let f := fun t Z => sampleScore X (fun x => ↑(changes (fun i => d x (Q i)) B (3*B+t))) Z
  have e : (∑ t ∈ range B, expectation p X fun Z => expectation q X fun W =>
        ∑ s ∈ range B, firstScore X d Q B (t,Z,W,s)) =
      (B:ℝ) * expectation p X (fun Z => ∑ t ∈ range B, f t Z) := by
    simp only [firstScore,sum_const,card_range,nsmul_eq_mul,const_expectation]
    unfold expectation f
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro Z _
    apply sum_congr rfl
    intro t _
    rw [mul_left_comm]
  rw [e]
  have h := first_changes_mean par.ppos.le path X
  have step : ∀ Z, (∑ t ∈ range B, f t Z) =
      sampleScore X (fun x => ↑(∑ t ∈ range B, changes (fun i => d x (Q i)) B (3*B+t))) Z := by
    intro Z
    simp only [Nat.cast_sum]
    exact sampleScore_sum X Z B (fun x t => ↑(changes (fun i => d x (Q i)) B (3*B+t)))
  simp_rw [step]
  rw [← mul_assoc,par.first] at h
  exact (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ B by positivity)).trans (by apply le_of_eq; ring)

/-- The hypotheses on a family of restricted distance tables are local in
the threshold. Neither table values nor the region have to be fixed a priori. -/
structure Searches (d : Dist V) (r : Restricted V) (Q : ℕ → V) (B : ℕ) : Prop where
  along : ∀ t < B, localSteps d (r t) Q B (3*B+t)
  lower : ∀ t < B, ∀ Z x j, j ≤ B → d x (Q j) ≤ r t Z x (Q j)

theorem secondScore_bound (par : TrialParameters X B k p q)
    {d : Dist V} {Q : ℕ → V} {r : Restricted V}
    (path : DirectedSegment d Q B) (search : Searches d r Q B) :
    mean (outcomes X B) (weight p q X B) (secondScore X d r Q B) ≤ 3*k := by
  have pos := par.positive
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)^2 by positivity)
  rw [joint_sum X pos]
  calc
    _ ≤ ∑ _ ∈ range B, k * (3*(B:ℝ)) := by
      apply sum_le_sum
      intro t ht
      have a := mem_range.mp ht
      have step : ∀ Z W, (∑ s ∈ range B, secondScore X d r Q B (t,Z,W,s)) =
          sampleScore X (fun x => thresholdSum d (r t) Q B (3*B+t) Z x) W := by
        intro Z W
        simp only [secondScore,thresholdSum,Nat.cast_sum]
        exact sampleScore_sum X W B
          (fun x s => ↑(innerFlips d (r t) Q B (3*B+t) Z x (B+s)))
      simp_rw [step]
      apply le_of_mul_le_mul_left _ par.ppos
      rw [← mul_assoc,← par.ratio]
      exact second_changes_mean par.ppos par.pone par.qpos.le path (Nat.le_add_right _ _)
        (search.along t a) X (search.lower t a)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

end
end ShortcutCore

end

-- TrialLabels.lean
section

/-!
# From bit counts to runs on the actual path

Both directions have a common sample and a common threshold in each round.
A second bit is active precisely for valid pivots sharing the vertex's
first label. Entering and leaving a class is charged to first changes.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

def revD (d : Dist V) : Dist V := fun u v => d v u
def revQ (Q : ℕ → V) (B : ℕ) : ℕ → V := fun i => Q (B-i)

variable {d : Dist V} {Q : ℕ → V} {B T : ℕ} {Z W X : Finset V}
variable {u v z : V}

theorem reverse_segment (h : DirectedSegment d Q B) :
    DirectedSegment (revD d) (revQ Q B) B := by
  constructor
  · intro x i j hij hj
    unfold revD revQ
    have := h.backward x (B-j) (B-i) (by omega) (by omega)
    omega
  · intro x i j hij hj
    unfold revD revQ
    have := h.forward x (B-j) (B-i) (by omega) (by omega)
    omega

theorem reverse_bridge (h : ¬ bridge d Q B T Z) :
    ¬ bridge (revD d) (revQ Q B) B T Z := by
  rintro ⟨x,hx,i,_,j,_,a,b⟩
  exact h ⟨x,hx,B-j,by omega,B-i,by omega,b,a⟩

theorem rev_valid (h : valid d T Z z) : valid (revD d) T Z z :=
  fun x hx t ↦ h x hx t.symm

theorem rev_same (h : same d T Z u v) : same (revD d) T Z u v :=
  fun x hx ↦ (h x hx).symm

theorem same_symm (h : same d T Z u v) : same d T Z v u :=
  fun x hx ↦ ⟨(h x hx).1.symm,(h x hx).2.symm⟩

theorem same_trans (h : same d T Z z u) (g : same d T Z u v) :
    same d T Z z v :=
  fun x hx ↦ ⟨(h x hx).1.trans (g x hx).1,(h x hx).2.trans (g x hx).2⟩

/-- One second pivot and one edge, before thinning. -/
def innerAt (d : Dist V) (r : Finset V → Dist V) (Q : ℕ → V)
    (B T : ℕ) (Z : Finset V) (z : V) (S i : ℕ) : ℕ :=
  if ¬ bridge d Q B T Z ∧ valid d T Z z ∧
      same d T Z z (Q i) ∧ same d T Z z (Q (i+1))
    then flipAt S (r Z z (Q i)) (r Z z (Q (i+1))) else 0

/-- Directional score paid by all sampled origins at a specified edge. -/
def edgeScore (X : Finset V) (d : Dist V) (r : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) (i : ℕ) : ℝ :=
  sampleScore X (fun x => ↑(flipAt (3*B+o.1) (d x (Q i)) (d x (Q (i+1))))) o.2.1 +
  sampleScore X (fun x => ↑(innerAt d (r o.1) Q B (3*B+o.1) o.2.1 x (B+o.2.2.2) i)) o.2.2.1

theorem score_nonneg (X Z : Finset V) (f : V → ℕ) :
    0 ≤ sampleScore X (fun x => ↑(f x)) Z := by
  apply sum_nonneg
  intro x _
  unfold oneIf
  split <;> positivity

theorem edge_nonneg (X : Finset V) (d : Dist V) (r : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) (i : ℕ) : 0 ≤ edgeScore X d r Q B o i :=
  add_nonneg (score_nonneg X o.2.1 _) (score_nonneg X o.2.2.1 _)

theorem sum_edges (X : Finset V) (d : Dist V) (r : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) :
    (∑ i ∈ range B, edgeScore X d r Q B o i) =
    firstScore X d Q B o + secondScore X d r Q B o := by
  unfold edgeScore firstScore secondScore
  rw [sum_add_distrib]
  simp only [changes,innerFlips,Nat.cast_sum]
  congr 1
  · exact sampleScore_sum X o.2.1 B (fun x i =>
      ↑(flipAt (3*B+o.1) (d x (Q i)) (d x (Q (i+1)))))
  · exact sampleScore_sum X o.2.2.1 B (fun x i =>
      ↑(innerAt d (r o.1) Q B (3*B+o.1) o.2.1 x (B+o.2.2.2) i))

theorem sampleScore_small {f : V → ℕ} (sub : Z ⊆ X)
    (h : sampleScore X (fun x => ↑(f x)) Z < 1) (hz : z ∈ Z) : f z = 0 := by
  have u : oneIf (z ∈ Z) * ↑(f z) ≤ sampleScore X (fun x => ↑(f x)) Z := by
    apply single_le_sum (f := fun x => oneIf (x ∈ Z) * (f x:ℝ)) _ (sub hz)
    intro i _
    unfold oneIf
    split <;> positivity
  have y : (f z:ℝ) < 1 := by simpa [oneIf,hz] using u.trans_lt h
  have : f z < 1 := by exact_mod_cast y
  omega

theorem no_flip {t a b : ℕ} (h : flipAt t a b = 0) : a ≤ t ↔ b ≤ t := by
  unfold flipAt bitAt at h
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp_all
  omega

/-- Which bits to compare at a vertex. Both second distances are stored
with the pivot as their first argument. -/
def active (d : Dist V) (B : ℕ) (o : Outcome V) (z u : V) :=
  z ∈ o.2.2.1 ∧ valid d (3*B+o.1) o.2.1 z ∧ same d (3*B+o.1) o.2.1 z u

/-- A label is the pair of first bit sets and the pair of active second
bit sets, written as four predicates on the same vertex type. -/
def tag (d : Dist V) (f b : Restricted V) (B : ℕ) (o : Outcome V) (u : V) :=
  (fun x => x ∈ o.2.1 ∧ d x u ≤ 3*B+o.1,
   fun x => x ∈ o.2.1 ∧ d u x ≤ 3*B+o.1,
   fun x => active d B o x u ∧ f o.1 o.2.1 x u ≤ B+o.2.2.2,
   fun x => active d B o x u ∧ b o.1 o.2.1 x u ≤ B+o.2.2.2)

variable {o : Outcome V} {i : ℕ} {r f b : Restricted V}

theorem edge_small (ho : o ∈ outcomes X B)
    (no : ¬ bridge d Q B (3*B+o.1) o.2.1) (h : edgeScore X d r Q B o i < 1) :
    (∀ x ∈ o.2.1, d x (Q i) ≤ 3*B+o.1 ↔ d x (Q (i+1)) ≤ 3*B+o.1) ∧
    (∀ z ∈ o.2.2.1, valid d (3*B+o.1) o.2.1 z →
      same d (3*B+o.1) o.2.1 z (Q i) → same d (3*B+o.1) o.2.1 z (Q (i+1)) →
      (r o.1 o.2.1 z (Q i) ≤ B+o.2.2.2 ↔ r o.1 o.2.1 z (Q (i+1)) ≤ B+o.2.2.2)) := by
  simp only [outcomes,mem_product,mem_powerset] at ho
  unfold edgeScore at h
  constructor
  · intro x hx
    apply no_flip
    exact sampleScore_small (f := fun y => flipAt (3*B+o.1) (d y (Q i)) (d y (Q (i+1)))) ho.2.1
      (lt_of_le_of_lt (le_add_of_nonneg_right (score_nonneg _ _ _)) h) hx
  · intro z hz v a c
    have g := sampleScore_small ho.2.2.1
      (lt_of_le_of_lt (le_add_of_nonneg_left (score_nonneg _ _ _)) h) hz
    apply no_flip
    simpa only [innerAt,if_pos (show ¬ bridge d Q B (3*B+o.1) o.2.1 ∧
      valid d (3*B+o.1) o.2.1 z ∧ same d (3*B+o.1) o.2.1 z (Q i) ∧
      same d (3*B+o.1) o.2.1 z (Q (i+1)) from ⟨no,v,a,c⟩)] using g


theorem active_iff (h : same d (3*B+o.1) o.2.1 u v) :
    active d B o z u ↔ active d B o z v :=
  ⟨fun a ↦ ⟨a.1,a.2.1,same_trans a.2.2 h⟩,fun a ↦ ⟨a.1,a.2.1,same_trans a.2.2 (same_symm h)⟩⟩

/-- If neither direction pays a bit change, the entire joint label agrees. -/
theorem same_tag (ho : o ∈ outcomes X B) (hi : i < B)
    (no : ¬ bridge d Q B (3*B+o.1) o.2.1)
    (forward : edgeScore X d f Q B o i < 1)
    (backward : edgeScore X (revD d) b (revQ Q B) B o (B-1-i) < 1) :
    tag d f b B o (Q i) = tag d f b B o (Q (i+1)) := by
  obtain ⟨f₁,f₂⟩ := edge_small ho no forward
  obtain ⟨b₁,b₂⟩ := edge_small ho (reverse_bridge no) backward
  have a : revQ Q B (B-1-i) = Q (i+1) := by unfold revQ; congr 1; omega
  have c : revQ Q B (B-1-i+1) = Q i := by unfold revQ; congr 1; omega
  rw [a,c] at b₁ b₂
  have m : same d (3*B+o.1) o.2.1 (Q i) (Q (i+1)) :=
    fun x hx ↦ ⟨f₁ x hx,(b₁ x hx).symm⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext x
    exact propext (and_congr_right (f₁ x))
  · funext x
    exact propext (and_congr_right (fun hx ↦ (b₁ x hx).symm))
  · funext z
    apply propext
    have a := active_iff (z := z) m
    constructor
    · rintro ⟨h,t⟩
      exact ⟨a.mp h,(f₂ z h.1 h.2.1 h.2.2 (a.mp h).2.2).mp t⟩
    · rintro ⟨h,t⟩
      exact ⟨a.mpr h,(f₂ z h.1 h.2.1 (a.mpr h).2.2 h.2.2).mpr t⟩
  · funext z
    apply propext
    have a := active_iff (z := z) m
    constructor
    · rintro ⟨h,t⟩
      exact ⟨a.mp h,(b₂ z h.1 (rev_valid h.2.1)
        (rev_same (a.mp h).2.2) (rev_same h.2.2)).mpr t⟩
    · rintro ⟨h,t⟩
      exact ⟨a.mpr h,(b₂ z h.1 (rev_valid h.2.1)
        (rev_same h.2.2) (rev_same (a.mpr h).2.2)).mp t⟩

theorem reverse_sum (g : ℕ → ℝ) (B : ℕ) :
    (∑ i ∈ range B, g (B-1-i)) = ∑ i ∈ range B, g i := by
  refine sum_bij' (fun i _ => B-1-i) (fun j _ => B-1-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at *
    omega
  · intro i hi
    simp only [mem_range] at *
    omega
  · intro i hi
    simp only [mem_range] at *
    omega
  · intro i hi
    simp only [mem_range] at *
    omega
  · intro _ _
    rfl

def totalScore (X : Finset V) (d : Dist V) (f b : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) : ℝ :=
  (firstScore X d Q B o + secondScore X d f Q B o) +
  (firstScore X (revD d) (revQ Q B) B o + secondScore X (revD d) b (revQ Q B) B o)

theorem total_nonneg (X : Finset V) (d : Dist V) (f b : Restricted V) (Q : ℕ → V)
    (B : ℕ) (o : Outcome V) : 0 ≤ totalScore X d f b Q B o := by
  unfold totalScore
  rw [← sum_edges,← sum_edges]
  exact add_nonneg (sum_nonneg (fun i _ => edge_nonneg _ _ _ _ _ _ i))
    (sum_nonneg (fun i _ => edge_nonneg _ _ _ _ _ _ i))

/-- Every actual change of label costs at least one directional flip, unless
a first pivot has already bridged the whole path. -/
theorem tag_cuts (ho : o ∈ outcomes X B)
    (no : ¬ bridge d Q B (3*B+o.1) o.2.1) (f b : Restricted V) :
    (cutsAt (fun i => tag d f b B o (Q i)) B : ℝ) ≤ totalScore X d f b Q B o := by
  unfold totalScore cutsAt
  rw [← sum_edges,← sum_edges,← reverse_sum (edgeScore X (revD d) b (revQ Q B) B o),
      ← sum_add_distrib,Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have a := edge_nonneg X d f Q B o i
  have c := edge_nonneg X (revD d) b (revQ Q B) B o (B-1-i)
  split
  · simp only [Nat.cast_zero]
    exact add_nonneg a c
  · next h =>
      rw [Nat.cast_one]
      by_contra! small
      exact h (same_tag ho (mem_range.mp hi) no (by linarith) (by linarith))

variable [DecidableEq V]

/-- The two directions and both rounds, on a single common probability space. -/
theorem totalScore_bound {p q k : ℝ} (par : TrialParameters X B k p q)
    (path : DirectedSegment d Q B)
    (fs : Searches d f Q B) (bs : Searches (revD d) b (revQ Q B) B) :
    mean (outcomes X B) (weight p q X B) (totalScore X d f b Q B) ≤ 12*k := by
  have a := firstScore_bound par path
  have c := secondScore_bound par path fs
  have e := firstScore_bound par (reverse_segment path)
  have g := secondScore_bound par (reverse_segment path) bs
  unfold totalScore
  rw [mean_plus,mean_plus,mean_plus]
  linarith

end
end ShortcutCore

end

-- SegmentProgress.lean
section

/-!
# Expected distance after one capped trial

A completed trial installs the closure of known arcs. We require this
relation to contain the two types of pivot stars and the internal arcs of
valid final classes. The proof derives the run bound from just these rules.
ConciseBounds combines these deterministic statements with the two samples,
two thresholds and the cap on visits and listed arcs.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def secondValid (d : Dist V) (f b : Restricted V) (B : ℕ) (o : Outcome V) (u : V) :=
  ¬ ∃ z, (tag d f b B o u).2.2.1 z ∧ (tag d f b B o u).2.2.2 z

/-- Only witnessed arcs and compositions of such arcs are needed.
The second stars here are required just for the active threshold bits. -/
structure Learned (d : Dist V) (f b : Restricted V) (B : ℕ)
    (o : Outcome V) (L : V → V → Prop) : Prop where
  refl : ∀ v, L v v
  trans : ∀ u v w, L u v → L v w → L u w
  star₁ : ∀ z ∈ o.2.1, ∀ v, d z v ≤ 5*B → L z v
  back₁ : ∀ z ∈ o.2.1, ∀ v, d v z ≤ 5*B → L v z
  star₂ : ∀ z v, (tag d f b B o v).2.2.1 z → L z v
  back₂ : ∀ z v, (tag d f b B o v).2.2.2 z → L v z
  internal : ∀ u v, d u v ≤ 1 → valid d (3*B+o.1) o.2.1 u →
    valid d (3*B+o.1) o.2.1 v → tag d f b B o u = tag d f b B o v →
    secondValid d f b B o u → secondValid d f b B o v → L u v

/-- The distance table may be capped above 5B. -/
structure Improvement (d D : Dist V) : Prop where
  zero : ∀ v, D v v = 0
  triangle : ∀ u v w, D u w ≤ D u v + D v w
  old : ∀ u v, D u v ≤ d u v

variable {d D : Dist V} {Q : ℕ → V} {B : ℕ} {X : Finset V} {o : Outcome V}
variable {f b : Restricted V} {L : V → V → Prop}

theorem not_bridged_valid (no : ¬ bridge d Q B (3*B+o.1) o.2.1)
    {i : ℕ} (hi : i ≤ B) : valid d (3*B+o.1) o.2.1 (Q i) := by
  rintro x hx ⟨a,c⟩
  exact no ⟨x,hx,i,hi,i,hi,c,a⟩

/-- Equal tags on an arc give a learned connection. With an invalid second
label this is via the two stars of a common pivot. -/
theorem learned_arc (learn : Learned d f b B o L)
    (no : ¬ bridge d Q B (3*B+o.1) o.2.1) {i : ℕ} (hi : i < B)
    (arc : d (Q i) (Q (i+1)) ≤ 1)
    (agree : tag d f b B o (Q i) = tag d f b B o (Q (i+1))) :
    L (Q i) (Q (i+1)) := by
  by_cases ok : secondValid d f b B o (Q i)
  · have ok' : secondValid d f b B o (Q (i+1)) := by
      unfold secondValid at *
      rwa [← agree]
    exact learn.internal _ _ arc (not_bridged_valid no hi.le)
      (not_bridged_valid no hi) agree ok ok'
  · obtain ⟨z,toV,fromV⟩ := not_not.mp ok
    rw [agree] at toV
    exact learn.trans _ z _ (learn.back₂ z _ fromV) (learn.star₂ z _ toV)

theorem learned_run (learn : Learned d f b B o L)
    (no : ¬ bridge d Q B (3*B+o.1) o.2.1) (arc : ∀ i < B, d (Q i) (Q (i+1)) ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B)
    (sameRun : ∀ t, i ≤ t → t ≤ j → tag d f b B o (Q t) = tag d f b B o (Q i)) :
    L (Q i) (Q j) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    rw [eq]
    exact learn.refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
      exact learn.refl _
    have ij : i ≤ j := by omega
    have before := ih ij (by omega) (fun t ht ht' ↦ sameRun t ht (by omega))
    have agree := (sameRun j ij (by omega)).trans (sameRun (j+1) hij le_rfl).symm
    exact learn.trans _ _ _ before (learned_arc learn no hj (arc j hj) agree)

end
end ShortcutCore

end

-- TrialCost.lean
section

/-!
# Mean query budget on the joint sample space

First balls are bounded by counting all vertices at each sampled column.
Second balls are bounded by eligibility and distance in the original graph.
For each row we count possible internal incidences using the actual second
labels. The final estimate assumes only the deterministic query account from
the simultaneous breadth-first searches and the listing procedure.
-/

namespace ShortcutCore
open Finset
open scoped Classical
noncomputable section
variable {V Ω : Type*}

theorem mean_sum {U : Finset Ω} {w : Ω → ℝ} (P : Finset V) (g : V → Ω → ℝ) :
    mean U w (fun o => ∑ v ∈ P, g v o) = ∑ v ∈ P, mean U w (g v) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem mean_times (U : Finset Ω) (w : Ω → ℝ) (c : ℝ) (g : Ω → ℝ) :
    mean U w (fun o => c * g o) = c * mean U w g := by
  unfold mean
  rw [mul_sum]
  apply sum_congr rfl
  intro o _
  ring

variable {X : Finset V} {B : ℕ} {p q k : ℝ}

section Weights
variable [DecidableEq V]

theorem expect_times (p : ℝ) (X : Finset V) (c : ℝ) (g : Finset V → ℝ) :
    expectation p X (fun Z => c * g Z) = c * expectation p X g := by
  exact mean_times _ _ _ _

theorem expect_bound (X : Finset V) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Finset V → ℝ} {c : ℝ} (h : ∀ Z, f Z ≤ c) : expectation p X f ≤ c := by
  calc
    _ ≤ expectation p X (fun _ => c) := by
      exact sum_le_sum (fun Z _ ↦ mul_le_mul_of_nonneg_left (h Z) (mass_nonneg hp hp' X Z))
    _ = c := const_expectation _ _ _

/-- A score ignoring the second threshold. -/
theorem average_bound (par : TrialParameters X B k p q) {c : ℝ}
    (g : ℕ → Finset V → Finset V → ℝ)
    (bound : ∀ t < B, expectation p X (fun Z => expectation q X (g t Z)) ≤ c) :
    mean (outcomes X B) (weight p q X B) (fun o => g o.1 o.2.1 o.2.2.1) ≤ c := by
  have pos := par.positive
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)^2 by positivity)
  rw [joint_sum X pos]
  calc
    _ ≤ ∑ _ ∈ range B, B*c := by
      refine sum_le_sum ?_
      intro t ht
      simp only [sum_const,card_range,nsmul_eq_mul,expect_times]
      exact mul_le_mul_of_nonneg_left (bound t (mem_range.mp ht)) (by positivity)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

/-- Conditional on both thresholds and Z, integrate the W coins first. -/
theorem conditional_bound (par : TrialParameters X B k p q) {c : ℝ}
    (g : Outcome V → ℝ)
    (bound : ∀ t < B, ∀ Z, ∀ s < B, expectation q X (fun W => g (t,Z,W,s)) ≤ c) :
    mean (outcomes X B) (weight p q X B) g ≤ c := by
  have pos := par.positive
  apply le_of_mul_le_mul_left _ (show 0 < (B:ℝ)^2 by positivity)
  rw [joint_sum X pos]
  calc
    _ ≤ ∑ _ ∈ range B, B*c := by
      refine sum_le_sum ?_
      intro t ht
      apply expect_bound X par.ppos.le par.pone
      intro Z
      unfold expectation
      simp only [mul_sum]
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ range B, c := by
          exact sum_le_sum (fun s hs ↦ bound t (mem_range.mp ht) Z s (mem_range.mp hs))
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

end Weights

/-- One direction at a vertex v. -/
def visitCharge (X : Finset V) (d : Dist V) (B : ℕ) (v : V) (o : Outcome V) :=
  sampleScore X (fun x =>
    oneIf (x ∈ X.filter (fun z => d z v ≤ 2*B) ∧ eligible d B (3*B+o.1) v o.2.1 x)) o.2.2.1

/-- Both directions of searches. P is the entire vertex set. -/
def firstBalls (P X : Finset V) (o : Outcome V) :=
  2*(P.card:ℝ) * sampleScore X (fun _ => 1) o.2.1

def secondBalls (P X : Finset V) (d : Dist V) (B : ℕ) (o : Outcome V) :=
  ∑ v ∈ P, (visitCharge X d B v o + visitCharge X (revD d) B v o)

section Visits
variable [DecidableEq V]

theorem firstBalls_mean (par : TrialParameters X B k p q) (P : Finset V) :
    mean (outcomes X B) (weight p q X B) (firstBalls P X) ≤ 2*P.card*k := by
  apply average_bound par (fun _ Z _ => 2*(P.card:ℝ) * sampleScore X (fun _ => 1) Z)
  intro t _
  rw [show (fun Z => expectation q X fun _ => 2*(P.card:ℝ)*sampleScore X (fun _ => 1) Z) =
      (fun Z => 2*(P.card:ℝ)*sampleScore X (fun _ => 1) Z) by
        funext Z; exact const_expectation q X _]
  rw [expect_times,sampleScore_mean]
  simp [par.first]

theorem visitCharge_mean (par : TrialParameters X B k p q) (d : Dist V) (v : V) :
    mean (outcomes X B) (weight p q X B) (visitCharge X d B v) ≤ k := by
  let A := X.filter (fun z => d z v ≤ 2*B)
  apply average_bound par (fun t Z =>
    sampleScore X (fun x => oneIf (x ∈ A ∧ eligible d B (3*B+t) v Z x)))
  intro t _
  apply le_of_mul_le_mul_left _ par.ppos
  rw [← par.ratio]
  exact second_visits_mean par.ppos par.pone par.qpos.le (show A ⊆ X from filter_subset _ _)
    (Nat.le_add_right _ _) (fun _ hz ↦ (mem_filter.mp hz).2)

theorem secondBalls_mean (par : TrialParameters X B k p q) (d : Dist V) (P : Finset V) :
    mean (outcomes X B) (weight p q X B) (secondBalls P X d B) ≤ 2*P.card*k := by
  unfold secondBalls
  rw [mean_sum P (fun v o => visitCharge X d B v o + visitCharge X (revD d) B v o)]
  calc
    _ ≤ ∑ _ ∈ P, (k+k) := by
      apply sum_le_sum
      intro v _
      rw [mean_plus]
      exact add_le_add (visitCharge_mean par d v) (visitCharge_mean par (revD d) v)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end Visits


/-- For two pivots in the same class the two searches use one region,
so their distance tables agree when arguments and direction are reversed. -/
def consistent (d : Dist V) (f b : Restricted V) (B : ℕ) :=
  ∀ t < B, ∀ Z x z, valid d (3*B+t) Z x → valid d (3*B+t) Z z →
    same d (3*B+t) Z x z → f t Z x z = b t Z z x

theorem consistent_swap {d : Dist V} {f b : Restricted V} (h : consistent d f b B) :
    consistent d b f B :=
  fun t ht Z x z hx hz m ↦ (h t ht Z z x hz hx (same_symm m)).symm

/-- Candidate incidences at a row. d always defines the first classes.
Swap f and b when counting outgoing incidences. -/
def possible (d : Dist V) (f : Restricted V) (B t : ℕ)
    (Z : Finset V) (y z : V) : Prop :=
  valid d (3*B+t) Z z ∧ same d (3*B+t) Z z y ∧ f t Z z y ≤ 1

def keepArc (d : Dist V) (f b : Restricted V) (B t : ℕ) (Z : Finset V)
    (s : ℕ) (y : V) (W : Finset V) (z : V) : Prop :=
  tag d f b B (t,Z,W,s) z = tag d f b B (t,Z,W,s) y ∧
  secondValid d f b B (t,Z,W,s) y

def arcCharge (X : Finset V) (d : Dist V) (f b : Restricted V) (B : ℕ)
    (y : V) (o : Outcome V) : ℝ :=
  ∑ z ∈ X.filter (possible d f B o.1 o.2.1 y),
    oneIf (keepArc d f b B o.1 o.2.1 o.2.2.2 y o.2.2.1 z)

def internalArcs (Y X : Finset V) (d : Dist V) (f b : Restricted V) (B : ℕ)
    (o : Outcome V) :=
  ∑ y ∈ Y, (arcCharge X d f b B y o + arcCharge X d b f B y o)

variable {d : Dist V} {f b : Restricted V}

/-- Elimination among the actual final labels, including the case when W
also contains pivots in other first classes. -/
theorem final_pair_rule (h : consistent d f b B) {t : ℕ} (ht : t < B)
    (X Z : Finset V) (s : ℕ) (y : V) :
    PairRule (X.filter (possible d f B t Z y)) (keepArc d f b B t Z s y) := by
  intro x hx z hz _
  obtain ⟨vx,xy,ax⟩ := (mem_filter.mp hx).2
  obtain ⟨vz,zy,az⟩ := (mem_filter.mp hz).2
  have xz := same_trans xy (same_symm zy)
  by_cases near : f t Z x z ≤ B+s
  · right
    rintro W hw ⟨eq,good⟩
    have zx : (tag d f b B (t,Z,W,s) x).2.2.2 z := by
      have dist : b t Z z x ≤ B+s := by rw [← h t ht Z x z vx vz xz]; exact near
      exact ⟨⟨hw,vz,same_symm xz⟩,dist⟩
    rw [eq] at zx
    exact good ⟨z,⟨⟨hw,vz,zy⟩,show f t Z z y ≤ B+s by omega⟩,zx⟩
  · left
    rintro W hw ⟨eq,_⟩
    have reach : (tag d f b B (t,Z,W,s) y).2.2.1 x :=
      ⟨⟨hw,vx,xy⟩,show f t Z x y ≤ B+s by omega⟩
    rw [← eq] at reach
    exact near reach.2

variable [DecidableEq V]

theorem arcCharge_mean (par : TrialParameters X B k p q) (h : consistent d f b B) (y : V) :
    mean (outcomes X B) (weight p q X B) (arcCharge X d f b B y) ≤ 1/q := by
  refine conditional_bound par (arcCharge X d f b B y) ?_
  intro t ht Z s _
  unfold arcCharge
  change expectedCount q X (X.filter (possible d f B t Z y)) (keepArc d f b B t Z s y) ≤ 1/q
  apply (le_div_iff₀ par.qpos).mpr
  rw [mul_comm]
  have rule := final_pair_rule h ht X Z s y
  exact elimination par.qpos par.qone (filter_subset (possible d f B t Z y) X) rule

theorem internalArcs_mean (par : TrialParameters X B k p q)
    (h : consistent d f b B) (Y : Finset V) :
    mean (outcomes X B) (weight p q X B) (internalArcs Y X d f b B) ≤ 2*Y.card/q := by
  unfold internalArcs
  rw [mean_sum Y (fun y o => arcCharge X d f b B y o + arcCharge X d b f B y o)]
  calc
    _ ≤ ∑ _ ∈ Y, (1/q+1/q) := by
      apply sum_le_sum
      intro y _
      rw [mean_plus]
      exact add_le_add (arcCharge_mean par h y) (arcCharge_mean par (consistent_swap h) y)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv]; ring

end
end ShortcutCore

end

-- ConciseBounds.lean
section

/-!
# Checks for the concise manuscript

Uses the finite probability model in TrialDistribution.
The cost input counts visits and listed arcs. The deterministic search
implementation and the construction of the input tables are hypotheses.
The last two results check deterministic growth and the cutoff arithmetic.
-/
namespace ShortcutCore.Concise
open Finset
open scoped Classical
noncomputable section
variable {V Ω : Type*}

theorem arc_allowance {a m N k q : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (haN : a ≤ N) (hmN : m ≤ N) (hq : 0 < q)
    (scale : min m a ≤ 8*k^3) (qeq : q*m = k*k) (mp : 0 < m) :
    2*a/q ≤ 16*N*k := by
  have h : a*m ≤ N*(8*k^3) := by
    have nn := ha.trans haN
    have mid : a*m ≤ N*min m a := by
      rcases le_total m a with h | h
      · rw [min_eq_left h]
        exact mul_le_mul_of_nonneg_right haN hm
      · rw [min_eq_right h,mul_comm a m]
        exact mul_le_mul_of_nonneg_right hmN ha
    exact mid.trans (mul_le_mul_of_nonneg_left scale nn)
  apply (div_le_iff₀ hq).mpr
  apply le_of_mul_le_mul_right _ mp
  rw [mul_assoc (16*N*k),qeq]
  linarith

theorem cap_probability {U : Finset Ω} {w cost : Ω → ℝ} {unit : ℝ}
    (hw : ∀ o ∈ U, 0 ≤ w o) (hcost : ∀ o ∈ U, 0 ≤ cost o)
    (hu : 0 < unit) (h : mean U w cost ≤ 20*unit) :
    mean U w (fun o => oneIf (80*unit < cost o)) ≤ 1/4 := by
  have main : (80*unit) * mean U w (fun o => oneIf (80*unit < cost o))
      ≤ mean U w cost := by
    unfold mean
    rw [mul_sum]
    refine sum_le_sum ?_
    intro o ho
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw o ho)
    by_cases high : 80*unit < cost o
    · simpa [oneIf,high] using high.le
    · simpa [oneIf,high] using hcost o ho
  apply le_of_mul_le_mul_left _ (show 0 < 80*unit by positivity)
  linarith

theorem capped_progress {U : Finset Ω} {w cuts abort dist : Ω → ℝ} {B k : ℝ}
    (hw : ∀ o ∈ U, 0 ≤ w o) (hw1 : ∑ o ∈ U, w o = 1)
    (hk : 1/2 ≤ k) (hB : B = 64*k)
    (walk : ∀ o ∈ U, dist o ≤ 1+2*cuts o + B*abort o)
    (changesBound : mean U w cuts ≤ 12*k) (abortBound : mean U w abort ≤ 1/4) :
    mean U w dist ≤ 3*B/4 := by
  have core : mean U w dist ≤ 1 + 2 * mean U w cuts + B * mean U w abort := by
    unfold mean
    conv_rhs => lhs; lhs; rw [← hw1]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro o ho
    linarith [mul_le_mul_of_nonneg_left (walk o ho) (hw o ho)]
  have nb : 0 ≤ B := by linarith
  linarith [mul_le_mul_of_nonneg_left abortBound nb]

theorem join_runs {C : Type*} [DecidableEq C] (label : ℕ → C) (B : ℕ) (D : Dist ℕ)
    (zero : D 0 0 = 0) (tri : ∀ i j l, D i l ≤ D i j + D j l)
    (arcs : ∀ i < B, D i (i+1) ≤ 1)
    (short : ∀ i j, i ≤ j → j ≤ B →
      (∀ t, i ≤ t → t ≤ j → label t = label i) → D i j ≤ 1) :
    D 0 B ≤ 1+2*cutsAt label B := by
  have prefixRun : ∀ j ≤ B, ∃ i ≤ j,
      D 0 i ≤ 2*cutsAt label j ∧ (∀ t, i ≤ t → t ≤ j → label t = label i) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0,le_rfl,by omega,?_⟩
      intro t _ ht
      rw [show t = 0 by omega]
    | succ j ih =>
      intro hj
      obtain ⟨i,hij,reach,run⟩ := ih (by omega)
      by_cases eq : label j = label (j+1)
      · refine ⟨i,by omega,?_,?_⟩
        · simpa [cutsAt,sum_range_succ,eq] using reach
        · intro t ht hl
          by_cases tj : t ≤ j
          · exact run t ht tj
          · rw [show t = j+1 by omega,← eq]
            exact run j hij le_rfl
      · refine ⟨j+1,le_rfl,?_,?_⟩
        · have r₁ := short i j hij (by omega) run
          have r₂ := arcs j (by omega)
          have r₃ := tri 0 i j
          have r₄ := tri 0 j (j+1)
          have step : cutsAt label (j+1) = cutsAt label j + 1 := by
            simp [cutsAt, sum_range_succ,eq]
          omega
        · intro t ht hl
          rw [show t = j+1 by omega]
  obtain ⟨i,hi,reach,run⟩ := prefixRun B le_rfl
  have h := short i B hi le_rfl run
  have t := tri 0 i B
  omega


variable {X P Y : Finset V} {d : Dist V} {f b : Restricted V}
variable {B : ℕ} {p q k : ℝ} {Q : ℕ → V}
variable {L : V → V → Prop} {D : Dist V} {o : Outcome V}

theorem completed_walk (path : DirectedSegment d Q B)
    (arc : ∀ i < B, d (Q i) (Q (i+1)) ≤ 1) (ho : o ∈ outcomes X B)
    (learn : Learned d f b B o L) (imp : Improvement d D)
    (installed : ∀ u v, L u v → D u v ≤ 1) :
    (D (Q 0) (Q B) : ℝ) ≤ 1+2*totalScore X d f b Q B o := by
  by_cases bridgeFound : bridge d Q B (3*B+o.1) o.2.1
  · obtain ⟨x,hx,i,hi,j,hj,u,v⟩ := bridgeFound
    have ht := mem_range.mp (mem_product.mp ho).1
    obtain ⟨a,c⟩ := star_bridge path (T := 3*B+o.1) (by omega) hi hj u v
    have one := installed (Q 0) (Q B) (learn.trans _ x _
      (learn.back₁ x hx _ a) (learn.star₁ x hx _ c))
    have small : (D (Q 0) (Q B) : ℝ) ≤ 1 := by exact_mod_cast one
    linarith [total_nonneg X d f b Q B o]
  · let lab := fun i => tag d f b B o (Q i)
    have steps := join_runs lab B (fun i j => D (Q i) (Q j)) (imp.zero _)
      (fun _ _ _ ↦ imp.triangle _ _ _) (fun i hi ↦ (imp.old _ _).trans (arc i hi))
      (fun _ _ hij hj run ↦ installed _ _ (learned_run learn bridgeFound arc hij hj run))
    have step : (D (Q 0) (Q B) : ℝ) ≤ 1+2*(cutsAt lab B:ℝ) := by exact_mod_cast steps
    have cuts : (cutsAt lab B:ℝ) ≤ totalScore X d f b Q B o := tag_cuts ho bridgeFound f b
    linarith

variable [DecidableEq V]

/-- The count in an uncapped trial is dominated by ball visits and listed incidences. -/
def allowance (P X Y : Finset V) (d : Dist V) (f b : Restricted V) (B : ℕ)
    (o : Outcome V) : ℝ :=
   firstBalls P X o + secondBalls P X d B o + internalArcs Y X d f b B o

theorem visit_budget (par : TrialParameters X B k p q)
    (cols : X ⊆ P) (rows : Y ⊆ P)
    (scale : min (X.card:ℝ) Y.card ≤ 8*k^3)
    (tables : consistent d f b B) (cost : Outcome V → ℝ)
    (account : ∀ o ∈ outcomes X B, cost o ≤ allowance P X Y d f b B o) :
    mean (outcomes X B) (weight p q X B) cost ≤ 20*((P.card:ℝ)*k) := by
  have c : (X.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card cols
  have a : (Y.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card rows
  have m : 0 < (X.card:ℝ) := by
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos par.ppos.le hn
    linarith [par.kmin,par.first]
  have qm : q * X.card = k*k := by rw [par.ratio,mul_right_comm,par.first]
  have allowed := arc_allowance (by positivity) m.le a c par.qpos scale qm m
  have edges := (internalArcs_mean par tables Y).trans allowed


  refine (mean_mono (fun o _ ↦ weight_nonneg par o) account).trans ?_
  unfold allowance
  rw [mean_plus,mean_plus]
  linarith [firstBalls_mean par P, secondBalls_mean par d P]

theorem segment_progress {p q k unit : ℝ} (par : TrialParameters X B k p q)
    (path : DirectedSegment d Q B) (arc : ∀ i < B, d (Q i) (Q (i+1)) ≤ 1)
    (start : d (Q 0) (Q 0) = 0)
    (fs : Searches d f Q B) (bs : Searches (revD d) b (revQ Q B) B)
    (cost : Outcome V → ℝ) (hu : 0 < unit) (hc : ∀ o ∈ outcomes X B, 0 ≤ cost o)
    (budget : mean (outcomes X B) (weight p q X B) cost ≤ 20*unit)
    (next : Outcome V → Dist V) (imp : ∀ o ∈ outcomes X B, Improvement d (next o))
    (success : ∀ o ∈ outcomes X B, cost o ≤ 80*unit →
      ∃ L, Learned d f b B o L ∧ ∀ u v, L u v → next o u v ≤ 1) :
    mean (outcomes X B) (weight p q X B) (fun o => ↑(next o (Q 0) (Q B))) ≤
        3*(B:ℝ)/4 := by
  have nonneg := fun o (_ : o ∈ outcomes X B) ↦ weight_nonneg par o
  have cap := cap_probability nonneg hc hu budget
  have score := totalScore_bound par path fs bs
  refine capped_progress nonneg (weight_total par) par.kmin par.scale ?_ score cap
  intro o ho
  by_cases high : 80*unit < cost o
  · have short := (imp o ho).old (Q 0) (Q B)
    have len := path.forward (Q 0) 0 B (Nat.zero_le _) le_rfl
    have l : ((next o (Q 0) (Q B)) : ℝ) ≤ (B:ℝ) := by
      exact_mod_cast (show next o (Q 0) (Q B) ≤ B by omega)
    simp only [oneIf,if_pos high,mul_one]
    linarith [total_nonneg X d f b Q B o]
  · obtain ⟨L,learn,installed⟩ := success o ho (le_of_not_gt high)
    simp only [oneIf,if_neg high,mul_zero,add_zero]
    exact completed_walk path arc ho learn (imp o ho) installed

theorem joint_segment (par : TrialParameters X B k p q)
    (cols : X ⊆ P) (rows : Y ⊆ P)
    (scale : min (X.card:ℝ) Y.card ≤ 8*k^3)
    (tables : consistent d f b B)
    (Q : ℕ → V) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (arc : ∀ i < B, d (Q i) (Q (i+1)) ≤ 1) (start : d (Q 0) (Q 0) = 0)
    (fs : Searches d f Q B) (bs : Searches (revD d) b (revQ Q B) B)
    (cost : Outcome V → ℝ) (hc : ∀ o ∈ outcomes X B, 0 ≤ cost o)
    (account : ∀ o ∈ outcomes X B, cost o ≤ allowance P X Y d f b B o)
    (next : Outcome V → Dist V) (imp : ∀ o ∈ outcomes X B, Improvement d (next o))
    (success : ∀ o ∈ outcomes X B, cost o ≤ 80*((P.card:ℝ)*k) →
      ∃ R, Learned d f b B o R ∧ ∀ u v, R u v → next o u v ≤ 1) :
    mean (outcomes X B) (weight p q X B) (fun o => ↑(next o (Q 0) (Q B))) ≤
        3*(B:ℝ)/4 := by
  have kp : 0 < k := by linarith [par.kmin]
  have nx : (X.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card cols
  have np : 0 < (P.card:ℝ) := by
    by_contra! small
    have := mul_nonpos_of_nonneg_of_nonpos par.ppos.le (nx.trans small)
    linarith [par.first]
  have budget := visit_budget par cols rows scale tables cost account
  exact segment_progress par (segment_of_arcs triangle arc) arc start fs bs cost
    (by positivity) hc budget next imp success


omit [DecidableEq V] in
/-- At a failed check an outgoing arc has its tail in F and its head outside.
The new shortcuts make every vertex of F reachable in one step, hence
also the head of that arc in two. -/
theorem check_growth (F G : Finset V) (edge : V → V → Prop) (dist : V → ℕ)
    (B : ℕ) (hb : 2 ≤ B) (cross : ∃ u ∈ F, ∃ v ∉ F, edge u v)
    (short : ∀ u ∈ F, dist u ≤ 1)
    (step : ∀ u v, edge u v → dist v ≤ dist u + 1)
    (found : ∀ v, dist v ≤ B → v ∈ G) :
    F.card < G.card := by
  obtain ⟨u,hu,v,hv,uv⟩ := cross
  apply card_lt_card
  constructor
  · exact fun x hx ↦ found x ((short x hx).trans (by omega))
  · intro sub
    have h := step u v uv
    have h1 := short u hu
    exact hv (sub (found v (by omega)))

/-- Conditional on entry to the last stage, the final negative search
can be charged with the positive searches, without a second logarithm. -/
theorem last_stage {K L H beta t : ℝ}
    (hk : 0 < K) (hl : 0 ≤ L) (greedy : beta ≤ 2*K^3)
    (cut : K^2*L + 2 ≤ H) (entered : H ≤ beta + 1)
    (count : H*(t-1) ≤ beta) (ht : 1 ≤ t) :
    L ≤ 2*K ∧ L*t ≤ 4*K ∧ K*L^2*t ≤ 4*K^2*L := by
  have kk : 0 < K^2 := by positivity
  have small : L ≤ 2*K := by
    apply le_of_mul_le_mul_left _ kk
    linarith
  have h := mul_le_mul_of_nonneg_right cut (sub_nonneg.mpr ht)
  have n : L*(t-1) ≤ 2*K := by
    apply le_of_mul_le_mul_left _ kk
    linarith
  have total : L*t ≤ 4*K := by linarith
  exact ⟨small,total,by linarith [mul_le_mul_of_nonneg_left total (mul_nonneg hk.le hl)]⟩

end
end ShortcutCore.Concise

end

-- InducedDistances.lean
section

/-!
# Directed distances and the enlarged regions

An induced graph keeps exactly the arcs whose two endpoints lie in the
specified region. Distances are the least walk lengths clipped at a common
cap. A cap strictly above 5B leaves every lookup in the trial unchanged.
The main result instantiates the table hypotheses of joint_segment.
-/

namespace ShortcutCore.Concise
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G H : V → V → Prop} {u v w : V} {m n : ℕ}

inductive WalkOf (G : V → V → Prop) : V → V → ℕ → Prop
  | stay (x) : WalkOf G x x 0
  | step {x y z n} : WalkOf G x y n → G y z → WalkOf G x z (n+1)

theorem WalkOf.append (a : WalkOf G u v m) (b : WalkOf G v w n) :
    WalkOf G u w (m+n) := by
  induction b with
  | stay => exact a
  | step _ e ih => exact .step ih e

theorem WalkOf.lift (a : WalkOf G u v n) (incl : ∀ x y, G x y → H x y) :
    WalkOf H u v n := by
  induction a with
  | stay => exact .stay _
  | step _ e ih => exact .step ih (incl _ _ e)

theorem hasBound (G : V → V → Prop) (C : ℕ) (x y : V) :
    ∃ n, C ≤ n ∨ WalkOf G x y n := ⟨C,.inl le_rfl⟩

def distance (G : V → V → Prop) (C : ℕ) : Dist V :=
  fun x y => Nat.find (hasBound G C x y)

variable {C : ℕ}

theorem dist_spec (G : V → V → Prop) (C : ℕ) (u v : V) :
    C ≤ distance G C u v ∨ WalkOf G u v (distance G C u v) :=
  Nat.find_spec (hasBound G C u v)

theorem dist_le (h : C ≤ n ∨ WalkOf G u v n) : distance G C u v ≤ n :=
  Nat.find_min' (hasBound G C u v) h

theorem dist_zero (G : V → V → Prop) (C : ℕ) (u : V) :
    distance G C u u = 0 :=
  Nat.eq_zero_of_le_zero (dist_le (.inr (.stay _)))

theorem dist_arc (e : G u v) : distance G C u v ≤ 1 :=
  dist_le (.inr (.step (.stay _) e))

theorem dist_triangle (G : V → V → Prop) (C : ℕ) (u v w : V) :
    distance G C u w ≤ distance G C u v + distance G C v w := by
  apply dist_le
  rcases dist_spec G C u v with large|hu
  · exact .inl (by omega)
  rcases dist_spec G C v w with large|hv
  · exact .inl (by omega)
  exact .inr (hu.append hv)

theorem dist_mono (incl : ∀ x y, G x y → H x y) (C : ℕ) (u v : V) :
    distance H C u v ≤ distance G C u v := by
  exact dist_le ((dist_spec G C u v).imp_right (fun p ↦ p.lift incl))

variable {B : ℕ} {Q : ℕ → V} {T : ℕ} {Z : Finset V} {d : Dist V}

theorem same_region (h : same d T Z u v) :
    enlarged d B T Z u = enlarged d B T Z v := by
  ext y
  unfold enlarged
  refine forall_congr' (fun x ↦ forall_congr' (fun hx ↦ ?_))
  obtain ⟨f,b⟩ := h x hx
  unfold allows
  omega

def induced (G : V → V → Prop) (C B t : ℕ) (Z : Finset V) (x u v : V) : Prop :=
  enlarged (distance G C) B (3*B+t) Z x u ∧
  enlarged (distance G C) B (3*B+t) Z x v ∧ G u v

def forwardTable (G : V → V → Prop) (C B : ℕ) : Restricted V :=
  fun t Z x v => distance (induced G C B t Z x) C x v

def backwardTable (G : V → V → Prop) (C B : ℕ) : Restricted V :=
  fun t Z x v => distance (induced G C B t Z x) C v x

theorem tables_agree (G : V → V → Prop) (C B : ℕ) :
    consistent (distance G C) (forwardTable G C B) (backwardTable G C B) B := by
  intro t _ Z x z _ _ sameClass
  have eq : induced G C B t Z x = induced G C B t Z z := by
    funext a b
    unfold induced
    rw [same_region (B:=B) sameClass]
  unfold forwardTable backwardTable
  rw [eq]

theorem forward_search (arc : ∀ i < B, G (Q i) (Q (i+1))) (C : ℕ) :
    Searches (distance G C) (forwardTable G C B) Q B := by
  constructor
  · intro t _ Z z i hi h1 h2
    have e : induced G C B t Z z (Q i) (Q (i+1)) := ⟨h1,h2,arc i hi⟩
    exact (dist_triangle _ C z (Q i) _).trans (Nat.add_le_add le_rfl (dist_arc e))
  · intro t _ Z x j _
    exact dist_mono (G:=induced G C B t Z x) (fun _ _ h ↦ h.2.2) C x _

theorem enlarged_rev (he : enlarged (revD d) B T Z u v) :
    enlarged d B T Z u v := fun x hx ↦ (he x hx).symm

theorem backward_search (arc : ∀ i < B, G (Q i) (Q (i+1))) (C : ℕ) :
    Searches (revD (distance G C)) (backwardTable G C B) (revQ Q B) B := by
  constructor
  · intro t _ Z z i hi h1 h2
    have edge : G (revQ Q B (i+1)) (revQ Q B i) := by
      unfold revQ
      rw [show B-i = B-(i+1)+1 by omega]
      exact arc _ (by omega)
    have e : induced G C B t Z z (revQ Q B (i+1)) (revQ Q B i) :=
      ⟨enlarged_rev h2,enlarged_rev h1,edge⟩
    unfold backwardTable
    have a := dist_triangle (induced G C B t Z z) C (revQ Q B (i+1)) (revQ Q B i) z
    have b := dist_arc (C:=C) e
    omega
  · intro t _ Z x j _
    exact dist_mono (G:=induced G C B t Z x) (fun _ _ h ↦ h.2.2) C _ x


variable [DecidableEq V]

/-- Lemma 11 for actual directed distances. The remaining deterministic
inputs are that the uncapped count is bounded by its allowance, the old
arcs are kept, and a completed trial installs its witnessed shortcuts. -/
theorem graph_segment {P X Y : Finset V} {k p q : ℝ}
    (par : TrialParameters X B k p q) (cols : X ⊆ P) (rows : Y ⊆ P)
    (scale : min (X.card:ℝ) Y.card ≤ 8*k^3)
    (arc : ∀ i < B, G (Q i) (Q (i+1)))
    (cost : Outcome V → ℝ) (hc : ∀ o ∈ outcomes X B, 0 ≤ cost o)
    (account : ∀ o ∈ outcomes X B,
      cost o ≤ allowance P X Y (distance G C) (forwardTable G C B) (backwardTable G C B) B o)
    (next : Outcome V → V → V → Prop)
    (keep : ∀ o ∈ outcomes X B, ∀ x y, G x y → next o x y)
    (installed : ∀ o ∈ outcomes X B, cost o ≤ 80*((P.card:ℝ)*k) →
      ∃ R, Learned (distance G C) (forwardTable G C B) (backwardTable G C B) B o R ∧
        ∀ x y, R x y → x = y ∨ next o x y) :
    mean (outcomes X B) (weight p q X B)
      (fun o => (distance (next o) C (Q 0) (Q B):ℝ)) ≤ 3*(B:ℝ)/4 := by
  refine joint_segment par cols rows scale (tables_agree G C B) Q
    (dist_triangle G C) (fun i hi ↦ dist_arc (arc i hi)) (dist_zero G C _)
    (forward_search arc C) (backward_search arc C) cost hc account
    (fun o ↦ distance (next o) C) ?_ ?_
  · intro o ho
    exact ⟨dist_zero _ C,dist_triangle _ C,dist_mono (keep o ho) C⟩
  · intro o ho within
    obtain ⟨R,hR,ins⟩ := installed o ho within
    refine ⟨R,hR,?_⟩
    intro x y h
    rcases ins x y h with rfl | e
    · rw [dist_zero]
      omega
    · exact dist_arc e

end
end ShortcutCore.Concise

end

-- GraphQueries.lean
section

/-!
# A simultaneous search layer

An input consists of an unknown digraph and the knowledge accumulated
so far. For a fixed row, OR queries on subsets of columns are available in
both directions. All arcs between vertices on the same side are known.
We return a graph of actual witnesses. Its definition only uses answers
to permitted queries, including in the presence of overlapping frontiers.
-/
namespace Oracle
open Finset
open scoped Classical
noncomputable section
abbrev Digraph (V : Type) := V → V → Prop
def Below {V : Type} (G H : Digraph V) := ∀ u v, G u v → H u v
def GraphOf {V : Type} (S : Set (V × V)) : Digraph V := fun u v => (u,v) ∈ S
def flip {V : Type} (G : Digraph V) : Digraph V := fun u v => G v u

variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X : Finset V} {G : I → Digraph V} {L : ℕ}

structure Access (Q : Set (I → Prop)) (P : I → Prop) (X : Finset V)
    (G : I → Digraph V) : Prop where
  incoming : ∀ y ∉ X, Group Q P X (fun i x => G i x y)
  outgoing : ∀ y ∉ X, Group Q P X (fun i x => G i y x)
  known : ∀ i, P i → ∀ j, P j → ∀ x y, (x ∈ X ↔ y ∈ X) → G i x y → G j x y

theorem Access.restrict {P' : I → Prop} (h : Access Q P X G)
    (sub : ∀ i, P' i → P i) : Access Q P' X G :=
  ⟨fun y hy => (h.incoming y hy).restrict (Subset.refl _) sub,
   fun y hy => (h.outgoing y hy).restrict (Subset.refl _) sub,
   fun i hi j hj => h.known i (sub _ hi) j (sub _ hj)⟩

theorem Access.rev (h : Access Q P X G) : Access Q P X (fun i => flip (G i)) :=
  ⟨h.outgoing,h.incoming,
    fun i hi j hj x y e => h.known i hi j hj y x e.symm⟩

theorem Group.addKnown {U : Finset V} {f : I → V → Prop} (h : Group Q P U f)
    (g : V → Prop) : Group Q P U (fun i v => f i v ∨ g v) := by
  intro D hd
  by_cases e : ∃ v ∈ D, g v
  · obtain ⟨v,hv,hg⟩ := e
    exact Can.done True fun _ _ => ⟨iff_of_true trivial ⟨v,hv,.inr hg⟩,zero_le_one⟩
  · apply (h D hd).congr
    exact fun _ _ => ⟨fun ⟨v,hv,a⟩ => ⟨v,hv,.inl a⟩,
      fun ⟨v,hv,a⟩ => ⟨v,hv,a.resolve_right (fun t => e ⟨v,hv,t⟩)⟩⟩

theorem Access.add (h : Access Q P X G) (H : Digraph V) :
    Access Q P X (fun i u v => G i u v ∨ H u v) := by
  refine ⟨fun y hy => (h.incoming y hy).addKnown (fun x => H x y),
    fun y hy => (h.outgoing y hy).addKnown (H y),?_⟩
  intro i hi j hj x y e
  exact Or.imp_left (h.known i hi j hj x y e)

def fronts (F : Finset (V × V)) (z u : V) := (z,u) ∈ F

variable [Fintype V]
def fresh (F T : Finset (V × V)) (H : Digraph V) :=
  T.filter fun t => ∃ u, (t.1,u) ∈ F ∧ H u t.2

def StepCert (F T : Finset (V × V)) (G H : Digraph V) : Prop :=
  Below H G ∧ ∀ z v, (z,v) ∈ fresh F T G → ∃ u, (z,u) ∈ F ∧ H u v


abbrev size (V : Type) [Fintype V] := Fintype.card V

theorem small (U : Finset V) (h : size V ≤ 2^L) : U.card ≤ 2^L :=
  (card_le_univ U).trans h

theorem smallPair (U : Finset (V × V)) (h : size V ≤ 2^L) : U.card ≤ 2^(L+L) := by
  apply (card_le_univ U).trans
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul h h

def rowFire (X : Finset V) (H : Digraph V) (s t : V × V) : Prop :=
  s.2 ∉ X ∧ t.2 ∈ X ∧ s.1 = t.1 ∧ H s.2 t.2

def colFire (X : Finset V) (F : Finset (V × V)) (H : Digraph V) (y : V) (t : V × V) : Prop :=
  y = t.2 ∧ ∃ u ∈ X, (t.1,u) ∈ F ∧ H u y

omit [Fintype V] in
theorem rowGroup (h : Access Q P X G) (T : Finset (V × V)) (s : V × V) :
    Group Q P T (fun i => rowFire X (G i) s) := by
  intro D _
  by_cases a : s.2 ∈ X
  · exact Can.done False fun i _ => ⟨iff_of_false id fun ⟨_,_,r⟩ => r.1 a,zero_le_one⟩
  let B := X.filter (fun u => (s.1,u) ∈ D)
  apply (h.outgoing _ a B (filter_subset _ _)).congr
  intro i _
  constructor
  · rintro ⟨u,hu,hu'⟩
    obtain ⟨hx,hd⟩ := mem_filter.mp hu
    exact ⟨(s.1,u),hd,a,hx,rfl,hu'⟩
  · rintro ⟨⟨z,u⟩,hd,_,hu,e,hu'⟩
    change s.1 = z at e
    subst z
    exact ⟨u,mem_filter.mpr ⟨hu,hd⟩,hu'⟩

omit [Fintype V] in
theorem columnGroup (h : Access Q P X G) (F T : Finset (V × V)) (y : V) (hy : y ∉ X) :
    Group Q P T (fun i => colFire X F (G i) y) := by
  intro D _
  let B := X.filter (fun u => ∃ z, (z,y) ∈ D ∧ (z,u) ∈ F)
  apply (h.incoming _ hy B (filter_subset _ _)).congr
  intro i _
  constructor
  · rintro ⟨u,hu,e⟩
    obtain ⟨hx,z,hd,hf⟩ := mem_filter.mp hu
    exact ⟨(z,y),hd,rfl,u,hx,hf,e⟩
  · rintro ⟨⟨z,v⟩,hd,eq,u,hu,hf,e⟩
    change y = v at eq
    subst v
    exact ⟨u,mem_filter.mpr ⟨hu,z,hd,hf⟩,e⟩

def goodEdge (H : Digraph V) (e : V × V) := H e.1 e.2
def markEdge (F : Finset (V × V)) (t e : V × V) := (t.1,e.1) ∈ F ∧ e.2 = t.2

theorem rowSweep [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (F T : Finset (V × V)) :
    Can Q P (fun i D =>
      Covered (hits F T (fun i => rowFire X (G i)) i) (goodEdge (G i)) (markEdge F) D)
      (fun i _ => (F.card:ℝ) + (2*(L:ℝ)+1)*(fresh F T (G i)).card) := by
  have hs := cover_report (U:=F) (l:=0) (fun i => rowFire X (G i))
      (fun i => goodEdge (G i)) (markEdge F) (smallPair T n)
      (fun x _ => rowGroup h T x) (by
        intro a ha b _
        apply Can.done (a.2,b.2)
        intro i hi
        refine ⟨⟨hi.2.2.2.2,?_,rfl⟩,by simp⟩
        rw [← hi.2.2.2.1]
        exact ha)
  apply hs.mono
  intro i _ D hd
  refine ⟨hd,?_⟩
  have sub : hits F T (fun i => rowFire X (G i)) i ⊆ fresh F T (G i) := by
    intro b hb
    obtain ⟨ht,s,hf,_,_,e,edge⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ht,s.2,by rw [←e]; exact hf,edge⟩
  have eq : (↑(L+L):ℝ)+1+↑(0:ℕ) = 2*L+1 := by push_cast; ring
  rw [eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

theorem columnSweep [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (F T : Finset (V × V)) (Y : Finset V) (hy : ∀ y ∈ Y, y ∉ X) :
    Can Q P (fun i D =>
      Covered (hits Y T (fun i => colFire X F (G i)) i) (goodEdge (G i)) (markEdge F) D)
      (fun i _ => (Y.card:ℝ) + (3*(L:ℝ)+1)*(fresh F T (G i)).card) := by
  have hs := cover_report (U:=Y) (l:=L) (fun i => colFire X F (G i))
      (fun i => goodEdge (G i)) (markEdge F) (smallPair T n)
      (fun y m => columnGroup h F T y (hy y m)) (by
        intro y ym b _
        let B := X.filter (fun u => (b.1,u) ∈ F)
        let P' := fun i => P i ∧ colFire X F (G i) y b
        have gt := (h.incoming y (hy y ym)).restrict (D:=B) (filter_subset _ _)
          (P':=P') fun _ a => a.1
        have ht : ∀ i, P' i → ∃ u ∈ B, G i u y := by
          rintro i ⟨_,_,u,hu,hf,e⟩
          exact ⟨u,mem_filter.mpr ⟨hu,hf⟩,e⟩
        apply (gt.find ht L (small B n)).map (fun u => (u,y))
        intro i hi u hu
        exact ⟨⟨hu.2,(mem_filter.mp hu.1).2,hi.2.1⟩,le_rfl⟩)
  apply hs.mono
  intro i _ D hd
  refine ⟨hd,?_⟩
  have sub : hits Y T (fun i => colFire X F (G i)) i ⊆ fresh F T (G i) := by
    intro b hb
    obtain ⟨ht,y,_,e,u,_,hf,edge⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ht,u,hf,by rw [←e]; exact edge⟩
  have eq : (↑(L+L):ℝ)+1+↑L = 3*L+1 := by push_cast; ring
  rw [eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

theorem step [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (F T : Finset (V × V)) :
    Can Q P (fun i => StepCert F T (G i))
      (fun i _ => (size V:ℝ) + (F.card:ℝ) + (5*(L:ℝ)+2)*(fresh F T (G i)).card) := by
  apply Can.byWitness
  intro i₀ h₀
  let Y := univ.filter (fun y => y ∉ X)
  apply (rowSweep h n F T).bind
  intro D
  apply ((columnSweep h n F T Y (by simp [Y])).restrict (fun _ u => u.1)).map
    (fun E a b => (a,b) ∈ D ∨ (a,b) ∈ E ∨ ((a ∈ X ↔ b ∈ X) ∧ G i₀ a b))
  intro i hi E he
  have hd := hi.2
  constructor
  · constructor
    · rintro a b (d|e|⟨same,edge⟩)
      · exact hd.1 _ d
      · exact he.1 _ e
      · exact h.known i₀ h₀ i hi.1 a b same edge
    · intro z v hv
      obtain ⟨ht,u,hf,edge⟩ := mem_filter.mp hv
      by_cases uv : u ∈ X ↔ v ∈ X
      · exact ⟨u,hf,.inr (.inr ⟨uv,h.known i hi.1 i₀ h₀ _ _ uv edge⟩)⟩
      by_cases ux : u ∈ X
      · have vy : v ∉ X := fun vx => uv (iff_of_true ux vx)
        obtain ⟨⟨x,y⟩,mem,mark,eq⟩ := he.2 (z,v)
          (mem_filter.mpr ⟨ht,v,by simp [Y,vy],rfl,u,ux,hf,edge⟩)
        change y = v at eq
        subst y
        exact ⟨x,mark,.inr (.inl mem)⟩
      · have vx : v ∈ X := by_contra fun vy => uv (iff_of_false ux vy)
        obtain ⟨⟨x,y⟩,mem,mark,eq⟩ := hd.2 (z,v)
          (mem_filter.mpr ⟨ht,(z,u),hf,ux,vx,rfl,edge⟩)
        change y = v at eq
        subst y
        exact ⟨x,mark,.inl mem⟩
  · have le : (Y.card:ℝ) ≤ size V := by exact_mod_cast card_le_univ Y
    linarith

end
end Oracle

end

-- Balls.lean
section

/-!
# Exact queried balls in prescribed induced subgraphs

A search returns a subgraph of the unknown graph. Its distances from
each pivot are exact out to the required radius, including in overlapping
induced subgraphs. The last frontier is credited in the induction.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Z : Finset V} {G : I → Digraph V} {L C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V}

theorem Below.trans (h : Below H J) (g : Below J K) : Below H K :=
  fun x y e => g _ _ (h x y e)

theorem Below.rev (h : Below H J) : Below (flip H) (flip J) :=
  fun x y => h y x

def subG (H : Digraph V) (U : V → V → Prop) (z : V) : Digraph V :=
  fun x y => U z x ∧ U z y ∧ H x y

abbrev δ (H : Digraph V) (U : V → V → Prop) (C : ℕ) (z v : V) :=
  distance (subG H U z) C z v

theorem subG_mono (h : Below H J) (U : V → V → Prop) (z : V) :
    Below (subG H U z) (subG J U z) :=
  fun _ _ e => ⟨e.1,e.2.1,h _ _ e.2.2⟩

theorem δ_mono (h : Below H J) (U : V → V → Prop) (C : ℕ) (z v : V) :
    δ J U C z v ≤ δ H U C z v := dist_mono (subG_mono h U z) C _ _

theorem reverseWalk (h : WalkOf H u v r) : WalkOf (flip H) v u r := by
  induction h with
  | stay => exact .stay _
  | step _ e ih =>
    rw [Nat.add_comm]
    exact WalkOf.append (WalkOf.step (WalkOf.stay _) e) ih

theorem distance_flip (H : Digraph V) (C : ℕ) (u v : V) :
    distance (flip H) C u v = distance H C v u := by
  apply le_antisymm
  · exact dist_le ((dist_spec H C v u).imp_right reverseWalk)
  · exact dist_le ((dist_spec (flip H) C u v).imp_right reverseWalk)

theorem δ_flip (H : Digraph V) (U : V → V → Prop) (C : ℕ) (u v : V) :
    δ (flip H) U C u v = distance (subG H U u) C v u := by
  have e : subG (flip H) U u = flip (subG H U u) := by
    ext a b
    simp only [subG,flip]
    tauto
  unfold δ
  rw [e,distance_flip]

theorem dist_short (h : distance H C u v ≤ r) (lt : r < C) :
    WalkOf H u v (distance H C u v) :=
  (dist_spec _ _ _ _).resolve_left (by omega)

theorem zero_eq (h : distance H C u v = 0) (pos : 0 < C) : u = v := by
  have a := dist_short h.le pos
  rw [h] at a
  cases a
  rfl

theorem lastArc (h : distance H C u v = r+1) (lt : r+1 < C) :
    ∃ a, distance H C u a = r ∧ H a v := by
  have a := dist_short h.le lt
  rw [h] at a
  cases a with
  | @step w _ _ prev edge =>
    have b := dist_le (C:=C) (Or.inr prev)
    have c := dist_arc (C:=C) edge
    have t := dist_triangle H C u w v
    exact ⟨w,by omega,edge⟩

def Balls (H J : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) : Prop :=
  Below J H ∧ ∀ z ∈ Z, ∀ v, δ H U C z v ≤ r → δ J U C z v = δ H U C z v

theorem Balls.extend (b : Balls H J Z U C r) (m : Below J K) (s : Below K H) :
    Balls H K Z U C r := by
  refine ⟨s, fun z hz v hv => le_antisymm ?_ (δ_mono s _ _ _ _)⟩
  exact (δ_mono m U C z v).trans_eq (b.2 z hz v hv)

theorem Balls.test (b : Balls H J Z U C r) (hz : z ∈ Z) {s : ℕ} (hs : s ≤ r) :
    δ J U C z v ≤ s ↔ δ H U C z v ≤ s := by
  refine ⟨fun h => (δ_mono b.1 _ _ _ _).trans h, fun h => ?_⟩
  rw [b.2 _ hz _ (h.trans hs)]
  exact h

variable [Fintype V]

def ball (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) :=
  univ.filter fun t : V × V => t.1 ∈ Z ∧ δ H U C t.1 t.2 ≤ r

def front (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) :=
  univ.filter fun t : V × V => t.1 ∈ Z ∧ δ H U C t.1 t.2 = r

def todo (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) :=
  univ.filter fun t : V × V => t.1 ∈ Z ∧ U t.1 t.2 ∧ r < δ H U C t.1 t.2

theorem front_subset : front H Z U C r ⊆ ball H Z U C r := by
  intro a ha
  obtain ⟨_,hz,d⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_univ _,hz,d.le⟩

theorem front_card (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) :
    (ball H Z U C (r+1)).card = (ball H Z U C r).card + (front H Z U C (r+1)).card := by
  have eq : ball H Z U C (r+1) = ball H Z U C r ∪ front H Z U C (r+1) := by
    ext a
    simp only [ball,front,mem_filter,mem_univ,true_and,mem_union]
    grind
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro a ha hb
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le (mem_filter.mp ha).2.2)) (mem_filter.mp hb).2.2

theorem Balls.front_eq (b : Balls H J Z U C r) : front J Z U C r = front H Z U C r := by
  ext a
  simp only [front,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hz,d⟩
    have le := (δ_mono b.1 U C a.1 a.2).trans d.le
    exact ⟨hz,(b.2 _ hz _ le).symm.trans d⟩
  · exact fun ⟨hz,d⟩ => ⟨hz,(b.2 _ hz _ d.le).trans d⟩

theorem Balls.fresh_eq (b : Balls H J Z U C r) (start : ∀ z ∈ Z, U z z)
    (cap : r+1 < C) :
    fresh (front J Z U C r) (todo J Z U C r) H = front H Z U C (r+1) := by
  rw [b.front_eq]
  ext ⟨z,v⟩
  simp only [fresh,front,todo,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨hz,hv,gt⟩,a,⟨_,da⟩,edge⟩
    have bnd : r < δ H U C z v := lt_of_not_ge fun h =>
      (Nat.not_le_of_gt gt) ((b.test hz le_rfl).mpr h)
    have ha : U z a := by
      cases r with
      | zero => exact (zero_eq da (by omega)) ▸ start _ hz
      | succ _ => exact (lastArc da (by omega)).choose_spec.2.2.1
    have e : subG H U z a v := ⟨ha,hv,edge⟩
    have step : δ H U C z v ≤ δ H U C z a + 1 :=
      (dist_triangle _ _ _ a _).trans (Nat.add_le_add le_rfl (dist_arc e))
    exact ⟨hz,by omega⟩
  · rintro ⟨hz,dv⟩
    obtain ⟨a,da,e⟩ := lastArc dv cap
    refine ⟨⟨hz,e.2.1,?_⟩,a,⟨hz,da⟩,e.2.2⟩
    have := δ_mono b.1 U C z v
    omega

theorem Balls.advance (b : Balls H J Z U C r) (start : ∀ z ∈ Z, U z z)
    (cap : r+1 < C) (step : StepCert (front J Z U C r) (todo J Z U C r) H K) :
    Balls H (fun x y => J x y ∨ K x y) Z U C (r+1) := by
  let W := fun x y => J x y ∨ K x y
  have le : Below W H := fun x y h => h.elim (b.1 x y) (step.1 x y)
  have up := b.extend (K:=W) (fun _ _ => Or.inl) le
  refine ⟨le,?_⟩
  intro z hz v hv
  by_cases prev : δ H U C z v ≤ r
  · exact up.2 _ hz _ prev
  have hit : (z,v) ∈ fresh (front J Z U C r) (todo J Z U C r) H := by
    rw [b.fresh_eq start cap]
    exact mem_filter.mpr ⟨mem_univ _,hz,by change δ H U C z v = r+1; omega⟩
  obtain ⟨a,ha,hk⟩ := step.2 z v hit
  rw [b.front_eq] at ha
  have da : δ H U C z a = r := (mem_filter.mp ha).2.2
  have av : U z a := by
    cases r with
    | zero => exact (zero_eq da (by omega)) ▸ start _ hz
    | succ _ => exact (lastArc da (by omega)).choose_spec.2.2.1
  have d := up.2 _ hz _ da.le
  have uv : U z v := (mem_filter.mp (mem_filter.mp hit).1).2.2.1
  have e : subG W U z a v := ⟨av,uv,.inr hk⟩
  have s : δ W U C z v ≤ δ W U C z a + 1 :=
    (dist_triangle _ _ _ a _).trans (Nat.add_le_add le_rfl (dist_arc e))
  exact le_antisymm (show δ W U C z v ≤ δ H U C z v by omega) (δ_mono le U C z v)

abbrev visits (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) : ℝ :=
  ((ball H Z U C r).card:ℝ)

abbrev credit (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) : ℝ :=
  ((front H Z U C r).card:ℝ)

/-- A simultaneous breadth-first search, returning witnessed shortest paths. -/
theorem batch [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (Z : Finset V) (U : V → V → Prop) (start : ∀ z ∈ Z, U z z)
    (cap : r < C) :
    Can Q P (fun i J => Balls (G i) J Z U C r)
      (fun i _ => (r:ℝ)*size V + (5*(L:ℝ)+3)*visits (G i) Z U C r -
        credit (G i) Z U C r) := by
  induction r with
  | zero =>
    apply Can.done (fun _ _ => False)
    intro i _
    constructor
    · refine ⟨fun _ _ h => h.elim,?_⟩
      intro z _ v hv
      have eq := Nat.eq_zero_of_le_zero hv
      rw [zero_eq eq cap]
      exact (dist_zero _ _ _).trans (dist_zero _ _ _).symm
    · have a : credit (G i) Z U C 0 ≤ visits (G i) Z U C 0 :=
        Nat.cast_le.mpr (card_le_card front_subset)
      have b : 0 ≤ visits (G i) Z U C 0 := Nat.cast_nonneg _
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) b]
  | succ r ih =>
    apply (ih (by omega)).bind
    intro J
    apply (step (h.restrict (fun _ k => k.1)) n (front J Z U C r) (todo J Z U C r)).map
      (fun K x y => J x y ∨ K x y)
    intro i hi K hK
    have b := hi.2
    refine ⟨b.advance start cap hK,?_⟩
    rw [b.fresh_eq start cap, b.front_eq]
    unfold visits credit
    rw [front_card]
    push_cast
    linarith

end
end Oracle

end

-- TwoSearches.lean
section

/-!
# Forward and reverse searches at the two scales

We charge a pair (origin, vertex) at most once in each direction, and
bound this count by the random variables used in the sampling proof.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

def whole (_ _ : V) : Prop := True

theorem δ_whole (H : Digraph V) (C : ℕ) (z v : V) :
    δ H whole C z v = distance H C z v := by
  have eq : subG H whole z = H := by ext; simp [subG,whole]
  rw [δ,eq]

def Both (H J : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) : Prop :=
  Balls H J Z U C r ∧ Balls (flip H) (flip J) Z U C r

theorem Both.extend (b : Both H J Z U C r) (m : Below J K) (s : Below K H) :
    Both H K Z U C r := ⟨b.1.extend m s,b.2.extend m.rev s.rev⟩

theorem offsets (ho : o ∈ outcomes X B) :
    o.1 < B ∧ o.2.1 ⊆ X ∧ o.2.2.1 ⊆ X ∧ o.2.2.2 < B := by
  simpa only [outcomes,mem_product,mem_powerset,mem_range] using ho

def pivots (d : ShortcutCore.Dist V) (B : ℕ) (o : Outcome V) :=
  o.2.2.1.filter (valid d (3*B+o.1) o.2.1)

abbrev area (d : ShortcutCore.Dist V) (B : ℕ) (o : Outcome V) :=
  enlarged d B (3*B+o.1) o.2.1

theorem area_self (d : ShortcutCore.Dist V) (B : ℕ) (o : Outcome V) (x : V) : area d B o x x := by
  intro y _
  unfold allows
  omega

theorem same_area {d : ShortcutCore.Dist V} {T : ℕ} (h : same d T Z z v) :
    enlarged d B T Z z v := by
  intro x hx
  have := h x hx
  unfold allows
  omega

theorem domain_at (st : U z z) (cap : r < C) (hv : δ H U C z v ≤ r) : U z v := by
  cases e : δ H U C z v with
  | zero => exact (zero_eq e (by omega)) ▸ st
  | succ n => exact (lastArc e (by omega)).choose_spec.2.2.1

variable [Fintype V]

abbrev totalVisits (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ) :=
  visits H Z U C r + visits (flip H) Z U C r

theorem bothDirections [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (Z : Finset V) (U : V → V → Prop) (start : ∀ z ∈ Z, U z z)
    (cap : r < C) :
    Can Q P (fun i J => Both (G i) J Z U C r)
      (fun i _ => 2*(r:ℝ)*size V + (5*(L:ℝ)+3)*totalVisits (G i) Z U C r) := by
  apply (batch h n Z U start cap).bind
  intro J
  apply (batch (h.rev.restrict (fun _ k => k.1)) n Z U start cap).map
    (fun K x y => J x y ∨ K y x)
  intro i hi K hK
  have le : Below (fun x y => J x y ∨ K y x) (G i) :=
    fun x y e => e.elim (hi.2.1 x y) (hK.1 y x)
  refine ⟨⟨hi.2.extend (fun _ _ => Or.inl) le,hK.extend (fun _ _ => Or.inr) le.rev⟩,?_⟩
  unfold totalVisits
  have a : 0 ≤ credit (G i) Z U C r := Nat.cast_nonneg _
  have b : 0 ≤ credit (flip (G i)) Z U C r := Nat.cast_nonneg _
  linarith

theorem countVisits (H : Digraph V) (Z : Finset V) (U : V → V → Prop) (C r : ℕ)
    (X : Finset V) (sub : Z ⊆ X) (f : V → V → ℝ)
    (pay : ∀ v z, z ∈ X → oneIf (z ∈ Z ∧ δ H U C z v ≤ r) ≤ f v z) :
    visits H Z U C r ≤ ∑ v : V, ∑ z ∈ X, f v z := by
  have eq : visits H Z U C r =
      ∑ a : V × V, oneIf (a.1 ∈ Z ∧ δ H U C a.1 a.2 ≤ r) := by
    unfold visits ball
    rw [← sum_boole (R := ℝ) (fun a : V × V => a.1 ∈ Z ∧ δ H U C a.1 a.2 ≤ r) univ]
    apply sum_congr rfl
    intro a _
    unfold oneIf
    split_ifs <;> rfl
  rw [eq, ← univ_product_univ, sum_product, sum_comm]
  apply sum_le_sum
  intro v _
  rw [←sum_subset (subset_univ X) (fun z _ hz =>
    show oneIf (z ∈ Z ∧ δ H U C z v ≤ r) = 0 by
      simp [oneIf,show z ∉ Z from fun e => hz (sub e)])]
  exact sum_le_sum fun z hz => pay v z hz

theorem firstVisit (H : Digraph V) (C r : ℕ) (sub : Z ⊆ X) :
    visits H Z whole C r ≤ (size V:ℝ) * sampleScore X (fun _ => 1) Z := by
  have h := countVisits H Z whole C r X sub (fun _ z => oneIf (z ∈ Z) * 1)
  apply le_trans (h ?_)
  · simp [sampleScore,size]
  intro v z _
  unfold oneIf
  split_ifs <;> norm_num
  tauto

theorem firstVisit_bound (H : Digraph V) (C : ℕ) (ho : o ∈ outcomes X B) :
    totalVisits H o.2.1 whole C (5*B) ≤ firstBalls univ X o := by
  unfold totalVisits firstBalls
  rw [card_univ]
  have sub := (offsets ho).2.1
  linarith [firstVisit H C (5*B) sub,firstVisit (flip H) C (5*B) sub]

theorem secondVisit {d d' : ShortcutCore.Dist V} (ho : o ∈ outcomes X B) (cap : 2*B < C)
    (est : ∀ x y, d' x y ≤ distance H C x y)
    (ok : ∀ x y, eligible d B (3*B+o.1) y o.2.1 x → eligible d' B (3*B+o.1) y o.2.1 x) :
    visits H (pivots d B o) (area d B o) C (2*B) ≤
      ∑ v : V, visitCharge X d' B v o := by
  have sub : pivots d B o ⊆ X := (filter_subset _ _).trans (offsets ho).2.2.1
  unfold visitCharge sampleScore
  apply countVisits _ _ _ _ _ _ sub
  intro v z hz
  have imp : z ∈ pivots d B o ∧ δ H (area d B o) C z v ≤ 2*B →
      z ∈ o.2.2.1 ∧ z ∈ X.filter (fun x => d' x v ≤ 2*B) ∧
      eligible d' B (3*B+o.1) v o.2.1 z := by
    rintro ⟨m,b⟩
    obtain ⟨hw,val⟩ := mem_filter.mp m
    refine ⟨hw,mem_filter.mpr ⟨hz,?_⟩,ok _ _ ⟨val,domain_at (area_self d B o z) cap b⟩⟩
    exact (est z v).trans ((dist_mono (fun _ _ e => e.2.2) C z v).trans b)
  unfold oneIf
  dsimp only
  split_ifs <;> norm_num <;> tauto

theorem secondVisit_bound (H : Digraph V) (ho : o ∈ outcomes X B) (cap : 2*B < C) :
    totalVisits H (pivots (distance H C) B o) (area (distance H C) B o) C (2*B) ≤
      secondBalls univ X (distance H C) B o := by
  unfold secondBalls
  rw [sum_add_distrib]
  apply add_le_add
  · exact secondVisit ho cap (fun _ _ => le_rfl) (fun _ _ => id)
  · refine secondVisit ho cap (fun x y => (distance_flip H C x y).symm.le) ?_
    exact fun _ _ e => ⟨rev_valid e.1,enlarged_rev (d:=revD (distance H C)) e.2⟩

end
end Oracle

end

-- RecoverLabels.lean
section

/-!
# Determining the labels from the queried graphs

The second search uses only a subgraph returned by the first. The final
labels can in turn be read off the union of both returned subgraphs.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

abbrev First (H J : Digraph V) (C B : ℕ) (o : Outcome V) :=
  Both H J o.2.1 whole C (5*B)

abbrev Second (H J : Digraph V) (C B : ℕ) (o : Outcome V) :=
  Both H J (pivots (distance H C) B o) (area (distance H C) B o) C (2*B)

structure Stars (H J : Digraph V) (C B : ℕ) (o : Outcome V) : Prop where
  first : First H J C B o
  second : Second H J C B o

theorem First.outBit (b : First H J C B o) (hz : z ∈ o.2.1) (le : r ≤ 5*B) :
    distance J C z v ≤ r ↔ distance H C z v ≤ r := by
  simpa only [δ_whole] using b.1.test (v:=v) hz le

theorem First.inBit (b : First H J C B o) (hz : z ∈ o.2.1) (le : r ≤ 5*B) :
    distance J C v z ≤ r ↔ distance H C v z ≤ r := by
  simpa only [δ_whole,distance_flip] using b.2.test (v:=v) hz le

theorem First.validBit (b : First H J C B o) (ht : o.1 < B) (x : V) :
    valid (distance J C) (3*B+o.1) o.2.1 x ↔ valid (distance H C) (3*B+o.1) o.2.1 x := by
  unfold valid
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [b.outBit hz (by omega),b.inBit hz (by omega)]

theorem First.sameBit (b : First H J C B o) (ht : o.1 < B) (x y : V) :
    same (distance J C) (3*B+o.1) o.2.1 x y ↔ same (distance H C) (3*B+o.1) o.2.1 x y := by
  unfold same
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have le : 3*B+o.1 ≤ 5*B := by omega
  simp only [b.outBit hz le,b.inBit hz le]

theorem First.area_eq (b : First H J C B o) (ht : o.1 < B) :
    area (distance J C) B o = area (distance H C) B o := by
  ext x y
  unfold area enlarged
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have e := b.outBit (v:=x) hz (show 3*B+o.1 ≤ 5*B by omega)
  have e' := b.inBit (v:=x) hz (show 3*B+o.1 ≤ 5*B by omega)
  have f := b.outBit (v:=y) hz (show 3*B+o.1+B ≤ 5*B by omega)
  have f' := b.inBit (v:=y) hz (show 3*B+o.1+B ≤ 5*B by omega)
  have g := b.outBit (v:=y) hz (show 2*B+o.1 ≤ 5*B by omega)
  have g' := b.inBit (v:=y) hz (show 2*B+o.1 ≤ 5*B by omega)
  unfold allows
  omega

theorem First.pivots_eq (b : First H J C B o) (ht : o.1 < B) :
    pivots (distance J C) B o = pivots (distance H C) B o := by
  ext x
  simp only [pivots,mem_filter,b.validBit ht]

abbrev label (H : Digraph V) (C B : ℕ) (o : Outcome V) :=
  tag (distance H C) (forwardTable H C B) (backwardTable H C B) B o

abbrev clean (H : Digraph V) (C B : ℕ) (o : Outcome V) :=
  secondValid (distance H C) (forwardTable H C B) (backwardTable H C B) B o

theorem Stars.label_eq (s : Stars H J C B o) (ht : o.1 < B) (hs : o.2.2.2 < B) (v : V) :
    label J C B o v = label H C B o v := by
  have b := s.first
  have le : 3*B+o.1 ≤ 5*B := by omega
  have r : B+o.2.2.2 ≤ 2*B := by omega
  have act (x : V) : active (distance J C) B o x v ↔ active (distance H C) B o x v := by
    unfold active
    rw [b.validBit ht,b.sameBit ht]
  have pv (x : V) (a : active (distance H C) B o x v) : x ∈ pivots (distance H C) B o :=
    mem_filter.mpr ⟨a.1,a.2.1⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext x
    exact propext (and_congr_right (fun hx => b.outBit hx le))
  · funext x
    exact propext (and_congr_right (fun hx => b.inBit hx le))
  · funext x
    apply propext
    change active _ _ _ _ _ ∧ δ J (area (distance J C) B o) C x v ≤ _ ↔ _
    rw [act,b.area_eq ht]
    exact and_congr_right fun a => s.second.1.test (pv x a) r
  · funext x
    apply propext
    change active _ _ _ _ _ ∧ distance (subG J (area (distance J C) B o) x) C v x ≤ _ ↔ _
    rw [act,b.area_eq ht,←δ_flip]
    apply and_congr_right
    intro a
    change _ ↔ distance (subG H (area (distance H C) B o) x) C v x ≤ _
    rw [←δ_flip]
    exact s.second.2.test (pv x a) r

theorem Stars.clean_eq (s : Stars H J C B o) (ht : o.1 < B) (hs : o.2.2.2 < B) (v : V) :
    clean J C B o v ↔ clean H C B o v := by
  change (¬ ∃ z, (label J C B o v).2.2.1 z ∧ (label J C B o v).2.2.2 z) ↔ _
  rw [s.label_eq ht hs]
  rfl

variable [Fintype V]

/-- Both returned tables have their required accuracy in the union. -/
theorem searchStars [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (ho : o ∈ outcomes X B) (cap : 5*B < C) :
    Can Q P (fun i J => Stars (G i) J C B o)
      (fun i _ => 14*(B:ℝ)*size V + (5*(L:ℝ)+3)*
        (firstBalls univ X o + secondBalls univ X (distance (G i) C) B o)) := by
  apply (bothDirections h n o.2.1 whole (fun _ _ => trivial) cap).bind
  intro J
  have lt : 2*B < C := by omega
  apply (bothDirections (h.restrict (fun _ k => k.1)) n
    (pivots (distance J C) B o) (area (distance J C) B o)
    (fun z _ => area_self _ _ _ z) lt).map (fun K x y => J x y ∨ K x y)
  intro i hi K hK
  have b : First (G i) J C B o := hi.2
  have ht := (offsets ho).1
  rw [b.pivots_eq ht,b.area_eq ht] at hK ⊢
  have sub : Below (fun x y => J x y ∨ K x y) (G i) :=
    fun x y e => e.elim (b.1.1 x y) (hK.1.1 x y)
  refine ⟨⟨b.extend (fun _ _ => Or.inl) sub, hK.extend (fun _ _ => Or.inr) sub⟩,?_⟩
  have p : 0 ≤ 5*(L:ℝ)+3 := by positivity
  have a := mul_le_mul_of_nonneg_left (firstVisit_bound (G i) C ho) p
  have d := mul_le_mul_of_nonneg_left (secondVisit_bound (G i) ho lt) p
  push_cast
  linarith

end
end Oracle

end

-- KeptArcs.lean
section

/-!
# Listing the remaining arcs

The list of candidate columns at a row is determined before asking any
listing query. The two directions share the same list of candidates.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

variable [Fintype V]

def rows (X : Finset V) := univ.filter (fun y => y ∉ X)

@[simp] theorem inRows {y : V} : y ∈ rows X ↔ y ∉ X := by simp [rows]

def records (X : Finset V) (H A : Digraph V) (y : V) :=
  (X.filter (A y)).filter (fun x => H x y)

def incidences (X : Finset V) (H A : Digraph V) : ℝ :=
  ∑ y ∈ rows X, (((records X H A y).card:ℝ) + (records X (flip H) A y).card)

def Listed (H K A : Digraph V) := Below K H ∧ ∀ x y, H x y → A x y → K x y

theorem listArcs (h : Access Q P X G) (n : size V ≤ 2^L) (A : Digraph V)
    (sym : ∀ x y, A x y → A y x) :
    Can Q P (fun i K => Listed (G i) K A)
      (fun i _ => 2*(size V:ℝ) + ((L:ℝ)+1)*incidences X (G i) A) := by
  apply Can.byWitness
  intro i₀ h₀
  let T := fun y => X.filter (A y)
  have get {F : I → Digraph V} (g : Access Q P X F) :=
    list_all (rows X) T (fun i y x => F i x y) (fun y _ => small _ n)
      (fun y hy => (g.incoming y (inRows.mp hy)).restrict (filter_subset _ _) (fun _ e => e))
  apply (get h).bind
  intro a
  apply ((get h.rev).restrict (fun _ hi => hi.1)).map
    (fun b x y => (y ∈ rows X ∧ x ∈ a y) ∨ (x ∈ rows X ∧ y ∈ b x) ∨
      ((x ∈ X ↔ y ∈ X) ∧ G i₀ x y))
  intro i hi b hb
  have ha := hi.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y e
    rcases e with ⟨hy,hx⟩|⟨hx,hy⟩|⟨eq,edge⟩
    · rw [ha y hy] at hx
      exact (mem_filter.mp hx).2
    · rw [hb x hx] at hy
      exact (mem_filter.mp hy).2
    · exact h.known _ h₀ _ hi.1 _ _ eq edge
  · intro x y e good
    by_cases eq : x ∈ X ↔ y ∈ X
    · exact .inr (.inr ⟨eq,h.known _ hi.1 _ h₀ _ _ eq e⟩)
    by_cases hx : x ∈ X
    · have hy : y ∈ rows X := inRows.mpr (by tauto)
      refine .inl ⟨hy,?_⟩
      rw [ha _ hy]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,sym x y good⟩,e⟩
    · have mx := (inRows (X:=X)).mpr hx
      refine .inr (.inl ⟨mx,?_⟩)
      rw [hb _ mx]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨by tauto,good⟩,e⟩
  · have eq : incidences X (G i) A =
        (∑ y ∈ rows X, ((a y).card:ℝ)) + ∑ y ∈ rows X, ((b y).card:ℝ) := by
      unfold incidences
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro y hy
      rw [ha _ hy,hb _ hy]
      rfl
    have le : ((rows X).card:ℝ) ≤ size V := Nat.cast_le.mpr (card_le_univ _)
    rw [eq]
    linarith

omit [Fintype V] in
theorem arc_count (X : Finset V) (H A : Digraph V) (y : V)
    (d : ShortcutCore.Dist V) (f b : Restricted V) (B : ℕ) (o : Outcome V)
    (pay : ∀ x, A y x → H x y → possible d f B o.1 o.2.1 y x ∧
      keepArc d f b B o.1 o.2.1 o.2.2.2 y o.2.2.1 x) :
    ((records X H A y).card:ℝ) ≤ arcCharge X d f b B y o := by
  let M := X.filter (possible d f B o.1 o.2.1 y)
  let W := keepArc d f b B o.1 o.2.1 o.2.2.2 y o.2.2.1
  have incl : records X H A y ⊆ M.filter W := by
    intro x hx
    obtain ⟨ha,e⟩ := mem_filter.mp hx
    obtain ⟨mx,good⟩ := mem_filter.mp ha
    have g := pay x good e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mx,g.1⟩,g.2⟩
  exact (Nat.cast_le.mpr (card_le_card incl)).trans_eq (sum_boole (R:=ℝ) W M).symm

def joint (H : Digraph V) (C B : ℕ) (o : Outcome V) (u v : V) :=
  valid (distance H C) (3*B+o.1) o.2.1 u ∧ valid (distance H C) (3*B+o.1) o.2.1 v ∧
  label H C B o u = label H C B o v ∧ clean H C B o u ∧ clean H C B o v

omit [Fintype V] in
theorem joint_symm (h : joint H C B o u v) : joint H C B o v u :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

omit [Fintype V] in
theorem Stars.joint_eq (s : Stars H J C B o) (ho : o ∈ outcomes X B) :
    joint J C B o = joint H C B o := by
  have ht := (offsets ho).1
  have hs := (offsets ho).2.2.2
  ext x y
  simp only [joint,s.first.validBit ht,s.label_eq ht hs,s.clean_eq ht hs]

omit [Fintype V] in
theorem joint_same (h : joint H C B o u v) :
    same (distance H C) (3*B+o.1) o.2.1 u v := by
  intro x hx
  have e := h.2.2.1
  have a := congrFun (congrArg Prod.fst e) x
  have b := congrFun (congrArg (fun t => t.2.1) e) x
  simpa only [label,tag,hx,true_and,eq_iff_iff] using And.intro a b

omit [Fintype V] in
theorem swap_keep {d : ShortcutCore.Dist V} {f b : Restricted V}
    (e : tag d f b B o u = tag d f b B o v) (clean : secondValid d f b B o v) :
    keepArc d b f B o.1 o.2.1 o.2.2.2 v o.2.2.1 u := by
  constructor
  · exact congrArg (fun w => (w.1,w.2.1,w.2.2.2,w.2.2.1)) e
  · rintro ⟨z,a,c⟩
    exact clean ⟨z,c,a⟩

theorem incidence_bound (H : Digraph V) (X : Finset V) (C B : ℕ) (o : Outcome V) :
    incidences X H (joint H C B o) ≤
      internalArcs (rows X) X (distance H C) (forwardTable H C B) (backwardTable H C B) B o := by
  apply sum_le_sum
  intro y _
  apply add_le_add
  · apply arc_count
    intro x h e
    have a := joint_symm h
    have s := joint_same a
    have arc : induced H C B o.1 o.2.1 x x y :=
      ⟨area_self _ _ _ _,same_area s,e⟩
    exact ⟨⟨a.1,s,dist_arc arc⟩,a.2.2.1,h.2.2.2.1⟩
  · apply arc_count
    intro x h e
    have a := joint_symm h
    have s := joint_same a
    have arc : induced H C B o.1 o.2.1 x y x :=
      ⟨same_area s,area_self _ _ _ _,e⟩
    exact ⟨⟨a.1,s,dist_arc arc⟩,swap_keep a.2.2.1 h.2.2.2.1⟩

end
end Oracle

end

-- TrialTree.lean
section

/-!
# One shortcut trial in the row-query model

The witnesses are ordinary subgraphs. Taking their transitive closure
retains enough arcs for the segment estimate, regardless of tie breaking.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

def Reach (H : Digraph V) (u v : V) := ∃ n, WalkOf H u v n

theorem Reach.refl (H : Digraph V) (v : V) : Reach H v v := ⟨0,.stay _⟩

theorem Reach.trans (a : Reach H u z) (b : Reach H z v) : Reach H u v := by
  obtain ⟨_,p⟩ := a
  obtain ⟨_,q⟩ := b
  exact ⟨_,p.append q⟩

theorem direct (h : H u v) : Reach H u v := ⟨1,.step (.stay _) h⟩

theorem Reach.lift (a : Reach H u v) (b : Below H (Reach J)) : Reach J u v := by
  obtain ⟨_,p⟩ := a
  induction p with
  | stay => exact .refl _ _
  | step _ e ih => exact ih.trans (b _ _ e)

theorem Reach.mono (a : Reach H u v) (b : Below H J) : Reach J u v :=
  a.lift (fun x y e => direct (b x y e))

theorem near_reach (b : Balls H J Z U C r) (cap : r < C)
    (hz : z ∈ Z) (hv : δ H U C z v ≤ r) : Reach J z v := by
  have h := dist_short ((b.test hz le_rfl).mpr hv) cap
  exact ⟨_,h.lift fun _ _ e => e.2.2⟩

theorem from_flip (a : Reach (flip H) u v) : Reach H v u := by
  obtain ⟨_,p⟩ := a
  exact ⟨_,reverseWalk p⟩

abbrev Completed (H J : Digraph V) (C B : ℕ) (o : Outcome V) :=
  Below J H ∧ Learned (distance H C) (forwardTable H C B) (backwardTable H C B) B o (Reach J)

theorem completed (ho : o ∈ outcomes X B) (cap : 5*B < C)
    (s : Stars H J C B o) (k : Listed H K (joint H C B o)) :
    Completed H (fun x y => J x y ∨ K x y) C B o := by
  have a : Below J (fun x y => J x y ∨ K x y) := fun _ _ => Or.inl
  have le : B+o.2.2.2 ≤ 2*B := by have := (offsets ho).2.2.2; omega
  have lt : 2*B < C := by omega
  refine ⟨fun x y e => e.elim (s.first.1.1 x y) (k.1 x y),
    Reach.refl _,fun _ _ _ => Reach.trans,?_,?_,?_,?_,?_⟩
  · intro z hz v d
    exact (near_reach s.first.1 cap hz (by rw [δ_whole]; exact d)).mono a
  · intro z hz v d
    apply Reach.mono _ a
    apply from_flip
    apply near_reach s.first.2 cap hz
    rwa [δ_whole,distance_flip]
  · rintro z v ⟨act,d⟩
    have m : z ∈ pivots (distance H C) B o := mem_filter.mpr ⟨act.1,act.2.1⟩
    exact (near_reach s.second.1 lt m (d.trans le)).mono a
  · rintro z v ⟨act,d⟩
    have m : z ∈ pivots (distance H C) B o := mem_filter.mpr ⟨act.1,act.2.1⟩
    apply Reach.mono _ a
    apply from_flip
    apply near_reach s.second.2 lt m
    rw [δ_flip]
    exact d.trans le
  · intro x y d vx vy tag sx sy
    have p : 1 < C := by have := (offsets ho).1; omega
    by_cases eq : distance H C x y = 0
    · rw [zero_eq eq (by omega)]
      exact Reach.refl _ _
    obtain ⟨z,dz,e⟩ := lastArc (show distance H C x y = 0+1 by omega) p
    have t : x = z := zero_eq dz (by omega)
    subst z
    exact direct (.inr (k.2 _ _ e ⟨vx,vy,tag,sx,sy⟩))

variable [Fintype V]

abbrev work (X : Finset V) (H : Digraph V) (C B : ℕ) (o : Outcome V) :=
  allowance univ X (rows X) (distance H C) (forwardTable H C B) (backwardTable H C B) B o

def charge (X : Finset V) (H : Digraph V) (C B L : ℕ) (o : Outcome V) : ℝ :=
  (14*(B:ℝ)+2)*size V + (5*(L:ℝ)+3)*work X H C B o

theorem work_nonneg (X : Finset V) (H : Digraph V) (C : ℕ)
    (ho : o ∈ outcomes X B) (cap : 5*B < C) : 0 ≤ work X H C B o := by
  unfold work allowance
  apply add_nonneg
  · apply add_nonneg
    · refine le_trans ?_ (firstVisit_bound H C ho)
      unfold totalVisits visits
      positivity
    · refine le_trans ?_ (secondVisit_bound H ho (C:=C) (by omega))
      unfold totalVisits visits
      positivity
  · refine le_trans ?_ (incidence_bound H X C B o)
    exact sum_nonneg (fun _ _ => by positivity)

/-- The returned graph contains actual queried witnesses for all the
    shortcuts used by the shortening lemma. -/
theorem trial [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (ho : o ∈ outcomes X B) (cap : 5*B < C) :
    Can Q P (fun i J => Completed (G i) J C B o) (fun i _ => charge X (G i) C B L o) := by
  apply (searchStars h n ho cap).bind
  intro J
  apply (listArcs (h.restrict (fun _ e => e.1)) n (joint J C B o)
      (fun _ _ => joint_symm)).map (fun K x y => J x y ∨ K x y)
  intro i hi K hK
  have s := hi.2
  rw [s.joint_eq ho] at hK ⊢
  refine ⟨completed ho cap s hK,?_⟩
  have le := incidence_bound (G i) X C B o
  have pos : 0 ≤ incidences X (G i) (joint (G i) C B o) :=
    sum_nonneg fun _ _ => by positivity
  have cmp := mul_le_mul (show (L:ℝ)+1 ≤ 5*(L:ℝ)+3 by linarith [Nat.cast_nonneg (α:=ℝ) L])
    le pos (by positivity)
  unfold charge work allowance
  linarith

end
end Oracle

end

-- SearchBounds.lean
section

/-!
# Parameters and cumulative costs

These statements check the numerical choices in the manuscript, the
accounting for misses in the short phase, and the finite-sum amplification
argument. A common finite probability space may fix all the random choices
of each of the at most N trials in advance.
-/
namespace ShortcutCore.Concise
open Finset
open scoped Classical
noncomputable section
variable {V Ω : Type*}

/-- The inequalities on k hold for the floor of the cube root of either
the column count or the refined parameter from the appendix. -/
theorem rates (X Y : Finset V) (k : ℕ) (hk : 1 ≤ k) (hk3 : k^3 ≤ X.card)
    (upper : min X.card Y.card < (k+1)^3) :
    TrialParameters X (64*k) k ((k : ℝ) / X.card) ((k : ℝ)^2 / X.card) ∧
    min (X.card:ℝ) Y.card ≤ 8*(k:ℝ)^3 := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have lb : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have sq : (k:ℝ) ≤ (k:ℝ)^2 := by
    nlinarith
  have cube : (k:ℝ)^2 ≤ (k:ℝ)^3 := by
    linarith [mul_le_mul_of_nonneg_left lb (sq_nonneg (k:ℝ))]
  have third : (k:ℝ)^3 ≤ X.card := by exact_mod_cast hk3
  have second := cube.trans third
  have first := sq.trans second
  have col : 0 < (X.card:ℝ) := pos.trans_le first
  constructor
  · constructor
    · omega
    · simp
    · linarith
    · positivity
    · exact (div_le_one col).mpr first
    · positivity
    · exact (div_le_one col).mpr second
    · exact div_mul_cancel₀ _ col.ne'
    · rw [pow_two,div_mul_eq_mul_div]
  · have u : min (X.card:ℝ) Y.card < ((k:ℝ)+1)^3 := by exact_mod_cast upper
    have t := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity)
      (show (k:ℝ)+1 ≤ 2*k by linarith) 3
    linarith

/-- A single row query batches the column frontiers of eligible pivots.
Domains, frontiers, and the eligible pivot set may overlap arbitrarily. -/
theorem union_hit (A : Set V) (frontier : V → Set V) (edge : V → V → Prop) (y : V) :
    (∃ x ∈ ⋃ z ∈ A, frontier z, edge x y) ↔
    ∃ z ∈ A, ∃ x ∈ frontier z, edge x y := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨z, hz, hx⟩, he⟩
    exact ⟨z, hz, x, hx, he⟩
  · rintro ⟨z, hz, x, hx, he⟩
    exact ⟨x, ⟨z, hz, hx⟩, he⟩

/-- For one element in the short phase, reuse of clipped distances makes
the total number of failed tests at most 2H plus the number of searches. -/
theorem misses (T : ℕ) (H : ℝ) (label failed : ℕ → ℝ)
    (start : label 0 = 0) (finish : label T ≤ 2*H)
    (bound : ∀ i < T, failed i ≤ (label (i+1) - label i) + 1) :
    (∑ i ∈ range T, failed i) ≤ 2*H + T := by
  calc
    _ ≤ ∑ i ∈ range T, ((label (i+1)-label i)+1) :=
      sum_le_sum (fun i hi => bound i (mem_range.mp hi))
    _ = label T + T := by
      rw [sum_add_distrib, sum_range_sub, start]
      simp
    _ ≤ _ := by linarith

/-- Every ongoing execution has positive potential at its last failed check.
Summing over outcomes yields the tail probability for the number of trials. -/
theorem stop_tail (U : Finset Ω) (w : Ω → ℝ) (hw : ∀ o ∈ U, 0 ≤ w o)
    (T : Ω → ℕ) (Φ : ℕ → Ω → ℝ) (N : ℝ)
    (initial : mean U w (Φ 0) ≤ N^2)
    (step : ∀ i, mean U w (Φ (i+1)) ≤ 7/8 * mean U w (Φ i))
    (live : ∀ i o, o ∈ U → oneIf (i < T o) ≤ Φ i o) (h : ℕ) :
    mean U w (fun o ↦ oneIf (h < T o)) ≤ (7/8)^h * N^2 := by
  apply (mean_mono hw (live h)).trans
  exact contract_steps (fun i ↦ mean U w (Φ i)) (N^2) initial step h

/-- An elementary bound on geometric partial sums. -/
theorem geometric (n : ℕ) :
    (∑ i ∈ range n, ((7:ℝ)/8)^i) ≤ 8 := by
  let f := fun i : ℕ => ((7:ℝ)/8)^i
  have tel : (∑ i ∈ range n, (f (i+1)-f i)) = f n - f 0 := sum_range_sub f n
  have id : (∑ i ∈ range n, (f (i+1)-f i)) = (-1/8) * ∑ i ∈ range n, f i := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold f
    rw [pow_succ]
    ring
  rw [id] at tel
  have f0 : f 0 = 1 := by simp [f]
  have fn : 0 ≤ f n := by unfold f; positivity
  change (∑ i ∈ range n, f i) ≤ 8
  linarith

/-- After h trials, suppose the geometric upper bound has decreased to
one. The expected number of trials is then at most h+8. -/
theorem expected_trials (U : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ o ∈ U, 0 ≤ w o) (norm : ∑ o ∈ U, w o = 1)
    (T : Ω → ℕ) (N h : ℕ) (finite : ∀ o ∈ U, T o ≤ N)
    (tail : ∀ i, mean U w (fun o ↦ oneIf (i < T o)) ≤ (7/8)^i * (N:ℝ)^2)
    (small : (7/8)^h * (N:ℝ)^2 ≤ 1) :
    mean U w (fun o => (T o:ℝ)) ≤ h+8 := by
  let f := fun i o => oneIf (h+i < T o)
  have every : ∀ o ∈ U, (T o:ℝ) ≤ (h:ℝ) + ∑ i ∈ range N, f i o := by
    intro o ho
    have add := finite o ho
    have sub : range (T o - h) ⊆ range N := range_mono (by omega)
    have pos : ∀ i ∈ range N, i ∉ range (T o - h) → 0 ≤ f i o := by
      intro i _ _
      unfold f oneIf
      split <;> simp
    have enough := sum_le_sum_of_subset_of_nonneg sub pos
    have exact_sum : (∑ i ∈ range (T o - h), f i o) = ↑(T o - h) := by
      calc
        _ = ∑ _ ∈ range (T o - h), (1:ℝ) := by
          refine sum_congr rfl ?_
          intro i hi
          have lt := mem_range.mp hi
          simp [f,oneIf,show h+i < T o by omega]
        _ = _ := by simp
    rw [exact_sum] at enough
    have tot : (T o:ℝ) ≤ (h:ℝ) + ↑(T o - h) := by
      exact_mod_cast (show T o ≤ h + (T o - h) by omega)
    linarith
  apply (mean_mono hw every).trans
  rw [mean_plus,mean_sum (range N) f]
  have cst : mean U w (fun _ => (h:ℝ)) = h := by
    simp only [mean,←sum_mul,norm,one_mul]
  rw [cst]
  refine add_le_add le_rfl (le_trans ?_ (geometric N))
  refine sum_le_sum ?_
  intro i _
  apply (tail (h+i)).trans
  rw [pow_add,mul_comm (((7:ℝ)/8)^h) (((7:ℝ)/8)^i), mul_assoc]
  exact mul_le_of_le_one_right (by positivity) small

end
end ShortcutCore.Concise

end

-- Amplification.lean
section

/-!
# Amplification from a segment to a source

All segments, and all targets, can depend on the same sample. The hypotheses
in these inequalities are for a fixed graph before a trial. Distances in
the source sum are indexed only by vertices at finite distance.
-/
namespace ShortcutCore.Concise
open Finset
open scoped Classical
noncomputable section
variable {V Ω : Type*}

/-- Concatenating the shortened segments leaves the last partial segment
at its original length. -/
theorem concatenate (D : Dist V) (Q : ℕ → V) (B len k : ℕ)
    (zero : ∀ v, D v v = 0)
    (tri : ∀ u v w, D u w ≤ D u v + D v w)
    (arc : ∀ i < len, D (Q i) (Q (i+1)) ≤ 1) (fit : k*B ≤ len) :
    (D (Q 0) (Q len) : ℝ) ≤
      (∑ i ∈ range k, (D (Q (i*B)) (Q ((i+1)*B)) : ℝ)) +
      ((len:ℝ) - (k:ℝ)*B) := by
  have head : ∀ j : ℕ, D (Q 0) (Q (j*B)) ≤
      ∑ i ∈ range j, D (Q (i*B)) (Q ((i+1)*B)) := by
    intro j
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      rw [sum_range_succ]
      exact (tri _ (Q (j*B)) _).trans (Nat.add_le_add_right ih _)
  have tail : ∀ j : ℕ, k*B+j ≤ len → D (Q (k*B)) (Q (k*B+j)) ≤ j := by
    intro j
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      intro limit
      rw [← add_assoc]
      exact (tri _ (Q (k*B+j)) _).trans (Nat.add_le_add (ih (by omega)) (arc _ (by omega)))
  have final := tail (len-k*B) (by omega)
  rw [Nat.add_sub_of_le fit] at final
  have combined := (tri (Q 0) (Q (k*B)) (Q len)).trans (Nat.add_le_add (head k) final)
  have add : D (Q 0) (Q len) + k*B ≤
      (∑ i ∈ range k, D (Q (i*B)) (Q ((i+1)*B))) + len := by omega
  rw [← add_sub_assoc,le_sub_iff_add_le]
  exact_mod_cast add

/-- Contraction for a given long shortest path in one trial from the
individual expected lengths of its full segments. -/
theorem long_path (U : Finset Ω) (w : Ω → ℝ) (hw : ∀ o ∈ U, 0 ≤ w o)
    (norm : ∑ o ∈ U, w o = 1)
    (D : Ω → Dist V) (Q : ℕ → V) {len B : ℕ} (large : B ≤ len) (pos : 0 < B)
    (zero : ∀ o ∈ U, ∀ v, D o v v = 0)
    (tri : ∀ o ∈ U, ∀ u v r, D o u r ≤ D o u v + D o v r)
    (arc : ∀ o ∈ U, ∀ i < len, D o (Q i) (Q (i+1)) ≤ 1)
    (seg : ∀ i < len/B, mean U w (fun o => (D o (Q (i*B)) (Q ((i+1)*B)) : ℝ))
       ≤ 3*(B:ℝ)/4) :
    mean U w (fun o => (D o (Q 0) (Q len) : ℝ)) ≤ 7*(len:ℝ)/8 := by
  let k := len/B
  have fit : k*B ≤ len := Nat.div_mul_le_self _ _
  have atLeast : 1 ≤ k := Nat.div_pos large pos
  have rem : len ≤ k*B+B := by
    have h : len%B + k*B = len := by rw [mul_comm k]; exact Nat.mod_add_div _ _
    have t := Nat.mod_lt len pos
    omega
  let f := fun (i : ℕ) (o : Ω) => (D o (Q (i*B)) (Q ((i+1)*B)) : ℝ)
  have conc : mean U w (fun o => (D o (Q 0) (Q len) : ℝ)) ≤
      mean U w (fun o => (∑ i ∈ range k, f i o) + ((len:ℝ) - (k:ℝ)*B)) := by
    exact mean_mono hw (fun o ho => concatenate _ Q B len k (zero o ho) (tri o ho) (arc o ho) fit)
  have constant : mean U w (fun _ => (len:ℝ) - (k:ℝ)*B) = (len:ℝ) - (k:ℝ)*B := by
    simp only [mean,←sum_mul,norm,one_mul]
  rw [mean_plus,mean_sum (range k) f,constant] at conc
  have total : (∑ i ∈ range k, mean U w (f i)) ≤ (k:ℝ)*(3*(B:ℝ)/4) := by
    calc
      _ ≤ ∑ _ ∈ range k, 3*(B:ℝ)/4 := sum_le_sum (fun i hi ↦ seg _ (mem_range.mp hi))
      _ = _ := by simp [nsmul_eq_mul]
  refine path_contraction (B:=(B:ℝ)) (m:=(k:ℝ)) ?_ ?_ (by positivity) ?_
  · exact_mod_cast rem
  · exact_mod_cast atLeast
  · linarith

def above (B d : ℕ) : ℝ := if B ≤ d then d else 0

/-- Short distances contribute nothing and stay short. Longer distances
are bounded by the untruncated expectation for that target. -/
theorem potential_drop (U : Finset Ω) (w : Ω → ℝ) (hw : ∀ o ∈ U, 0 ≤ w o)
    (P : Finset V) (B : ℕ) (d : V → ℕ) (D : Ω → V → ℕ)
    (mono : ∀ o ∈ U, ∀ v ∈ P, D o v ≤ d v)
    (shrink : ∀ v ∈ P, B ≤ d v → mean U w (fun o => (D o v:ℝ)) ≤ 7*(d v:ℝ)/8) :
    mean U w (fun o => ∑ v ∈ P, above B (D o v)) ≤
       7/8 * ∑ v ∈ P, above B (d v) := by
  rw [mean_sum P (fun v o => above B (D o v)),mul_sum]
  refine sum_le_sum ?_
  intro v hv
  by_cases high : B ≤ d v
  · rw [show above B (d v) = (d v:ℝ) by simp [above, high]]
    have t := (shrink v hv high).trans (show 7*(d v:ℝ)/8 ≤ 7/8*(d v:ℝ) by linarith)
    refine (mean_mono hw ?_).trans t
    intro o _
    unfold above
    split <;> simp
  · rw [show above B (d v) = 0 by simp [above,high],mul_zero]
    refine le_of_eq (sum_eq_zero ?_)
    intro o ho
    have no : ¬ B ≤ D o v := fun e ↦ high (e.trans (mono o ho v hv))
    simp [above,no]

end
end ShortcutCore.Concise

end

-- CutTree.lean
section

/-!
# Query limits

A deterministic procedure can be stopped at a prescribed budget. The
test for exhausting this budget is internal to the tree and needs no
extra oracle access.
-/
namespace Oracle
open Finset
open scoped Classical
noncomputable section
variable {I A D : Type} {Q : Set (I → Prop)} {P : I → Prop}
    {R : I → A → Prop} {b : I → A → ℝ} {S : I → D → Prop} {c : I → D → ℝ}
    {e e' : I → ℝ}

namespace Tree

def trace (i : I) : Tree Q A → A → ℕ → Prop
  | .impossible,_,_ => False
  | .done x,a,n => x = a ∧ n = 0
  | .ask q _ u v,a,n => ∃ m, n = m+1 ∧ if q i then trace i u a m else trace i v a m
  | .mix _ _ _ _ _,_,_ => False

def cut (d : A) (t : Tree Q A) (cap : ℝ) : Tree Q A :=
  match t with
  | .impossible => .impossible
  | .done a => .done a
  | .ask q h u v =>
    if 1 ≤ cap then .ask q h (cut d u (cap-1)) (cut d v (cap-1)) else .done d
  | .mix _ _ _ _ _ => .impossible

variable {i : I} {t : Tree Q A} {a : A} {n : ℕ} {p : A → Prop}

theorem cut_single (d : A) (t : Tree Q A) (cap : ℝ) : (cut d t cap).single := by
  induction t generalizing cap with
  | ask q h u v iu iv =>
    rw [cut]
    split
    · exact ⟨iu _,iv _⟩
    · trivial
  | _ => trivial

theorem traced (h : t.single) (s : safe i p t) : ∃ a n, t.trace i a n := by
  induction t with
  | impossible => exact s.elim
  | mix => exact h.elim
  | done a => exact ⟨a,0,rfl,rfl⟩
  | ask q _ _ _ iu iv =>
    by_cases z : q i
    · obtain ⟨x,n,hn⟩ := iu h.1 (by simpa [safe,z] using s)
      exact ⟨x,n+1,n,rfl,if_pos z |>.mpr hn⟩
    · obtain ⟨x,n,hn⟩ := iv h.2 (by simpa [safe,z] using s)
      exact ⟨x,n+1,n,rfl,if_neg z |>.mpr hn⟩

theorem trace.safe_eq (h : t.trace i a n) : safe i p t ↔ p a := by
  induction t generalizing n with
  | impossible | mix => exact h.elim
  | done =>
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | ask q _ _ _ iu iv =>
    obtain ⟨_,rfl,u⟩ := h
    rw [safe]
    by_cases z : q i
    · rw [if_pos z] at u ⊢
      exact iu u
    · rw [if_neg z] at u ⊢
      exact iv u

theorem trace.value_eq (h : t.trace i a n) (f : A → ℝ) :
    value i f t = f a - n := by
  induction t generalizing n with
  | impossible | mix => exact h.elim
  | done =>
    obtain ⟨rfl,rfl⟩ := h
    simp [value]
  | ask q _ _ _ iu iv =>
    obtain ⟨_,rfl,u⟩ := h
    rw [value]
    by_cases z : q i
    · rw [if_pos z] at u ⊢
      rw [iu u,Nat.cast_add,Nat.cast_one]
      ring
    · rw [if_neg z] at u ⊢
      rw [iv u,Nat.cast_add,Nat.cast_one]
      ring

theorem trace.cut {cap : ℝ} (h : t.trace i a n) (d : A) (pos : 0 ≤ cap) :
    ∃ x m, (Tree.cut d t cap).trace i x m ∧ (m:ℝ) ≤ cap ∧ (x = a ∨ (cap < n ∧ x = d)) := by
  induction t generalizing n cap with
  | impossible | mix => exact h.elim
  | done =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,0,⟨rfl,rfl⟩,by simpa,Or.inl rfl⟩
  | ask q _ _ _ iu iv =>
    obtain ⟨k,rfl,u⟩ := h
    rw [Tree.cut]
    by_cases small : 1 ≤ cap
    · rw [if_pos small]
      have tstep {x : A} {m : ℕ} (le : (m:ℝ) ≤ cap-1)
          (ok : x = a ∨ cap-1 < k ∧ x = d) :
          (↑(m+1):ℝ) ≤ cap ∧ (x = a ∨ cap < ↑(k+1) ∧ x = d) := by
        push_cast
        exact ⟨by linarith,ok.imp_right (fun e => ⟨by linarith [e.1],e.2⟩)⟩
      by_cases z : q i
      · rw [if_pos z] at u
        obtain ⟨x,m,tr,le,ok⟩ := iu u (sub_nonneg.mpr small)
        exact ⟨x,m+1,⟨m,rfl,by rw [if_pos z]; exact tr⟩,tstep le ok⟩
      · rw [if_neg z] at u
        obtain ⟨x,m,tr,le,ok⟩ := iv u (sub_nonneg.mpr small)
        exact ⟨x,m+1,⟨m,rfl,by rw [if_neg z]; exact tr⟩,tstep le ok⟩
    · rw [if_neg small]
      refine ⟨d,0,⟨rfl,rfl⟩,by simpa,.inr ⟨?_,rfl⟩⟩
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k]

end Tree

theorem Can.limit {bound : I → ℝ} (h : Can Q P R (fun i _ => bound i))
    (d : A) {cap : ℝ} (pos : 0 ≤ cap) :
    Can Q P (fun i x => R i x ∨ (cap < bound i ∧ x = d)) (fun _ _ => cap) := by
  obtain ⟨t,st,ht⟩ := h
  refine ⟨t.cut d cap,Tree.cut_single ..,fun i hi => ?_⟩
  obtain ⟨hs,hb⟩ := ht i hi
  obtain ⟨a,n,tr⟩ := Tree.traced st hs
  rw [tr.value_eq] at hb
  obtain ⟨x,m,tx,le,ok⟩ := tr.cut d pos
  rw [tx.safe_eq,tx.value_eq]
  refine ⟨?_,sub_nonneg.mpr le⟩
  rcases ok with rfl|⟨lt,rfl⟩
  · exact .inl (tr.safe_eq.mp hs)
  · exact .inr ⟨by linarith,rfl⟩

end
end Oracle

end

-- Excess.lean
section

/-!
# Expected excess of the query count

We control E[(queries - budget)₊]. This gives both an expected bound
and a tail bound at one query above the budget. The budgets can depend
on the answer, which permits potential arguments in the middle phase.
-/
namespace Oracle
open Finset
open scoped Classical
noncomputable section
variable {I A D : Type} {Q : Set (I → Prop)} {P : I → Prop}
    {R : I → A → Prop} {b : I → A → ℝ} {S : I → D → Prop} {c : I → D → ℝ}
    {e e' : I → ℝ}

namespace Tree

/-- Expected payoff on the answer and the realized number of queries. -/
def pay (i : I) (f : A → ℕ → ℝ) : Tree Q A → ℝ
  | .impossible => 0
  | .done a => f a 0
  | .ask q _ u v => if q i then pay i (fun a n => f a (n+1)) u
                     else pay i (fun a n => f a (n+1)) v
  | .mix U w _ _ g => ∑ o ∈ U, w o * pay i f (g o)

def risk (i : I) (b : A → ℝ) (t : Tree Q A) : ℝ :=
  t.pay i (fun a n => max 0 ((n:ℝ) - b a))

def tail (i : I) (z : ℝ) (t : Tree Q A) : ℝ :=
  t.pay i (fun _ n => if z < (n:ℝ) then 1 else 0)

variable {i : I} {t : Tree Q A} {a : A} {n : ℕ} {p : A → Prop}

theorem trace.pay_eq (h : t.trace i a n) (f : A → ℕ → ℝ) :
    pay i f t = f a n := by
  induction t generalizing n f with
  | impossible | mix => exact h.elim
  | done =>
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | ask q _ _ _ iu iv =>
    obtain ⟨_,rfl,u⟩ := h
    rw [pay]
    by_cases z : q i
    · rw [if_pos z] at u ⊢
      exact iu u _
    · rw [if_neg z] at u ⊢
      exact iv u _

theorem pay_le {f g : A → ℕ → ℝ} (s : t.safe i p)
    (le : ∀ a, p a → ∀ n, f a n ≤ g a n) : pay i f t ≤ pay i g t := by
  induction t generalizing f g with
  | impossible => exact s.elim
  | done a => exact le a s 0
  | ask q _ _ _ iu iv =>
    simp only [pay,safe] at *
    by_cases z : q i
    · simp only [if_pos z] at *
      exact iu s (fun a ha n => le a ha (n+1))
    · simp only [if_neg z] at *
      exact iv s (fun a ha n => le a ha (n+1))
  | mix U w pos norm t ih =>
    exact sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (ih o (s o ho) le) (pos o ho)

theorem pay_shift (s : t.safe i p) (f : A → ℕ → ℝ) (x : ℝ) :
    pay i (fun a n => f a n + x) t = pay i f t + x := by
  induction t generalizing f with
  | impossible => exact s.elim
  | done => rfl
  | ask q _ _ _ iu iv =>
    simp only [pay,safe] at *
    by_cases z : q i
    · simp only [if_pos z] at *
      exact iu s _
    · simp only [if_neg z] at *
      exact iv s _
  | mix U w pos norm t ih =>
    simp only [pay]
    rw [sum_congr (s₁:=U) (s₂:=U) rfl (fun o ho => congrArg (w o * ·) (ih o (s o ho) f))]
    simp only [mul_add,sum_add_distrib,←sum_mul,norm,one_mul]

theorem pay_cost (s : t.safe i p) : t.pay i (fun _ n => n) = t.cost i := by
  induction t with
  | impossible => exact s.elim
  | done => simp [pay,cost]
  | ask q _ _ _ iu iv =>
    simp only [pay,cost,safe] at *
    push_cast
    by_cases z : q i
    · simp only [if_pos z] at *
      rw [pay_shift s (fun _ n => n),iu s,add_comm]
    · simp only [if_neg z] at *
      rw [pay_shift s (fun _ n => n),iv s,add_comm]
  | mix U w pos norm t ih =>
    exact sum_congr rfl fun o ho => congrArg (w o * ·) (ih o (s o ho))

theorem pay_follow (g : A → Tree Q D) (f : D → ℕ → ℝ) (s : t.safe i p) :
    (t.bind g).pay i f = t.pay i (fun a n => (g a).pay i (fun x m => f x (m+n))) := by
  induction t generalizing f with
  | impossible => exact s.elim
  | done => rfl
  | ask q _ _ _ iu iv =>
    simp only [pay,bind,safe] at *
    by_cases z : q i
    · simp only [if_pos z] at *
      exact iu (fun x m => f x (m+1)) s
    · simp only [if_neg z] at *
      exact iv (fun x m => f x (m+1)) s
  | mix U w pos norm t ih =>
    exact sum_congr rfl fun o ho => congrArg (w o * ·) (ih o f (s o ho))

theorem safe_follow (g : A → Tree Q D) (s : t.safe i p)
    {q : D → Prop} (step : ∀ a, p a → (g a).safe i q) : (t.bind g).safe i q := by
  induction t with
  | impossible => exact s.elim
  | done a => exact step a s
  | ask v _ _ _ iu iv =>
    simp only [bind,safe] at *
    by_cases z : v i
    · simp only [if_pos z] at *
      exact iu s
    · simp only [if_neg z] at *
      exact iv s
  | mix _ _ _ _ _ ih => exact fun o ho => ih o (s o ho)

theorem risk_bounds (s : t.safe i p) (b : ℝ) :
    t.cost i ≤ b + t.risk i (fun _ => b) ∧ t.tail i (b+1) ≤ t.risk i (fun _ => b) := by
  constructor
  · rw [add_comm, risk, ←pay_shift s, ←pay_cost s]
    exact pay_le s fun _ _ n => by linarith [le_max_right (0:ℝ) ((n:ℝ)-b)]
  · apply pay_le s
    intro _ _ n
    split
    · linarith [le_max_right (0:ℝ) ((n:ℝ)-b)]
    · exact le_max_left _ _

end Tree

/-- A single tree, always correct, with expected excess at most e. -/
def Fast (Q : Set (I → Prop)) (P : I → Prop) (R : I → A → Prop)
    (b : I → A → ℝ) (e : I → ℝ) : Prop :=
  ∃ t : Tree Q A, ∀ i, P i → t.safe i (R i) ∧ t.risk i (b i) ≤ e i

theorem Can.fast (h : Can Q P R b) (pos : ∀ i, P i → 0 ≤ e i) : Fast Q P R b e := by
  obtain ⟨t,st,ht⟩ := h
  refine ⟨t,fun i hi => ⟨(ht i hi).1,?_⟩⟩
  obtain ⟨hs,hb⟩ := ht i hi
  obtain ⟨a,n,tr⟩ := Tree.traced st hs
  rw [tr.value_eq] at hb
  rw [Tree.risk,tr.pay_eq,max_eq_left (by linarith : (n:ℝ)-b i a ≤ 0)]
  exact pos i hi

namespace Fast

theorem result {limit : I → ℝ} (h : Fast Q P R (fun i _ => limit i) e) :
    ∃ t : Tree Q A, ∀ i, P i → t.safe i (R i) ∧ t.cost i ≤ limit i + e i ∧
      t.tail i (limit i + 1) ≤ e i := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun i hi => ?_⟩
  obtain ⟨hs,hb⟩ := ht i hi
  have g := Tree.risk_bounds hs (limit i)
  exact ⟨hs,g.1.trans (add_le_add le_rfl hb),g.2.trans hb⟩

theorem restrict {P' : I → Prop} (h : Fast Q P R b e) (sub : ∀ i, P' i → P i) :
    Fast Q P' R b e := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun i hi => ht i (sub i hi)⟩

theorem bind (h : Fast Q P R b e)
    (step : ∀ a, Fast Q (fun i => P i ∧ R i a) S (fun i d => c i d - b i a)
        (fun i => e' i - e i)) : Fast Q P S c e' := by
  obtain ⟨t,ht⟩ := h
  choose g hg using step
  refine ⟨t.bind g,fun i hi => ?_⟩
  obtain ⟨hs,hb⟩ := ht i hi
  have ag (a : A) (ha : R i a) := hg a i ⟨hi,ha⟩
  refine ⟨Tree.safe_follow g hs (fun a ha => (ag a ha).1),?_⟩
  rw [Tree.risk,Tree.pay_follow _ _ hs]
  have fin : t.risk i (b i) + (e' i - e i) ≤ e' i := by linarith
  unfold Tree.risk at fin
  rw [←Tree.pay_shift hs] at fin
  refine le_trans (Tree.pay_le hs ?_) fin
  intro a ha n
  obtain ⟨s,v⟩ := ag a ha
  apply le_trans _ (add_le_add le_rfl v)
  rw [add_comm,Tree.risk,←Tree.pay_shift s]
  apply Tree.pay_le s
  intro x _ m
  push_cast
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · linarith [le_max_right (0:ℝ) ((m:ℝ)-(c i x-b i a)),le_max_right (0:ℝ) ((n:ℝ)-b i a)]

theorem map (h : Fast Q P R b e) (f : A → D)
    (g : ∀ i, P i → ∀ a, R i a → S i (f a) ∧ b i a ≤ c i (f a) ∧ e i ≤ e' i) :
    Fast Q P S c e' := by
  apply h.bind
  intro a
  apply Can.fast
  · exact Can.done (f a) fun i hi =>
      ⟨(g i hi.1 a hi.2).1,sub_nonneg.mpr (g i hi.1 a hi.2).2.1⟩
  · exact fun i hi => sub_nonneg.mpr (g i hi.1 a hi.2).2.2

theorem mono {R' : I → A → Prop} {b' : I → A → ℝ} (h : Fast Q P R b e)
    (g : ∀ i, P i → ∀ a, R i a → R' i a ∧ b i a ≤ b' i a ∧ e i ≤ e' i) :
    Fast Q P R' b' e' := h.map id g

theorem mix {Ω : Type} (U : Finset Ω) (w : Ω → ℝ)
    (pos : ∀ o ∈ U, 0 ≤ w o) (norm : ∑ o ∈ U, w o = 1)
    (err : Ω → I → ℝ) (account : ∀ i, P i → ∑ o ∈ U, w o * err o i ≤ e i)
    (step : ∀ o ∈ U, Fast Q P R b (err o)) : Fast Q P R b e := by
  have ex : ∀ o, ∃ t : Tree Q A, o ∈ U → ∀ i, P i → t.safe i (R i) ∧ t.risk i (b i) ≤ err o i := by
    intro o
    by_cases h : o ∈ U
    · obtain ⟨t,ht⟩ := step o h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨.impossible,fun ho => (h ho).elim⟩
  choose f hf using ex
  refine ⟨.mix U w pos norm f, fun i hi => ⟨fun o ho => (hf o ho i hi).1,?_⟩⟩
  exact le_trans (sum_le_sum (fun o ho => mul_le_mul_of_nonneg_left
    (hf o ho i hi).2 (pos o ho))) (account i hi)

end Fast
end
end Oracle

end

-- Planned.lean
section

/-!
# The comparison graph for a capped trial

We compare every possible returned witness graph with a fixed subgraph
of the shortcuts it supplies. This lets us use a single probability space
for all tie breaking in the searches.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

abbrev Info (H : Digraph V) (C B : ℕ) (o : Outcome V) :=
  Learned (distance H C) (forwardTable H C B) (backwardTable H C B) B o

def required (H : Digraph V) (C B : ℕ) (o : Outcome V) (x y : V) :=
  ∀ R, Info H C B o R → R x y

theorem required_learned (H : Digraph V) (C B : ℕ) (o : Outcome V) :
    Info H C B o (required H C B o) := by
  constructor
  · exact fun x _ h => h.refl x
  · exact fun a b c e f R h => h.trans a b c (e R h) (f R h)
  · exact fun z m v d _ h => h.star₁ z m v d
  · exact fun z m v d _ h => h.back₁ z m v d
  · exact fun z v d _ h => h.star₂ z v d
  · exact fun z v d _ h => h.back₂ z v d
  · exact fun u v d a b c e f _ h => h.internal u v d a b c e f

abbrev expand (H J : Digraph V) : Digraph V := fun x y => H x y ∨ Reach J x y

theorem expand_reaches (s : Below J H) : Below (expand H J) (Reach H) :=
  fun _ _ e => e.elim direct (fun a => a.mono s)

theorem walk_seq {m : ℕ} (h : WalkOf H u v m) :
    ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ j < m, H (f j) (f (j+1)) := by
  induction h with
  | stay => exact ⟨fun _ => u,rfl,rfl,by omega⟩
  | @step y z n _ edge ih =>
    obtain ⟨f,src,tgt,arcs⟩ := ih
    refine ⟨fun j => if j ≤ n then f j else z,by simpa,by simp,?_⟩
    intro j hj
    dsimp only
    rw [if_pos (by omega : j ≤ n)]
    by_cases e : j = n
    · subst j
      simpa only [tgt,if_neg (Nat.not_succ_le_self _)] using edge
    · rw [if_pos (by omega : j+1 ≤ n)]
      exact arcs j (by omega)

theorem prev_dists {m : ℕ} (d : distance H C u v = m) (lt : m < C) :
    ∀ j ≤ m, ∃ x, distance H C u x = j := by
  induction m generalizing v with
  | zero => exact fun j h => ⟨v,d.trans (Nat.eq_zero_of_le_zero h).symm⟩
  | succ m ih =>
    intro j h
    obtain ⟨x,dx,_⟩ := lastArc d lt
    rcases Nat.eq_or_lt_of_le h with hj|hj
    · exact ⟨v,d.trans hj.symm⟩
    · exact ih dx (by omega) j (by omega)

variable [Fintype V] {k p q : ℝ}

theorem distance_bound (h : Reach H u v) (C : ℕ) : distance H C u v < size V := by
  obtain ⟨m,walk⟩ := h
  let d := distance H (m+1) u
  have le : d v ≤ m := dist_le (Or.inr walk)
  have incl : range (d v + 1) ⊆ univ.image d := by
    intro j hj
    obtain ⟨x,e⟩ := prev_dists (H:=H) (C:=m+1) (u:=u) (v:=v) rfl
      (Nat.lt_succ_of_le le) j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact mem_image.mpr ⟨x,mem_univ _,e⟩
  have bd := (card_le_card incl).trans card_image_le
  rw [card_range,card_univ] at bd
  exact lt_of_le_of_lt (dist_le (.inr (dist_short le (Nat.lt_succ_self m)))) bd

def plan (X : Finset V) (H : Digraph V) (C B : ℕ) (k : ℝ) (o : Outcome V) : Digraph V :=
  fun x y => H x y ∨ (work X H C B o ≤ 80*((size V:ℝ)*k) ∧ required H C B o x y)

theorem keep (X : Finset V) (H : Digraph V) (C B : ℕ) (k : ℝ) (o : Outcome V) :
    Below H (plan X H C B k o) := fun _ _ => Or.inl

def capCost (V : Type) [Fintype V] (B L : ℕ) (k : ℝ) : ℝ :=
  (14*(B:ℝ)+2)*size V + (5*(L:ℝ)+3)*(80*((size V:ℝ)*k))

theorem cappedTrial [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (ho : o ∈ outcomes X B) (cap : 5*B < C) (pos : 0 ≤ k) :
    Can Q P (fun i J => Below J (G i) ∧ Below (plan X (G i) C B k o) (expand (G i) J))
      (fun _ _ => capCost V B L k) := by
  have nn : 0 ≤ capCost V B L k := by unfold capCost; positivity
  apply ((trial h n ho cap).limit (fun _ _ => False) nn).mono
  intro i _ J ok
  refine ⟨⟨?_,?_⟩,le_rfl⟩
  · rcases ok with a | ⟨_,rfl⟩
    · exact a.1
    · exact fun _ _ e => e.elim
  · intro x y e
    rcases e with g|⟨le,d⟩
    · exact .inl g
    right
    rcases ok with a | ⟨gt,_⟩
    · exact d _ a.2
    · exact (not_le_of_gt gt (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left le (by positivity)))).elim

theorem plan_segment (par : TrialParameters X B k p q)
    (scale : min (X.card:ℝ) (rows X).card ≤ 8*k^3)
    (cap : 5*B < C) {f : ℕ → V} (arc : ∀ j < B, H (f j) (f (j+1))) :
    mean (outcomes X B) (weight p q X B)
      (fun o => (distance (plan X H C B k o) C (f 0) (f B):ℝ)) ≤ 3*(B:ℝ)/4 := by
  refine graph_segment par (subset_univ X) (subset_univ (rows X)) scale arc
    (work X H C B) (fun _ ho => work_nonneg X H C ho cap) (fun _ _ => le_rfl)
    (plan X H C B k) (fun _ _ => keep _ _ _ _ _ _) ?_
  intro o _ le
  rw [card_univ] at le
  exact ⟨_,required_learned H C B o,fun _ _ g => .inr (.inr ⟨le,g⟩)⟩

theorem plan_walk (par : TrialParameters X B k p q)
    (scale : min (X.card:ℝ) (rows X).card ≤ 8*k^3) (cap : 5*B < C)
    {m : ℕ} (path : WalkOf H u v m) (large : B ≤ m) :
    mean (outcomes X B) (weight p q X B)
      (fun o => (distance (plan X H C B k o) C u v:ℝ)) ≤ 7*(m:ℝ)/8 := by
  obtain ⟨f,rfl,rfl,arc⟩ := walk_seq path
  refine long_path _ _ (fun _ _ => weight_nonneg par _) (weight_total par)
    (fun o => distance (plan X H C B k o) C) f large par.positive
    (fun _ _ => dist_zero _ _) (fun _ _ => dist_triangle _ _)
    (fun _ _ j hj => dist_arc (Or.inl (arc j hj))) ?_
  intro i hi
  have fit := (Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)).trans (Nat.div_mul_le_self m B)
  have a : ∀ j < B, H (f (i*B+j)) (f (i*B+(j+1))) :=
    fun j hj => arc _ (by rw [Nat.succ_mul] at fit; omega)
  simpa only [Nat.add_zero,Nat.succ_mul] using
    plan_segment par scale cap (f:=fun j => f (i*B+j)) a

end
end Oracle

end

-- GraphPotential.lean
section

/-!
# Amortizing distance above the search radius

The sum is over targets reachable from a single source. The set of
targets is unchanged by the actual shortcuts. We use the same set when
measuring the comparison graph for each random outcome.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

variable [Fintype V] {k p q : ℝ} {s : V}

def targets (H : Digraph V) (s : V) := univ.filter (Reach H s)

@[simp] theorem target : v ∈ targets H u ↔ Reach H u v := by simp [targets]

def potential (H J : Digraph V) (s : V) (C B : ℕ) :=
  ∑ v ∈ targets H s, above B (distance J C s v)

theorem target_set (h : Below J H) (s : V) : targets (expand H J) s = targets H s := by
  ext v
  rw [target,target]
  exact ⟨fun a => a.lift (expand_reaches h),fun a => a.mono (fun _ _ => Or.inl)⟩

theorem potential_nn (H J : Digraph V) (s : V) (C B : ℕ) :
    0 ≤ potential H J s C B := by
  apply sum_nonneg
  intro v _
  unfold above
  split <;> simp

theorem potential_le (H : Digraph V) (s : V) (C B : ℕ) :
    potential H H s C B ≤ (size V:ℝ)^2 := by
  have le : ((targets H s).card:ℝ) ≤ size V := Nat.cast_le.mpr (card_le_univ _)
  calc
    _ ≤ ∑ _ ∈ targets H s, (size V:ℝ) := by
      apply sum_le_sum
      intro v hv
      unfold above
      split
      · exact Nat.cast_le.mpr (distance_bound (target.mp hv) C).le
      · exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_two]
      exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)

theorem potential_pos (a : Reach H s v) (b : B < distance H C s v) :
    1 ≤ potential H H s C B := by
  have x : 1 ≤ (distance H C s v:ℝ) := by exact_mod_cast (show 1 ≤ distance H C s v by omega)
  unfold potential
  refine le_trans ?_ (single_le_sum (f:=fun v => above B (distance H C s v)) ?_ (target.mpr a))
  · simpa only [above,if_pos b.le] using x
  intro w _
  unfold above
  split <;> simp

theorem potential_cmp (h : Below J H) (m : Below K (expand H J)) (s : V) (C B : ℕ) :
    potential (expand H J) (expand H J) s C B ≤ potential H K s C B := by
  unfold potential
  rw [target_set h]
  apply sum_le_sum
  intro v _
  have d := dist_mono m C s v
  unfold above
  split_ifs <;> first | exact le_rfl | exact Nat.cast_le.mpr d | exact Nat.cast_nonneg _ | omega

theorem contraction (H : Digraph V) (s : V) (par : TrialParameters X B k p q)
    (scale : min (X.card:ℝ) (rows X).card ≤ 8*k^3)
    (cap : 5*B < C) (big : size V ≤ C) :
    mean (outcomes X B) (weight p q X B) (fun o => potential H (plan X H C B k o) s C B) ≤
      7/8 * potential H H s C B := by
  refine potential_drop _ _ (fun _ _ => weight_nonneg par _) (targets H s) B
    (distance H C s) (fun o => distance (plan X H C B k o) C s)
    (fun o _ v _ => dist_mono (keep X H C B k o) C s v) ?_
  intro v hv le
  have lt := (distance_bound (target.mp hv) C).trans_le big
  exact plan_walk par scale cap (dist_short le_rfl lt) le

/-- A returned graph contains paths to every target and only true arcs. -/
def Complete (H J : Digraph V) (s : V) :=
  Below J H ∧ ∀ v, Reach H s v → Reach J s v

/-- Retain old witnesses and remove the shortcuts in the new answer. -/
def flatten (J K : Digraph V) : Digraph V :=
  fun x y => J x y ∨ (K x y ∧ ¬Reach J x y)

omit [Fintype V] in
theorem flatten_ok (h : Below J H) (a : Complete (expand H J) K s) :
    Complete H (flatten J K) s := by
  constructor
  · intro x y e
    rcases e with f|⟨k,ne⟩
    · exact h _ _ f
    · exact (a.1 _ _ k).resolve_right ne
  · intro v m
    apply (a.2 _ (m.mono (fun _ _ => Or.inl))).lift
    intro x y e
    by_cases r : Reach J x y
    · exact r.mono (fun _ _ => Or.inl)
    · exact direct (.inr ⟨e,r⟩)

end
end Oracle

end

-- TerminalCheck.lean
section

/-!
# An exact final search and check

We search to radius B and test closure of the returned set. Only if
closure fails do we read the full graph. In this case the current
potential is at least one.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}
variable [Fintype V] {s : V}

def fromSource (s : V) (U : Finset V) := ({s} : Finset V) ×ˢ U

theorem from_card (s : V) (U : Finset V) : (fromSource s U).card ≤ size V := by
  rw [fromSource,card_product,card_singleton,one_mul]
  exact card_le_univ _

theorem ball_card (H : Digraph V) (s : V) (C B : ℕ) :
    visits H {s} whole C B ≤ (size V:ℝ) := by
  apply Nat.cast_le.mpr
  apply le_trans _ (from_card s univ)
  apply card_le_card
  intro t h
  exact mem_product.mpr ⟨(mem_filter.mp h).2.1,mem_univ _⟩

def crossing (J K : Digraph V) (s : V) :=
  ∃ u v, Reach J s u ∧ K u v ∧ ¬Reach J s v

abbrev checkStep (H J K : Digraph V) (s : V) :=
  StepCert (fromSource s (targets J s)) (fromSource s (univ \ targets J s)) H K

theorem check_closed (h : Below J H) (k : checkStep H J K s) (m : ¬ crossing J K s) :
    Complete H J s := by
  refine ⟨h,?_⟩
  rintro v ⟨_,w⟩
  induction w with
  | stay => exact Reach.refl _ _
  | @step u v _ _ e ih =>
    by_contra bad
    have mem : (s,v) ∈ fresh (fromSource s (targets J s))
        (fromSource s (univ \ targets J s)) H := by
      apply mem_filter.mpr
      exact ⟨by simp [fromSource,bad],u,by simp [fromSource,ih],e⟩
    obtain ⟨x,hx,g⟩ := k.2 s v mem
    exact m ⟨x,v,target.mp (mem_product.mp hx).2,g,bad⟩

theorem check_open (h : Balls H J {s} whole C B) (k : checkStep H J K s)
    (m : crossing J K s) (cap : B < C) : 1 ≤ potential H H s C B := by
  obtain ⟨x,y,r,e,miss⟩ := m
  have reach := (r.mono h.1).trans (direct (k.1 _ _ e))
  apply potential_pos reach
  apply lt_of_not_ge
  intro d
  apply miss
  exact near_reach h cap (mem_singleton_self _) (by rw [δ_whole]; exact d)

def fallbackCost (V : Type) [Fintype V] (L : ℕ) : ℝ :=
  2*(size V:ℝ) + ((L:ℝ)+1)*(2*(size V:ℝ)^2)

theorem readGraph (h : Access Q P X G) (n : size V ≤ 2^L) (s : V) :
    Can Q P (fun i J => Complete (G i) J s) (fun _ _ => fallbackCost V L) := by
  apply (listArcs h n whole (fun _ _ _ => trivial)).mono
  intro i _ J j
  refine ⟨⟨j.1,fun _ a => a.mono (fun _ _ e => j.2 _ _ e trivial)⟩,?_⟩
  unfold fallbackCost
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ rows X, ((size V:ℝ)+(size V:ℝ)) := by
      apply sum_le_sum
      intro x _
      exact add_le_add (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_le.mpr (card_le_univ _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have b : ((rows X).card:ℝ) ≤ size V := Nat.cast_le.mpr (card_le_univ _)
      nlinarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (size V))]

def terminalCost (V : Type) [Fintype V] (L B : ℕ) : ℝ :=
  ((B:ℝ) + 10*L + 7)*size V

theorem terminal [Inhabited V] (h : Access Q P X G) (n : size V ≤ 2^L) (s : V)
    (cap : B < C) :
    Can Q P (fun i J => Complete (G i) J s)
      (fun i _ => terminalCost V L B + fallbackCost V L * potential (G i) (G i) s C B) := by
  apply (batch h n {s} whole (fun _ _ => trivial) cap).bind
  intro J
  let F := fromSource s (targets J s)
  let T := fromSource s (univ \ targets J s)
  apply ((step h n F T).restrict (fun _ r => r.1)).bind
  intro K
  have spent (i : I) :
      (B:ℝ)*size V + (5*(L:ℝ)+3)*visits (G i) {s} whole C B - credit (G i) {s} whole C B +
      ((size V:ℝ) + F.card + (5*(L:ℝ)+2)*(fresh F T (G i)).card) ≤ terminalCost V L B := by
    have a : (F.card:ℝ) ≤ size V := Nat.cast_le.mpr (from_card _ _)
    have b : ((fresh F T (G i)).card:ℝ) ≤ size V :=
      Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans (from_card _ _))
    have c : 0 ≤ credit (G i) {s} whole C B := Nat.cast_nonneg _
    unfold terminalCost
    linarith [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 5*L+2),
      mul_le_mul_of_nonneg_left (ball_card (G i) s C B) (by positivity : (0:ℝ) ≤ 5*L+3)]
  have pos : 0 ≤ fallbackCost V L := by unfold fallbackCost; positivity
  by_cases m : crossing J K s
  · apply ((readGraph h n s).restrict (fun _ r => r.1.1)).mono
    intro i hi D hd
    have one := check_open hi.1.2 hi.2 m cap
    exact ⟨hd,by linarith [spent i,mul_le_mul_of_nonneg_left one pos]⟩
  · apply Can.done J
    intro i hi
    have a := mul_nonneg pos (potential_nn (G i) (G i) s C B)
    exact ⟨check_closed hi.1.2.1 hi.2 m,by linarith [spent i]⟩

end
end Oracle

end

-- Repeated.lean
section

/-!
# Amplifying the capped trial

For every number of trials the expected excess over their combined
limits is bounded by the cost of a full search times the decaying
initial distance potential. The procedure always returns correct paths.
-/
namespace Oracle
open Finset
open scoped Classical
noncomputable section
variable {I A D : Type} {Q : Set (I → Prop)} {P : I → Prop}
    {R : I → A → Prop} {b : I → A → ℝ} {S : I → D → Prop} {c : I → D → ℝ}
    {e e' : I → ℝ}

theorem Can.before (h : Can Q P R b)
    (step : ∀ a, Fast Q (fun i => P i ∧ R i a) S (fun i d => c i d - b i a) e) :
    Fast Q P S c e := by
  apply (h.fast (e:=fun _ => 0) (fun _ _ => le_rfl)).bind
  simpa only [sub_zero] using step

theorem Can.excess (h : Can Q P R (fun i a => b i a + e i))
    (pos : ∀ i, P i → 0 ≤ e i) : Fast Q P R b e := by
  obtain ⟨t,st,ht⟩ := h
  refine ⟨t,fun i hi => ⟨(ht i hi).1,?_⟩⟩
  obtain ⟨hs,hb⟩ := ht i hi
  obtain ⟨a,n,tr⟩ := Tree.traced st hs
  rw [tr.value_eq] at hb
  rw [Tree.risk,tr.pay_eq]
  exact max_le (pos i hi) (by linarith)

theorem Fast.byWitness (h : ∀ i, P i → Fast Q P R b e) : Fast Q P R b e := by
  by_cases some : ∃ i, P i
  · obtain ⟨i,hi⟩ := some
    exact h i hi
  · exact ⟨.impossible,fun i hi => (some ⟨i,hi⟩).elim⟩

open ShortcutCore ShortcutCore.Concise
variable {V : Type} [Fintype V] {X : Finset V} {G : I → Digraph V}
    {L C B : ℕ} {k p q : ℝ}

def searchCost (V : Type) [Fintype V] (L B : ℕ) (k : ℝ) (h : ℕ) :=
  terminalCost V L B + h * capCost V B L k

def residual (V : Type) [Fintype V] (L h : ℕ) := fallbackCost V L * (7/8:ℝ)^h

theorem residual_nn (V : Type) [Fintype V] (L h : ℕ) : 0 ≤ residual V L h := by
  unfold residual fallbackCost
  positivity

theorem repeated [Inhabited V] (a : Access Q P X G) (n : size V ≤ 2^L) (s : V)
    (par : TrialParameters X B k p q) (scale : min (X.card:ℝ) (rows X).card ≤ 8*k^3)
    (cap : 5*B < C) (big : size V ≤ C) (h : ℕ) :
    Fast Q P (fun i J => Complete (G i) J s) (fun _ _ => searchCost V L B k h)
      (fun i => residual V L h * potential (G i) (G i) s C B) := by
  induction h generalizing P G with
  | zero =>
    apply Can.excess
    · simpa only [residual,pow_zero,mul_one,searchCost,Nat.cast_zero,zero_mul,add_zero]
        using terminal a n s (show B < C by omega)
    · exact fun _ _ => mul_nonneg (residual_nn ..) (potential_nn ..)
  | succ r ih =>
    let err := fun (o : Outcome V) (i : I) =>
      residual V L r * potential (G i) (plan X (G i) C B k o) s C B
    apply Fast.mix _ _ (fun _ _ => weight_nonneg par _) (weight_total par) err
    · intro i _
      change mean _ _ (fun o => residual V L r *
        potential (G i) (plan X (G i) C B k o) s C B) ≤ _
      rw [mean_times]
      apply le_trans (mul_le_mul_of_nonneg_left (contraction (G i) s par scale cap big)
        (residual_nn V L r))
      unfold residual
      rw [pow_succ]
      exact le_of_eq (by ring)
    intro o ho
    apply (cappedTrial a n ho cap (show 0 ≤ k by linarith [par.kmin])).before
    intro J
    apply (ih ((a.add (Reach J)).restrict (fun _ hi => hi.1))).map (flatten J)
    intro i hi K ok
    refine ⟨flatten_ok hi.2.1 ok,?_,?_⟩
    · unfold searchCost
      push_cast
      linarith
    · exact mul_le_mul_of_nonneg_left (potential_cmp hi.2.1 hi.2.2 s C B) (residual_nn ..)

end
end Oracle

end

-- GraphRates.lean
section

/-!
# Explicit parameters for the graph theorem

The failure parameter c controls a query tail only. Every answer is
correct for every sample outcome. The constants here are coarse.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

theorem cube_exists (m : ℕ) : ∃ k : ℕ, m < (k+1)^3 :=
  ⟨m,by nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3)]⟩

def cube (m : ℕ) := Nat.find (cube_exists m)

theorem cube_upper (m : ℕ) : m < (cube m+1)^3 := Nat.find_spec (cube_exists m)

theorem cube_pos {m : ℕ} (pos : 1 ≤ m) : 1 ≤ cube m := by
  have t := cube_upper m
  by_contra! h
  rw [show cube m = 0 by omega] at t
  norm_num at t
  omega

theorem cube_le (m : ℕ) : cube m ^ 3 ≤ m := by
  cases h : cube m with
  | zero => simp
  | succ k =>
    have le : ¬ m < (k+1)^3 :=
      Nat.find_min (cube_exists m) (show k < cube m by omega)
    exact not_lt.mp le

theorem cube_small {m a : ℕ} (h : m ≤ a^3) : cube m ≤ a := by
  by_contra! gt
  have lt := Nat.pow_lt_pow_left gt (show 3 ≠ 0 by decide)
  exact (not_le_of_gt lt) ((cube_le m).trans h)

abbrev bits (n : ℕ) := Nat.clog 2 (n+2)

theorem bits_pos (n : ℕ) : 1 ≤ bits n := Nat.clog_pos (by decide) (by omega)

theorem bits_cover (n : ℕ) : n+2 ≤ 2^bits n :=
  (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl

def epsilon (L c : ℕ) : ℝ := 1 / (2:ℝ)^(L*c)
def trials (L c : ℕ) := 8 * (L*(c+8))

theorem eps_pos (L c : ℕ) : 0 < epsilon L c := by unfold epsilon; positivity

theorem eps_le (L c : ℕ) : epsilon L c ≤ 1 := by
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem eps_scale {M : ℕ} (h : M ≤ 2^L) (c : ℕ) :
    (M:ℝ) * epsilon L (c+1) ≤ epsilon L c := by
  have l : (M:ℝ) ≤ 2^L := by exact_mod_cast h
  unfold epsilon
  rw [Nat.mul_succ,pow_add,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem fallback_bound {N M t : ℝ} (n : 0 ≤ N)
    (m : 2 ≤ M) (b : N ≤ M) (d : t ≤ M) :
    (2*N + t*(2*N^2))*N^2 ≤ M^8 := by
  have pos : 0 ≤ M := by linarith
  calc
    _ ≤ (2*M + M*(2*M^2))*M^2 := by gcongr
    _ = 2*M^3 + 2*M^5 := by ring
    _ ≤ 4*M^5 := by
      linarith [pow_le_pow_right₀ (by linarith : 1 ≤ M) (by decide : 3 ≤ 5)]
    _ ≤ M^8 := by
      have four : 4 ≤ M^3 := by linarith [pow_le_pow_left₀ (by norm_num) m 3]
      linarith [mul_le_mul_of_nonneg_right four (by positivity : 0 ≤ M^5)]

theorem decay (L c : ℕ) :
    (2^L:ℝ)^8 * (7/8:ℝ)^(trials L c) ≤ epsilon L c := by
  rw [trials,pow_mul]
  calc
    _ ≤ (2^L:ℝ)^8 * ((1:ℝ)/2)^(L*(c+8)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)
    _ = _ := by
      rw [div_pow,one_pow,←mul_div_assoc,mul_one,←pow_mul,Nat.mul_add,pow_add,epsilon]
      simpa only [one_mul] using mul_div_mul_right 1 ((2:ℝ)^(L*c)) (show (2:ℝ)^(L*8) ≠ 0 by positivity)

variable [Fintype V]

theorem residual_bound (n : size V ≤ 2^L) (l : 1 ≤ L) (c : ℕ)
    (H : Digraph V) (s : V) (C B : ℕ) :
    residual V L (trials L c) * potential H H s C B ≤ epsilon L c := by
  have lb : (2:ℝ) ≤ 2^L := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l
  have d : (L:ℝ)+1 ≤ 2^L := by
    exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_pow_self (by decide))
  have f : fallbackCost V L * (size V:ℝ)^2 ≤ (2^L:ℝ)^8 :=
    fallback_bound (by positivity) lb (by exact_mod_cast n) d
  refine le_trans (mul_le_mul_of_nonneg_left (potential_le H s C B) (residual_nn ..)) ?_
  unfold residual
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right f (by positivity)).trans (decay L c)

end
end Oracle

end

-- GraphTheorem.lean
section

/-!
# Exact reachability with row queries

The theorem is uniform over all unknown graphs satisfying the access
model. In particular, the same decision tree must work for all inputs.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

variable [Fintype V] {k c : ℕ}

def graphBound (N L k c : ℕ) : ℝ := 16000*((c:ℝ)+8)*N*k*(L:ℝ)^2

theorem bound_search (V : Type) [Fintype V] (lp : 1 ≤ L) (kp : 1 ≤ k) (c : ℕ) :
    searchCost V L (64*k) k (trials L c) ≤ graphBound (size V) L k c := by
  have l : (1:ℝ) ≤ L := by exact_mod_cast lp
  have t : (1:ℝ) ≤ k := by exact_mod_cast kp
  have kl : (k:ℝ) ≤ k*L := by nlinarith
  have lk : (L:ℝ) ≤ k*L := by nlinarith
  have ac : (14*(64*(k:ℝ))+2) + (5*(L:ℝ)+3)*(80*(k:ℝ)) ≤ 1600*(k:ℝ)*L :=
    by linarith
  have ab : (64*(k:ℝ)+10*L+7) ≤ 100*(k:ℝ)*L := by linarith
  have one : (1:ℝ) ≤ L*((c:ℝ)+8) := by nlinarith [Nat.cast_nonneg (α:=ℝ) c]
  have m := mul_le_mul_of_nonneg_right one (by positivity : (0:ℝ) ≤ 100*(k:ℝ)*L)
  have d := mul_le_mul_of_nonneg_left ac (by positivity : (0:ℝ) ≤ 8*L*((c:ℝ)+8))
  have a : (64*(k:ℝ)+10*L+7) + 8*(L:ℝ)*(c+8)*
      ((14*(64*(k:ℝ))+2) + (5*(L:ℝ)+3)*(80*(k:ℝ))) ≤
      16000*((c:ℝ)+8)*k*(L:ℝ)^2 := by
    linarith [show (0:ℝ) ≤ ((c:ℝ)+8)*k*(L:ℝ)^2 by positivity]
  unfold searchCost terminalCost capCost trials graphBound
  push_cast
  linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (size V))]

theorem graph_search [Inhabited V] (a : Access Q P X G) (n : size V ≤ 2^L)
    (lp : 1 ≤ L) (xp : 1 ≤ X.card) (c : ℕ) (s : V) :
    Fast Q P (fun i J => Complete (G i) J s)
      (fun _ _ => graphBound (size V) L (cube X.card) c) (fun _ => epsilon L c) := by
  let k := cube X.card
  have kp := cube_pos xp
  obtain ⟨par,scale⟩ := rates X (rows X) k kp (cube_le _) ((min_le_left ..).trans_lt (cube_upper _))
  let C := 5*(64*k) + size V + 1
  apply (repeated a n s par scale (C:=C) (by omega) (by omega) (trials L c)).mono
  exact fun i _ J ok => ⟨ok,bound_search V lp kp c,residual_bound n lp c (G i) s C _⟩

/-- One adaptive tree with no incorrect leaves on any promised input.
    The tail here is the probability of exceeding the stated threshold. -/
theorem graph_theorem [Inhabited V] (a : Access Q P X G) (n : size V ≤ 2^L)
    (lp : 1 ≤ L) (xp : 1 ≤ X.card) (c : ℕ) (s : V) :
    ∃ t : Tree Q (Digraph V), ∀ i, P i →
      t.safe i (fun J => Complete (G i) J s) ∧
      t.cost i ≤ graphBound (size V) L (cube X.card) c + epsilon L c ∧
      t.tail i (graphBound (size V) L (cube X.card) c + 1) ≤ epsilon L c :=
  (graph_search a n lp xp c s).result

end
end Oracle

end

-- ChordTests.lean
section

/-!
# Testing a position for forward chords

At a row, each of the earlier and later sets is a set of columns.
One group query per set and binary search on a hit suffice. A repeated
vertex causes no problem since we keep a witnessing position.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

theorem Group.locate {f : I → V → Prop} (g : Group Q P X f) (n : X.card ≤ 2^L) :
    Can Q P (fun i a => match a with
      | none => ¬∃ x ∈ X, f i x
      | some x => x ∈ X ∧ f i x)
      (fun _ (_ : Option V) => (L:ℝ)+1) := by
  apply (g X (Subset.refl _)).cases
  · have a := g.restrict (Subset.refl _) (P':=fun i => P i ∧ ∃ x ∈ X, f i x)
      (fun _ e => e.1)
    apply (a.find (fun _ e => e.2) _ n).map some
    exact fun _ _ _ h => ⟨h,by linarith⟩
  · exact Can.done none fun _ h => ⟨h.2,by linarith [Nat.cast_nonneg (α:=ℝ) L]⟩

def Bip (H : Digraph V) (X : Finset V) :=
  ∀ x y, H x y → (x ∈ X ↔ y ∉ X)

def Chord (H : Digraph V) (f : ℕ → V) (m a b : ℕ) :=
  a+1 < b ∧ b ≤ m ∧ H (f a) (f b)

def ClearAt (H : Digraph V) (X : Finset V) (f : ℕ → V) (m j : ℕ) :=
  f j ∉ X → ∀ a b, Chord H f m a b → a ≠ j ∧ b ≠ j

def Probe (H : Digraph V) (X : Finset V) (f : ℕ → V) (m j : ℕ) : Option (ℕ × ℕ) → Prop
  | none => ClearAt H X f m j
  | some (a,b) => Chord H f m a b ∧ (a = j ∨ b = j)

theorem probe_chord [Fintype V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (bip : ∀ i, P i → Bip (G i) X) (f : ℕ → V) (m j : ℕ) (le : j ≤ m) :
    Can Q P (fun i => Probe (G i) X f m j) (fun _ _ => 2*((L:ℝ)+1)) := by
  by_cases r : f j ∈ X
  · exact Can.done none (fun _ _ => ⟨fun y => (y r).elim,by positivity⟩)
  let D := X.filter fun x => ∃ a, a+1 < j ∧ f a = x
  let E := X.filter fun x => ∃ b, j+1 < b ∧ b ≤ m ∧ f b = x
  have g := (h.incoming _ r).restrict (D:=D) (filter_subset _ _) (P':=P) (fun _ => id)
  have t := (h.outgoing _ r).restrict (D:=E) (filter_subset _ _) (P':=P) (fun _ => id)
  apply (g.locate (small D n)).bind
  intro a
  cases a with
  | some x =>
    apply Can.byWitness
    intro i₀ h₀
    have ini : x ∈ D ∧ G i₀ x (f j) := h₀.2
    obtain ⟨a,lt,rfl⟩ := (mem_filter.mp ini.1).2
    apply Can.done (some (a,j))
    intro i hi
    have inx : f a ∈ D ∧ G i (f a) (f j) := hi.2
    exact ⟨⟨⟨lt,le,inx.2⟩,.inr rfl⟩,by linarith [Nat.cast_nonneg (α:=ℝ) L]⟩
  | none =>
    apply ((t.locate (small E n)).restrict (fun _ v => v.1)).bind
    intro b
    cases b with
    | some y =>
      apply Can.byWitness
      intro i₀ h₀
      have ini : y ∈ E ∧ G i₀ (f j) y := h₀.2
      obtain ⟨b,lt,ub,rfl⟩ := (mem_filter.mp ini.1).2
      apply Can.done (some (j,b))
      intro i hi
      have out : f b ∈ E ∧ G i (f j) (f b) := hi.2
      exact ⟨⟨⟨lt,ub,out.2⟩,.inl rfl⟩,by linarith⟩
    | none =>
      apply Can.done none
      intro i hi
      refine ⟨?_,by linarith⟩
      have nin : ¬∃ x ∈ D, G i x (f j) := hi.1.2
      have nout : ¬∃ y ∈ E, G i (f j) y := hi.2
      intro _ a b c
      have sides := bip i hi.1.1 _ _ c.2.2
      constructor
      · rintro rfl
        have yes : f b ∈ X := by tauto
        exact nout ⟨_,mem_filter.mpr ⟨yes,b,c.1,c.2.1,rfl⟩,c.2.2⟩
      · rintro rfl
        exact nin ⟨_,mem_filter.mpr ⟨sides.mpr r,a,c.1,rfl⟩,c.2.2⟩

end
end Oracle

end

-- EraseChords.lean
section

/-!
# Removing all forward chords

An unchecked position is either certified or incident to a chord.
Taking the chord deletes a block of positions. It preserves the checked
prefix up to that block. Twice the length minus the checked prefix size
decreases strictly, so there are linearly many probes.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {I V : Type} {P : I → Prop} {Q : Set (I → Prop)}
    {X Y Z : Finset V} {G : I → Digraph V} {L B C r : ℕ}
    {H J K : Digraph V} {U : V → V → Prop} {u z v : V} {o : Outcome V}

variable {m j a b : ℕ} {f : ℕ → V} {s t : V}

structure PrefixOK (H : Digraph V) (X : Finset V) (s t : V) (f : ℕ → V) (m j : ℕ) : Prop where
  start : f 0 = s
  stop : f m = t
  edge : ∀ i < m, H (f i) (f (i+1))
  seen : ∀ i < j, ClearAt H X f m i

structure CleanPath (H : Digraph V) (s t : V) (f : ℕ → V) (m : ℕ) : Prop where
  start : f 0 = s
  stop : f m = t
  edge : ∀ i < m, H (f i) (f (i+1))
  clear : ∀ i k, i+1 < k → k ≤ m → ¬H (f i) (f k)

theorem PrefixOK.finish (p : PrefixOK H X s t f m j) (bip : Bip H X) (stop : m < j) :
    CleanPath H s t f m := by
  refine ⟨p.start,p.stop,p.edge,?_⟩
  intro i k lt le edge
  by_cases x : f i ∈ X
  · exact (p.seen k (by omega) ((bip _ _ edge).mp x) i k ⟨lt,le,edge⟩).2 rfl
  · exact (p.seen i (by omega) x i k ⟨lt,le,edge⟩).1 rfl

theorem PrefixOK.pass (p : PrefixOK H X s t f m j) (ok : ClearAt H X f m j) :
    PrefixOK H X s t f m (j+1) := by
  refine ⟨p.start,p.stop,p.edge,?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|h
  · exact e.symm ▸ ok
  · exact p.seen i h

def jump (a b i : ℕ) := if i ≤ a then i else i+(b-a-1)

theorem PrefixOK.jump (p : PrefixOK H X s t f m j) (c : Chord H f m a b) :
    PrefixOK H X s t (fun i => f (Oracle.jump a b i)) (m-(b-a-1)) (min j (a+1)) := by
  obtain ⟨lt,le,edge⟩ := c
  refine ⟨by simpa [Oracle.jump] using p.start,?_,?_,?_⟩
  · have endAt : Oracle.jump a b (m-(b-a-1)) = m := by unfold Oracle.jump; split <;> omega
    simpa only [endAt] using p.stop
  · intro i hi
    rcases lt_trichotomy i a with e|e|e
    · simp only [Oracle.jump,if_pos e.le,if_pos (show i+1 ≤ a by omega)]
      exact p.edge _ (by omega)
    · subst i
      simpa only [Oracle.jump,if_pos (le_refl a),if_neg (Nat.not_succ_le_self a),
        show a+1+(b-a-1) = b by omega] using edge
    · simp only [Oracle.jump,if_neg (by omega : ¬i ≤ a),if_neg (by omega : ¬i+1 ≤ a),
        show i+1+(b-a-1) = i+(b-a-1)+1 by omega]
      exact p.edge _ (by omega)
  · intro i hi r x y e
    have id : Oracle.jump a b i = i := by simp [Oracle.jump,show i ≤ a by omega]
    dsimp only at r
    rw [id] at r
    have big : Oracle.jump a b x + 1 < Oracle.jump a b y := by
      have := e.1
      unfold Oracle.jump
      split_ifs <;> omega
    have bound : Oracle.jump a b y ≤ m := by
      have := e.2.1
      unfold Oracle.jump
      split <;> omega
    have h := p.seen i (by omega) r _ _ ⟨big,bound,e.2.2⟩
    exact ⟨fun eq => h.1 (eq ▸ id),fun eq => h.2 (eq ▸ id)⟩

theorem erase_aux [Fintype V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (bip : ∀ i, P i → Bip (G i) X)
    (cert : ∀ i, P i → PrefixOK (G i) X s t f m j) (fuel : ℕ)
    (enough : 2*m+1 ≤ fuel+j) :
    Can Q P (fun i (a : ℕ × (ℕ → V)) => CleanPath (G i) s t a.2 a.1)
      (fun _ _ => (fuel:ℝ) * (2*((L:ℝ)+1))) := by
  induction fuel generalizing P f m j with
  | zero =>
    exact Can.done (m,f) fun i hi => ⟨(cert i hi).finish (bip i hi) (by omega),by simp⟩
  | succ fuel ih =>
    by_cases stop : m < j
    · exact Can.done (m,f) fun i hi => ⟨(cert i hi).finish (bip i hi) stop,by positivity⟩
    apply (probe_chord h n bip f m j (by omega)).bind
    intro hit
    have bound : (fuel:ℝ)*(2*((L:ℝ)+1)) ≤ (↑(fuel+1):ℝ)*(2*((L:ℝ)+1)) - 2*((L:ℝ)+1) := by
      push_cast
      linarith
    let P' := fun i => P i ∧ Probe (G i) X f m j hit
    have use {m j : ℕ} {f : ℕ → V} := ih (P:=P') (m:=m) (j:=j) (f:=f) (h.restrict (fun _ e => e.1)) (fun i e => bip i e.1)
    cases hit with
    | none =>
      apply (use (m:=m) (j:=j+1) (f:=f) (fun i e => (cert i e.1).pass e.2) (by omega)).mono
      exact fun _ _ _ ok => ⟨ok,bound⟩
    | some pair =>
      obtain ⟨x,y⟩ := pair
      apply Can.byWitness
      intro i₀ hi₀
      have a : Chord (G i₀) f m x y ∧ (x = j ∨ y = j) := hi₀.2
      have next : 2*(m-(y-x-1))+1 ≤ fuel + min j (x+1) := by
        obtain ⟨⟨_,_,_⟩,_⟩ := a
        omega
      apply (use (j:=min j (x+1)) (m:=m-(y-x-1)) (f:=fun q => f (jump x y q))
        (fun i e => (cert i e.1).jump (show Chord (G i) f m x y from
          (show Chord (G i) f m x y ∧ _ from e.2).1)) next).mono
      exact fun _ _ _ ok => ⟨ok,bound⟩

theorem erase_chords [Fintype V] (h : Access Q P X G) (n : size V ≤ 2^L)
    (bip : ∀ i, P i → Bip (G i) X) (sub : ∀ i, P i → Below J (G i)) (path : Reach J s t) :
    Can Q P (fun i (a : ℕ × (ℕ → V)) => CleanPath (G i) s t a.2 a.1)
      (fun _ _ => 4*(size V:ℝ)*((L:ℝ)+1)) := by
  have d := distance_bound path (size V)
  obtain ⟨f,a,b,arcs⟩ := walk_seq (dist_short le_rfl d)
  apply (erase_aux h n bip (s:=s) (t:=t) (f:=f) (m:=distance J (size V) s t) (j:=0)
    (fun i hi => ⟨a,b,fun k hk => sub i hi _ _ (arcs k hk),by omega⟩)
    (2*size V) (by omega)).mono
  exact fun _ _ _ ok => ⟨ok,by push_cast; linarith⟩

end
end Oracle

end

-- MatroidInterface.lean
section

/-!
# The independence-query interface

These lemmas use mathlib's matroids directly. All ground sets may be proper
subsets of the ambient type. The two sides of the cut are represented by the
complement of W and W, since independent sets are subsets of the ground set.
-/

open Set Matroid
namespace ShortcutCore

variable {V : Type*} {M A B : Matroid V} {I U J W D : Set V} {e : V}

/-- The disjunction of all exchanges in a nonempty group U is precisely
one independence test. The terminal (free insertion) case is included. -/
theorem exchange_or (hi : M.Indep I) (hout : e ∉ I) (hu : U ⊆ I) (hn : U.Nonempty) :
    M.Indep (insert e (I \ U)) ↔ ∃ x ∈ U, M.Indep (insert e (I \ {x})) := by
  constructor
  · intro h
    by_cases free : M.Indep (insert e I)
    · obtain ⟨x,hx⟩ := hn
      exact ⟨x, hx, free.subset (insert_subset_insert sdiff_subset)⟩
    have he : e ∈ M.E := h.subset_ground (mem_insert e _)
    have hecl : e ∈ M.closure I := hi.mem_closure_iff'.mpr ⟨he,fun hf ↦ (free hf).elim⟩
    by_contra none
    apply (hi.fundCircuit_isCircuit hecl hout).not_indep
    apply h.subset
    rw [← insert_sdiff_of_notMem I (show e ∉ U from fun heU ↦ hout (hu heU))]
    intro x hx
    refine ⟨M.fundCircuit_subset_insert e I hx, fun hxU ↦ none ⟨x,hxU,?_⟩⟩
    have hne : e ≠ x := fun heq ↦ hout (heq.symm ▸ hu hxU)
    rw [insert_sdiff_singleton_comm hne]
    exact (hi.mem_fundCircuit_iff hecl hout).mp hx
  · rintro ⟨x,hx,h⟩
    apply h.subset
    apply insert_subset_insert
    exact sdiff_subset_sdiff (Subset.refl I) (singleton_subset_iff.mpr hx)

/-- Independence tests performed by the checker on side D. -/
def sideCheck (M : Matroid V) (I D : Set V) : Prop :=
  ∀ e ∈ D, e ∉ I → ¬ M.Indep (insert e (I ∩ D))

/-- With D the unreached side in the first matroid or the reached side in
the second, this says that there is no outgoing terminal or exchange arc. -/
def noCrossing (M : Matroid V) (I D : Set V) : Prop :=
  ∀ e ∈ D, e ∉ I → ¬ M.Indep (insert e I) ∧
    ∀ x ∈ I \ D, ¬ M.Indep (insert e (I \ {x}))

theorem noCrossing_checks (hi : M.Indep I) (hc : noCrossing M I D) :
    sideCheck M I D := by
  intro e he hout h
  obtain ⟨hf,hx⟩ := hc e he hout
  rw [← sdiff_sdiff_right_self I D] at h
  rcases (I \ D).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, sdiff_empty] at h
    exact hf h
  · obtain ⟨x,hx',hex⟩ := (exchange_or hi hout sdiff_subset hne).mp h
    exact hx x hx' hex

/-- Augmentation shows why the individual insertion tests suffice. -/
theorem checked_side_bound (hi : M.Indep I) (hc : sideCheck M I D) (hj : M.Indep J) :
    (J ∩ D).encard ≤ (I ∩ D).encard := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨x,⟨hx,hnot⟩,hadd⟩ :=
    (hi.subset inter_subset_left).augment (hj.subset inter_subset_left) hlt
  exact hc x hx.2 (fun hxi ↦ hnot ⟨hxi,hx.2⟩) hadd

/-- Soundness of the stand-alone certificate, independent of any searches. -/
theorem checker_optimal (ha : A.Indep I) (hb : B.Indep I)
    (ca : sideCheck A I Wᶜ) (cb : sideCheck B I W)
    (ja : A.Indep J) (jb : B.Indep J) : J.encard ≤ I.encard := by
  rw [← encard_sdiff_add_encard_inter J W, ← encard_sdiff_add_encard_inter I W]
  exact add_le_add (checked_side_bound ha ca ja) (checked_side_bound hb cb jb)

/-- The closed cut found in the exchange graph certifies global optimality. -/
theorem closed_cut_optimal (ha : A.Indep I) (hb : B.Indep I)
    (ca : noCrossing A I Wᶜ) (cb : noCrossing B I W)
    (ja : A.Indep J) (jb : B.Indep J) : J.encard ≤ I.encard :=
  checker_optimal ha hb (noCrossing_checks ha ca) (noCrossing_checks hb cb) ja jb

/-- A passing side has exactly the claimed rank, even if D includes elements
outside the ground set. -/
theorem checked_side_rank (hi : M.Indep I) (hc : sideCheck M I D) :
    M.eRk D = (I ∩ D).encard := by
  apply le_antisymm
  · obtain ⟨K,hk⟩ := M.exists_isBasis' D
    have h := checked_side_bound hi hc hk.indep
    rwa [inter_eq_left.mpr hk.subset, hk.encard_eq_eRk] at h
  · rw [← (hi.inter_right D).eRk_eq_encard]
    exact M.eRk_mono inter_subset_right

theorem certificate_rank_sum (ha : A.Indep I) (hb : B.Indep I)
    (ca : sideCheck A I Wᶜ) (cb : sideCheck B I W) :
    A.eRk Wᶜ + B.eRk W = I.encard := by
  rw [checked_side_rank ha ca, checked_side_rank hb cb]
  exact encard_sdiff_add_encard_inter I W

/-- A maximal common set gives the factor-two estimate used to select K. -/
theorem greedy_half (ha : A.Indep I) (hb : B.Indep I)
    (maximal : ∀ e ∉ I, ¬ (A.Indep (insert e I) ∧ B.Indep (insert e I)))
    (ja : A.Indep J) (jb : B.Indep J) : J.encard ≤ 2 * I.encard := by
  let D := {x | A.Indep (insert x I)}
  rw [← encard_sdiff_add_encard_inter J D, two_mul]
  apply add_le_add
  · apply le_of_not_gt
    intro hlt
    obtain ⟨x,hx,hadd⟩ := ha.augment (ja.subset sdiff_subset) hlt
    exact hx.1.2 hadd
  · apply le_of_not_gt
    intro hlt
    obtain ⟨x,hx,hadd⟩ := hb.augment (jb.inter_right D) hlt
    exact maximal x hx.2 ⟨hx.1.2,hadd⟩

section FiniteGround
variable [_root_.Finite V]

/-- For each primal common set, complementing the union of two bases gives
a dual common set of at least the required size. Write the identity additively
to avoid truncated subtraction of natural numbers. -/
theorem primal_to_dual (ground : A.E = B.E) (ha : A.Indep I) (hb : B.Indep I) :
    ∃ D, A✶.Indep D ∧ B✶.Indep D ∧
      A.E.ncard + I.ncard ≤ D.ncard + A.eRank.toNat + B.eRank.toNat := by
  obtain ⟨P,hp,hip⟩ := ha.exists_isBase_superset
  obtain ⟨Q,hq,hiq⟩ := hb.exists_isBase_superset
  let D := A.E \ (P ∪ Q)
  have hg : Q ⊆ A.E := ground.symm ▸ hq.subset_ground
  have hd : D ⊆ B.E \ Q := by
    rw [← ground]
    exact sdiff_subset_sdiff (Subset.refl _) subset_union_right
  refine ⟨D,hp.compl_isBase_dual.indep.subset
    (sdiff_subset_sdiff (Subset.refl _) subset_union_left),
    hq.compl_isBase_dual.indep.subset hd,?_⟩
  have h₁ : D.ncard + (P ∪ Q).ncard = A.E.ncard :=
    ncard_sdiff_add_ncard_of_subset (union_subset hp.subset_ground hg)
  have h₂ := ncard_union_add_ncard_inter P Q
  have h₃ := ncard_le_ncard (subset_inter hip hiq)
  have h₄ : P.ncard = A.eRank.toNat := by rw [ncard_def,hp.encard_eq_eRank]
  have h₅ : Q.ncard = B.eRank.toNat := by rw [ncard_def,hq.encard_eq_eRank]
  omega

/-- Complementary bases in the primal recover a solution with at most
the deficit of the given dual common set. -/
theorem dual_to_primal (ground : A.E = B.E) (ha : A✶.Indep J) (hb : B✶.Indep J) :
    ∃ I, A.Indep I ∧ B.Indep I ∧
      J.ncard + A.eRank.toNat + B.eRank.toNat ≤ A.E.ncard + I.ncard := by
  obtain ⟨hj,P,hp,hjp⟩ := dual_indep_iff_exists'.mp ha
  obtain ⟨_,Q,hq,hjq⟩ := dual_indep_iff_exists'.mp hb
  refine ⟨P ∩ Q,hp.indep.subset inter_subset_left,hq.indep.subset inter_subset_right,?_⟩
  have hg : Q ⊆ A.E := ground.symm ▸ hq.subset_ground
  have h₁ := ncard_sdiff_add_ncard_of_subset hj
  have h₂ := ncard_union_add_ncard_inter P Q
  have h₃ : (P ∪ Q).ncard ≤ (A.E \ J).ncard :=
    ncard_le_ncard (union_subset (subset_sdiff.mpr ⟨hp.subset_ground,hjp.symm⟩)
      (subset_sdiff.mpr ⟨hg,hjq.symm⟩))
  have h₄ : P.ncard = A.eRank.toNat := by rw [ncard_def,hp.encard_eq_eRank]
  have h₅ : Q.ncard = B.eRank.toNat := by rw [ncard_def,hq.encard_eq_eRank]
  omega

/-- The identity ρ + r₁ + r₂ = n + r for optimum primal I and optimum dual J. -/
theorem dual_optimum (ground : A.E = B.E)
    (ha : A.Indep I) (hb : B.Indep I)
    (ja : A✶.Indep J) (jb : B✶.Indep J)
    (primal : ∀ S, A.Indep S → B.Indep S → S.ncard ≤ I.ncard)
    (dual : ∀ S, A✶.Indep S → B✶.Indep S → S.ncard ≤ J.ncard) :
    J.ncard + A.eRank.toNat + B.eRank.toNat = A.E.ncard + I.ncard := by
  obtain ⟨P,hp,hq,h₁⟩ := primal_to_dual ground ha hb
  obtain ⟨R,hr,hs,h₂⟩ := dual_to_primal ground ja jb
  have := dual P hp hq
  have := primal R hr hs
  omega

end FiniteGround
end ShortcutCore

end

-- MatroidPaths.lean
section

/-!
# Chordless augmentation in two arbitrary matroids

The exchange graph uses rows outside I, columns in I, and two terminals.
On a path s, row 0, col 0, row 1, ..., col (l-1), row l, t,
each matroid permits a triangular sequence of basis exchanges. The two
directions have opposite orders. No shortest-distance assumption is needed.
-/

open Set Matroid

namespace ShortcutCore

variable {V : Type*} {M A B : Matroid V} {I J : Set V} {e x : V}

/-- A circuit witnessed in the original independent set still permits an
exchange over any independent set with the same closure that contains the
remainder of that circuit. -/
theorem persistent_swap (hi : M.Indep I) (hj : M.Indep J)
    (span : M.closure J = M.closure I) (hx : x ∈ I) (hout : e ∉ I)
    (dep : ¬ M.Indep (insert e I)) (exchange : M.Indep (insert e (I \ {x})))
    (kept : ∀ y ∈ I, M.Indep (insert e (I \ {y})) → y ∈ J) :
    M.Indep (insert e J \ {x}) ∧ M.closure (insert e J \ {x}) = M.closure I := by
  have he := exchange.subset_ground (mem_insert e _)
  have hin : e ∈ M.closure I := hi.mem_closure_iff'.mpr ⟨he,fun h ↦ (dep h).elim⟩
  have hc := hi.fundCircuit_isCircuit hin hout
  have hxy : ∀ y ∈ I, y ∈ M.fundCircuit e I ↔ M.Indep (insert e (I \ {y})) := by
    intro y hy
    rw [insert_sdiff_singleton_comm (show e ≠ y from fun h ↦ hout (h.symm ▸ hy))]
    exact hi.mem_fundCircuit_iff hin hout
  have hx' := (hxy x hx).mpr exchange
  have incl : M.fundCircuit e I ⊆ insert e J := by
    intro y hy
    rcases mem_insert_iff.mp (M.fundCircuit_subset_insert e I hy) with rfl | hyi
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (kept y hyi ((hxy y hyi).mp hy))
  have hxcl := M.closure_mono (sdiff_subset_sdiff incl (Subset.refl {x}))
      (hc.mem_closure_sdiff_singleton_of_mem hx')
  have hjcl : e ∈ M.closure J := span.symm ▸ hin
  exact ⟨hj.indep_insert_sdiff_of_mem_closure hjcl hxcl (incl hx'),
    (hj.closure_insert_sdiff_eq_of_mem_closure hjcl hxcl).trans span⟩

/-- Entries of a sequence with indices in [0,k). -/
def pathPrefix (f : ℕ → V) (k : ℕ) : Set V := {v | ∃ i < k, f i = v}

@[simp] theorem prefix_zero (f : ℕ → V) : pathPrefix f 0 = ∅ := by
  ext
  simp [pathPrefix]

theorem prefix_succ (f : ℕ → V) (k : ℕ) :
    pathPrefix f (k+1) = insert (f k) (pathPrefix f k) := by
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i = k
    · exact mem_insert_iff.mpr (.inl (congrArg f h))
    · exact mem_insert_of_mem _ ⟨i,by omega,rfl⟩
  · intro hv
    rcases mem_insert_iff.mp hv with rfl | ⟨i,hi,rfl⟩
    · exact ⟨k,by omega,rfl⟩
    · exact ⟨i,by omega,rfl⟩

/-- The condition used for a sequence of swaps in a single matroid.
All exchange tests are in the initial set I. -/
structure Triangular (M : Matroid V) (I : Set V) (depart arrive : ℕ → V) (l : ℕ) : Prop where
  inside : ∀ j < l, depart j ∈ I
  outside : ∀ j < l, arrive j ∉ I
  blocked : ∀ j < l, ¬ M.Indep (insert (arrive j) I)
  diagonal : ∀ j < l, M.Indep (insert (arrive j) (I \ {depart j}))
  earlier : ∀ i j, i < j → j < l → ¬ M.Indep (insert (arrive j) (I \ {depart i}))

def swapPrefix (I : Set V) (depart arrive : ℕ → V) (k : ℕ) : Set V :=
  (I \ pathPrefix depart k) ∪ pathPrefix arrive k

variable {depart arrive : ℕ → V} {l : ℕ}

/-- Earlier removals never destroy the next required fundamental circuit. -/
theorem triangular_indep (hi : M.Indep I) (h : Triangular M I depart arrive l)
    (k : ℕ) (hk : k ≤ l) :
    M.Indep (swapPrefix I depart arrive k) ∧
      M.closure (swapPrefix I depart arrive k) = M.closure I := by
  induction k with
  | zero => simpa [swapPrefix] using hi
  | succ j ih =>
    obtain ⟨hj,hspan⟩ := ih (by omega)
    have d := h.inside j hk
    have kept : ∀ y ∈ I, M.Indep (insert (arrive j) (I \ {y})) →
        y ∈ swapPrefix I depart arrive j := by
      intro y hy hy'
      refine .inl ⟨hy,?_⟩
      rintro ⟨i,hij,rfl⟩
      exact h.earlier i j hij hk hy'
    have swap := persistent_swap hi hj hspan d (h.outside j hk)
      (h.blocked j hk) (h.diagonal j hk) kept
    have hnew : depart j ∉ insert (arrive j) (pathPrefix arrive j) := by
      rw [← prefix_succ]
      rintro ⟨i,hi',eq⟩
      exact h.outside i (by omega) (eq.symm ▸ d)
    have eq : swapPrefix I depart arrive (j+1) =
        insert (arrive j) (swapPrefix I depart arrive j) \ {depart j} := by
      unfold swapPrefix
      rw [prefix_succ, prefix_succ]
      ext y
      by_cases hy : y = depart j
      · subst y
        simpa using hnew
      · simp [hy]
    rwa [eq]

/-- Add the free row last. Equal closure gives both feasibility and the
cardinality of the intermediate set, without assuming finite rank. -/
theorem triangular_augment (hi : M.Indep I) (h : Triangular M I depart arrive l)
    (he : e ∉ I) (hf : M.Indep (insert e I)) :
    M.Indep (insert e (swapPrefix I depart arrive l)) ∧
    (insert e (swapPrefix I depart arrive l)).encard = I.encard + 1 := by
  obtain ⟨hj,hs⟩ := triangular_indep hi h l le_rfl
  have hx := (hi.insert_indep_iff_of_notMem he).mp hf
  rw [← hs] at hx
  have ho := notMem_of_mem_sdiff_closure hx
  refine ⟨(hj.insert_indep_iff_of_notMem ho).mpr hx, ?_⟩
  rw [encard_insert_of_notMem ho, ← hj.eRk_eq_encard, ← hi.eRk_eq_encard,
      ← M.eRk_closure_eq (swapPrefix I depart arrive l), hs, M.eRk_closure_eq]


/-- The arcs of an alternating path and the absence of forward chords.
Indices are zero-based, so the last row has index l. -/
structure ChordlessPath (A B : Matroid V) (I : Set V) (row col : ℕ → V)
    (l : ℕ) : Prop where
  rows : ∀ i ≤ l, row i ∉ I
  cols : ∀ i < l, col i ∈ I
  source : A.Indep (insert (row 0) I)
  sink : B.Indep (insert (row l) I)
  intoRow : ∀ i < l, A.Indep (insert (row (i+1)) (I \ {col i}))
  intoCol : ∀ i < l, B.Indep (insert (row i) (I \ {col i}))
  noSource : ∀ i < l, ¬ A.Indep (insert (row (i+1)) I)
  noSink : ∀ i < l, ¬ B.Indep (insert (row i) I)
  noRowChord : ∀ i j, i < j → j < l → ¬ A.Indep (insert (row (j+1)) (I \ {col i}))
  noColChord : ∀ i j, i < j → j < l → ¬ B.Indep (insert (row i) (I \ {col j}))

variable {row col : ℕ → V}

def backwards (f : ℕ → V) (l i : ℕ) := f (l-1-i)

theorem prefix_backwards (f : ℕ → V) (k : ℕ) :
    pathPrefix (backwards f k) k = pathPrefix f k := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨k-1-i,by omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨k-1-i,by omega,?_⟩
    unfold backwards
    rw [show k-1-(k-1-i) = i by omega]

theorem prefix_from_head (f : ℕ → V) (k : ℕ) :
    pathPrefix f (k+1) = insert (f 0) (pathPrefix (fun i => f (i+1)) k) := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact mem_insert _ _
    | succ i => exact mem_insert_of_mem _ ⟨i,by omega,rfl⟩
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | ⟨i,hi,rfl⟩
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨i+1,by omega,rfl⟩

def toggled (I : Set V) (row col : ℕ → V) (l : ℕ) : Set V :=
  (I \ pathPrefix col l) ∪ pathPrefix row (l+1)

theorem first_order (h : ChordlessPath A B I row col l) :
    Triangular A I col (fun i => row (i+1)) l :=
  ⟨h.cols,fun i hi ↦ h.rows (i+1) hi,h.noSource,h.intoRow,h.noRowChord⟩

theorem second_order (h : ChordlessPath A B I row col l) :
    Triangular B I (backwards col l) (backwards row l) l := by
  constructor
  · exact fun _ hi ↦ h.cols _ (by omega)
  · exact fun _ _ ↦ h.rows _ (by omega)
  · exact fun _ hi ↦ h.noSink _ (by omega)
  · exact fun _ hi ↦ h.intoCol _ (by omega)
  · exact fun _ _ hij hj ↦ h.noColChord _ _ (by omega) (by omega)

/-- The returned set is independent in both matroids and gains one element.
This covers the empty list of columns (a direct addition). -/
theorem chordless_augmentation (ha : A.Indep I) (hb : B.Indep I)
    (h : ChordlessPath A B I row col l) :
    A.Indep (toggled I row col l) ∧ B.Indep (toggled I row col l) ∧
    (toggled I row col l).encard = I.encard + 1 := by
  have f := triangular_augment ha (first_order h) (h.rows 0 (Nat.zero_le _)) h.source
  have g := triangular_augment hb (second_order h) (h.rows l le_rfl) h.sink
  have eq₁ : toggled I row col l =
      insert (row 0) (swapPrefix I col (fun i => row (i+1)) l) := by
    unfold toggled swapPrefix
    rw [prefix_from_head]
    ext
    simp only [mem_insert_iff,mem_union]
    tauto
  have eq₂ : toggled I row col l =
      insert (row l) (swapPrefix I (backwards col l) (backwards row l) l) := by
    unfold toggled swapPrefix
    rw [prefix_backwards,prefix_backwards,prefix_succ]
    ext
    simp only [mem_insert_iff,mem_union]
    tauto
  exact ⟨eq₁.symm ▸ f.1,eq₂.symm ▸ g.1,by rw [eq₁]; exact f.2⟩

end ShortcutCore

end

-- ExchangeSearch.lean
section

/-!
# From exchange-graph reachability to augmentation or a certificate

Reachability is defined by existence of a finite alternating walk. A shortest
such walk to the sink has no forward chord, by explicit splicing. If the sink
is unreachable, the entire reached set is a certificate. The final theorem
combines both alternatives with mathlib matroid independence and rank.
This section does not analyze how the graph search is performed or charged.
-/

open Set Matroid
namespace ShortcutCore

variable {V : Type*} {A B : Matroid V} {I : Set V} {row col : ℕ → V} {l : ℕ}

/-- Walk from the source ending in row l. -/
structure TraceToRow (A B : Matroid V) (I : Set V) (row col : ℕ → V)
    (l : ℕ) : Prop where
  rows : ∀ i ≤ l, row i ∉ I
  cols : ∀ i < l, col i ∈ I
  source : A.Indep (insert (row 0) I)
  intoRow : ∀ i < l, A.Indep (insert (row (i+1)) (I \ {col i}))
  intoCol : ∀ i < l, B.Indep (insert (row i) (I \ {col i}))

/-- Walk from source to sink. -/
structure Route (A B : Matroid V) (I : Set V) (row col : ℕ → V)
    (l : ℕ) : Prop extends TraceToRow A B I row col l where
  sink : B.Indep (insert (row l) I)

def ToSink (A B : Matroid V) (I : Set V) (l : ℕ) : Prop :=
  ∃ row col, Route A B I row col l

/-- Delete d entries beginning at index m. -/
def omitBlock (f : ℕ → V) (m d : ℕ) (i : ℕ) : V := if i < m then f i else f (i+d)

/-- A new incoming arc to a row. This includes starting at a later row. -/
theorem skip_into_row (h : Route A B I row col l) {m d : ℕ} (fit : m+d ≤ l)
    (first : m = 0 → A.Indep (insert (row d) I))
    (edge : ∀ i, i+1 = m → A.Indep (insert (row (m+d)) (I \ {col i}))) :
    ToSink A B I (l-d) := by
  refine ⟨omitBlock row m d,omitBlock col m d,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩
  · intro i hi
    unfold omitBlock
    split <;> exact h.rows _ (by omega)
  · intro i hi
    unfold omitBlock
    split <;> exact h.cols _ (by omega)
  · by_cases hm : m = 0
    · simpa [omitBlock,hm] using first hm
    · simpa [omitBlock, show 0 < m by omega] using h.source
  · intro i hi
    by_cases a : i+1 < m
    · simpa [omitBlock,a,show i < m by omega] using h.intoRow i (by omega)
    by_cases b : i < m
    · have hm : i+1 = m := by omega
      simpa [omitBlock,b,a,hm] using edge i hm
    · simpa [omitBlock,a,b,show i+1+d = i+d+1 by omega] using h.intoRow (i+d) (by omega)
  · intro i hi
    by_cases a : i < m
    · simpa [omitBlock,a] using h.intoCol i (by omega)
    · simpa [omitBlock,a] using h.intoCol (i+d) (by omega)
  · simpa [omitBlock,show ¬ l-d < m by omega,show l-d+d = l by omega] using h.sink

/-- A new outgoing arc from a row. This includes ending at an earlier row. -/
theorem skip_out_of_row (h : Route A B I row col l) {m d : ℕ} (fit : m+d ≤ l)
    (last : m+d = l → B.Indep (insert (row m) I))
    (edge : m+d < l → B.Indep (insert (row m) (I \ {col (m+d)}))) :
    ToSink A B I (l-d) := by
  refine ⟨omitBlock row (m+1) d,omitBlock col m d,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩
  · intro i hi
    unfold omitBlock
    split <;> exact h.rows _ (by omega)
  · intro i hi
    unfold omitBlock
    split <;> exact h.cols _ (by omega)
  · simpa [omitBlock] using h.source
  · intro i hi
    by_cases a : i < m
    · simpa [omitBlock,a] using h.intoRow i (by omega)
    · simpa [omitBlock,a,show i+1+d = i+d+1 by omega] using h.intoRow (i+d) (by omega)
  · intro i hi
    by_cases a : i < m
    · simpa [omitBlock,a,show i < m+1 by omega] using h.intoCol i (by omega)
    by_cases b : i = m
    · subst i
      simpa [omitBlock] using edge (by omega)
    · simpa [omitBlock,a,show ¬ i < m+1 by omega] using h.intoCol (i+d) (by omega)
  · by_cases endHere : m+d = l
    · simpa [omitBlock,show l-d = m by omega] using last endHere
    · simpa [omitBlock,show ¬ l-d < m+1 by omega,show l-d+d = l by omega] using h.sink

theorem shortest_chordless (h : Route A B I row col l)
    (shortest : ∀ d < l, ¬ ToSink A B I d) :
    ChordlessPath A B I row col l := by
  refine ⟨h.rows,h.cols,h.source,h.sink,h.intoRow,h.intoCol,?_,?_,?_,?_⟩
  · intro i hi chord
    exact shortest (l-(i+1)) (by omega) (skip_into_row h (m := 0) (by omega)
      (fun _ ↦ chord) (by intro j hj; omega))
  · intro i hi chord
    exact shortest (l-(l-i)) (by omega) (skip_out_of_row h (m := i) (by omega)
      (fun _ ↦ chord) (by intro hlt; omega))
  · intro i j hij hj chord
    apply shortest (l-(j-i)) (by omega)
    refine skip_into_row h (m := i+1) (by omega) (by intro hh; omega) ?_
    intro r hr
    rw [show r = i by omega,show i+1+(j-i) = j+1 by omega]
    exact chord
  · intro i j hij hj chord
    apply shortest (l-(j-i)) (by omega)
    refine skip_out_of_row h (m := i) (by omega) (by intro hh; omega) ?_
    intro _
    rw [show i+(j-i) = j by omega]
    exact chord

/-- Some walk suffices to guarantee a chordless augmentation. -/
theorem route_to_chordless (found : ∃ l, ToSink A B I l) :
    ∃ row col l, ChordlessPath A B I row col l := by
  classical
  obtain ⟨f,g,h⟩ := Nat.find_spec found
  exact ⟨f,g,_,shortest_chordless h (fun _ hd ↦ Nat.find_min found hd)⟩

/-- Reachability before any shortcuts are installed. -/
def reachedRows (A B : Matroid V) (I : Set V) : Set V :=
  {e | ∃ row col l, TraceToRow A B I row col l ∧ row l = e}

def reachedCols (A B : Matroid V) (I : Set V) : Set V :=
  {x | x ∈ I ∧ ∃ e ∈ reachedRows A B I, B.Indep (insert e (I \ {x}))}

def reachedSet (A B : Matroid V) (I : Set V) : Set V :=
  reachedRows A B I ∪ reachedCols A B I

variable {x e : V}

theorem start_row (he : e ∉ I) (h : A.Indep (insert e I)) :
    e ∈ reachedRows A B I := by
  refine ⟨fun _ => e, fun _ => e, 0, ⟨fun _ _ ↦ he, ?_,h,?_,?_⟩,rfl⟩ <;>
    intro i hi <;> omega

theorem reached_row_outside (he : e ∈ reachedRows A B I) : e ∉ I := by
  obtain ⟨row,col,l,h,rfl⟩ := he
  exact h.rows l le_rfl

theorem extend_trace (h : TraceToRow A B I row col l) (hxi : x ∈ I)
    (prev : B.Indep (insert (row l) (I \ {x}))) (he : e ∉ I)
    (arc : A.Indep (insert e (I \ {x}))) :
    ∃ r c, TraceToRow A B I r c (l+1) ∧ r (l+1) = e := by
  refine ⟨fun i => if i ≤ l then row i else e,
    fun i => if i < l then col i else x,⟨?_,?_,?_,?_,?_⟩,by simp⟩
  · intro i hi
    split
    · exact h.rows i (by omega)
    · exact he
  · intro i hi
    split
    · exact h.cols i (by omega)
    · exact hxi
  · simpa using h.source
  · intro i hi
    by_cases hlt : i < l
    · rw [if_pos (show i+1 ≤ l by omega), if_pos hlt]
      exact h.intoRow i hlt
    · rw [if_neg (show ¬i+1 ≤ l by omega), if_neg hlt]
      exact arc
  · intro i hi
    rw [if_pos (show i ≤ l by omega)]
    by_cases hlt : i < l
    · rw [if_pos hlt]
      exact h.intoCol i hlt
    · rw [if_neg hlt, show i = l by omega]
      exact prev

theorem extend_to_row (hx : x ∈ reachedCols A B I) (he : e ∉ I)
    (arc : A.Indep (insert e (I \ {x}))) : e ∈ reachedRows A B I := by
  obtain ⟨hxi,y,⟨row,col,l,h,rfl⟩,prev⟩ := hx
  obtain ⟨r,c,hr,hc⟩ := extend_trace h hxi prev he arc
  exact ⟨r,c,l+1,hr,hc⟩

/-- If the sink is unreachable there is no crossing arc in either matroid. -/
theorem unreachable_closed (miss : ¬ ∃ l, ToSink A B I l) :
    noCrossing A I (reachedSet A B I)ᶜ ∧ noCrossing B I (reachedSet A B I) := by
  constructor
  · intro y hy hout
    constructor
    · intro free
      exact hy (.inl (start_row hout free))
    · rintro a ⟨hai,hna⟩ arc
      have hra : a ∈ reachedSet A B I := by_contra (fun hm ↦ hna hm)
      rcases hra with row | col
      · exact reached_row_outside row hai
      · exact hy (.inl (extend_to_row col hout arc))
  · intro y hy hout
    have hr : y ∈ reachedRows A B I := hy.resolve_right (fun c ↦ hout c.1)
    constructor
    · intro free
      obtain ⟨row,col,l,h,rfl⟩ := hr
      exact miss ⟨l,row,col,h,free⟩
    · rintro a ⟨hai,hna⟩ arc
      exact hna (.inr ⟨hai,y,hr,arc⟩)

/-- Full structural dichotomy for arbitrary matroids. The first output
is an augmentation with a path witness, the second output is the precise
reachable cut and an optimality certificate. -/
theorem augment_or_certify (ha : A.Indep I) (hb : B.Indep I) :
    (∃ row col l, ChordlessPath A B I row col l ∧
       A.Indep (toggled I row col l) ∧ B.Indep (toggled I row col l) ∧
       (toggled I row col l).encard = I.encard + 1) ∨
    (sideCheck A I (reachedSet A B I)ᶜ ∧ sideCheck B I (reachedSet A B I) ∧
      A.eRk (reachedSet A B I)ᶜ + B.eRk (reachedSet A B I) = I.encard ∧
      ∀ J, A.Indep J → B.Indep J → J.encard ≤ I.encard) := by
  by_cases route : ∃ l, ToSink A B I l
  · obtain ⟨row,col,l,h⟩ := route_to_chordless route
    exact .inl ⟨row,col,l,h,chordless_augmentation ha hb h⟩
  · obtain ⟨a,b⟩ := unreachable_closed route
    have ca := noCrossing_checks ha a
    have cb := noCrossing_checks hb b
    exact .inr ⟨ca,cb,certificate_rank_sum ha hb ca cb,fun _ ↦ checker_optimal ha hb ca cb⟩

end ShortcutCore

end

-- LayerBounds.lean
section

/-!
# The two thin-layer bounds

A row in R i has distance at most 2i-1, a column in C i has distance at
most 2i. No path through depth 2H means no route with fewer than H columns.
Both estimates are derived here from matroid independence and these walks.
-/

open Set Matroid
namespace ShortcutCore

variable {V : Type*} {A B M : Matroid V} {I J W : Set V} {i j H : ℕ}

def R (A B : Matroid V) (I : Set V) (i : ℕ) : Set V :=
  {e | ∃ row col l, l < i ∧ TraceToRow A B I row col l ∧ row l = e}

def C (A B : Matroid V) (I : Set V) (i : ℕ) : Set V :=
  {x | x ∈ I ∧ ∃ e ∈ R A B I i, B.Indep (insert e (I \ {x}))}

def region (A B : Matroid V) (I : Set V) (i j : ℕ) := R A B I i ∪ C A B I j

def NoShort (A B : Matroid V) (I : Set V) (H : ℕ) :=
  ∀ l < H, ¬ ToSink A B I l

theorem R_mono (h : i ≤ j) : R A B I i ⊆ R A B I j := by
  rintro e ⟨row,col,l,hl,t,rfl⟩
  exact ⟨row,col,l,hl.trans_le h,t,rfl⟩

theorem C_mono (h : i ≤ j) : C A B I i ⊆ C A B I j := by
  rintro x ⟨hx,e,he,arc⟩
  exact ⟨hx,e,R_mono h he,arc⟩

theorem R_outside (A B : Matroid V) (I : Set V) (i : ℕ) : Disjoint I (R A B I i) := by
  apply disjoint_left.mpr
  rintro x hx ⟨row,col,l,_,t,rfl⟩
  exact t.rows l le_rfl hx

theorem C_inside (A B : Matroid V) (I : Set V) (i : ℕ) : C A B I i ⊆ I :=
  fun _ h ↦ h.1

theorem region_cols (A B : Matroid V) (I : Set V) (i j : ℕ) :
    I ∩ region A B I i j = C A B I j := by
  apply Subset.antisymm
  · rintro x ⟨hx,h|h⟩
    · exact (disjoint_left.mp (R_outside A B I i) hx h).elim
    · exact h
  · exact fun _ h ↦ ⟨h.1,.inr h⟩

/-- At odd depth 2i+1 the complement is closed on the first side. -/
theorem odd_closed (A B : Matroid V) (I : Set V) (i : ℕ) :
    noCrossing A I (region A B I (i+1) i)ᶜ := by
  intro y hy hout
  constructor
  · intro free
    apply hy
    refine .inl ⟨fun _ => y,fun _ => y,0,by omega,⟨fun _ _ ↦ hout,?_,free,?_,?_⟩,rfl⟩ <;>
      intro j hj <;> omega
  · rintro x ⟨hx,hnot⟩ arc
    have hr : x ∈ region A B I (i+1) i := by_contra (fun h ↦ hnot h)
    have hc := hr.resolve_left (disjoint_left.mp (R_outside A B I (i+1)) hx)
    obtain ⟨_,e,⟨row,col,l,hl,h,rfl⟩,prev⟩ := hc
    obtain ⟨r,c,t,heq⟩ := extend_trace h hx prev hout arc
    exact hy (.inl ⟨r,c,l+1,by omega,t,heq⟩)

/-- At even depth 2i the prefix is closed on the second side. -/
theorem even_closed (miss : NoShort A B I H) (hi : i ≤ H) :
    noCrossing B I (region A B I i i) := by
  intro y hy hout
  have hr : y ∈ R A B I i := hy.resolve_right (fun h ↦ hout h.1)
  constructor
  · intro free
    obtain ⟨row,col,l,hl,h,rfl⟩ := hr
    exact miss l (by omega) ⟨row,col,h,free⟩
  · rintro x ⟨hx,hnot⟩ arc
    exact hnot (.inr ⟨hx,y,hr,arc⟩)

section FiniteGround
variable [_root_.Finite V]

theorem side_count (hi : M.Indep I) (hj : M.Indep J) (hc : noCrossing M I W) :
    (J ∩ W).ncard ≤ (I ∩ W).ncard := by
  rw [← ENat.natCast_le_natCast, (Set.toFinite _).cast_ncard_eq,(Set.toFinite _).cast_ncard_eq]
  exact checked_side_bound hi (noCrossing_checks hi hc) hj

/-- Each successive row layer and each successive column layer contains
at least as many elements as the deficit, for any comparison solution J. -/
theorem layer_growth (ha : A.Indep I) (hb : B.Indep I) (ja : A.Indep J) (jb : B.Indep J)
    (miss : NoShort A B I H) (hi : i < H) :
    (J.ncard - I.ncard) + (C A B I i).ncard ≤ (C A B I (i+1)).ncard ∧
    (J.ncard - I.ncard) + (R A B I i).ncard ≤ (R A B I (i+1)).ncard := by
  let D := region A B I i i
  let W := region A B I (i+1) i
  let D' := region A B I (i+1) (i+1)
  have e : (J ∩ D).ncard ≤ (C A B I i).ncard := by
    rw [← region_cols A B I i i]
    exact side_count hb jb (even_closed miss hi.le)
  have e' : (J ∩ D').ncard ≤ (C A B I (i+1)).ncard := by
    rw [← region_cols A B I (i+1) (i+1)]
    exact side_count hb jb (even_closed miss hi)
  have o : (J \ W).ncard ≤ (I \ W).ncard :=
    side_count ha ja (odd_closed A B I i)
  have ni := ncard_inter_add_ncard_sdiff_eq_ncard I W
  have nw : I ∩ W = C A B I i := region_cols A B I (i+1) i
  rw [nw] at ni
  have nj := ncard_inter_add_ncard_sdiff_eq_ncard J W
  have inc := Nat.le_succ i
  have cm : C A B I i ⊆ C A B I (i+1) := C_mono inc
  have rm : R A B I i ⊆ R A B I (i+1) := R_mono inc
  constructor
  · have sub : J ∩ W ⊆ J ∩ D' :=
      inter_subset_inter (Subset.refl J) (union_subset_union (Subset.refl _) cm)
    have := ncard_le_ncard sub
    have := ncard_le_ncard cm
    omega
  · have sub : J ∩ W ⊆ J ∩ D ∪ (R A B I (i+1) \ R A B I i) := by
      rintro x ⟨hx,hr|hc⟩
      · by_cases h : x ∈ R A B I i
        · exact .inl ⟨hx,.inl h⟩
        · exact .inr ⟨hr,h⟩
      · exact .inl ⟨hx,.inr hc⟩
    have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    have := ncard_sdiff_add_ncard_of_subset rm
    omega


/-- A first-matroid basis extending I supplies free rows. -/
theorem free_rows_lower (ha : A.Indep I) (B : Matroid V) :
    A.eRank.toNat ≤ I.ncard + (R A B I 1).ncard := by
  obtain ⟨P,hp,hsub⟩ := ha.exists_isBase_superset
  have add : P \ I ⊆ R A B I 1 := by
    rintro y ⟨hy,hout⟩
    have hf := hp.indep.subset (insert_subset hy hsub)
    refine ⟨fun _ => y,fun _ => y,0,by omega,⟨fun _ _ ↦ hout,?_,hf,?_,?_⟩,rfl⟩ <;>
      intro j hj <;> omega
  have hcard : P.ncard = A.eRank.toNat := by rw [ncard_def,hp.encard_eq_eRank]
  have := ncard_le_ncard add
  have := ncard_sdiff_add_ncard_of_subset hsub
  omega

/-- No row reached by depth 2H-1 can belong to a second-matroid basis
extending I, or it would give a short route. -/
theorem reached_rows_upper (ground : A.E = B.E) (hb : B.Indep I) (miss : NoShort A B I H) :
    (R A B I H).ncard + B.eRank.toNat ≤ A.E.ncard := by
  obtain ⟨P,hp,hsub⟩ := hb.exists_isBase_superset
  have dis : Disjoint (R A B I H) P := by
    apply disjoint_left.mpr
    rintro y ⟨row,col,l,hl,t,rfl⟩ hy
    exact miss l hl ⟨row,col,t,hp.indep.subset (insert_subset hy hsub)⟩
  have hcard : P.ncard = B.eRank.toNat := by rw [ncard_def,hp.encard_eq_eRank]
  have groundR : R A B I H ⊆ A.E := by
    rintro y ⟨row,col,l,hl,t,rfl⟩
    cases l with
    | zero => exact t.source.subset_ground (mem_insert _ _)
    | succ k => exact (t.intoRow k (by omega)).subset_ground (mem_insert _ _)
  rw [← hcard,← ncard_union_eq dis]
  exact ncard_le_ncard (union_subset groundR (by rw [ground]; exact hp.subset_ground))

private theorem count_layers {d start : ℕ} (f : ℕ → ℕ)
    (h : ∀ i < H, d + f i ≤ f (i+1)) (t : ℕ) (endAt : start+t ≤ H) :
    t*d + f start ≤ f (start+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev := ih (by omega)
    have step := h (start+t) (by omega)
    rw [Nat.succ_mul,show start+t.succ = start+t+1 by omega]
    omega

/-- If there is no path through depth 2H, the deficit times H is at most
the size of any larger comparison solution and also at most the corresponding
dual bound. When J is optimum the minimum on the right equals β. -/
theorem thin_layers (ground : A.E = B.E)
    (ha : A.Indep I) (hb : B.Indep I) (ja : A.Indep J) (jb : B.Indep J)
    (miss : NoShort A B I H) :
    H * (J.ncard - I.ncard) ≤ min J.ncard
      (A.E.ncard + J.ncard - (A.eRank.toNat + B.eRank.toNat)) := by
  by_cases bigger : J.ncard ≤ I.ncard
  · simp [Nat.sub_eq_zero_of_le bigger]
  have grow := fun i hi ↦ layer_growth ha hb ja jb miss (i := i) hi
  apply le_min
  · have h := count_layers (start := 0) (fun i ↦ (C A B I i).ncard)
      (fun i hi ↦ (grow i hi).1) H (by omega)
    rw [zero_add] at h
    have := ncard_le_ncard (C_inside A B I H)
    omega
  · cases H with
    | zero => simp
    | succ k =>
      have h := count_layers (start := 1) (fun i ↦ (R A B I i).ncard)
        (fun i hi ↦ (grow i hi).2) k (by omega)
      rw [show 1+k = k+1 by omega] at h
      have h₁ := free_rows_lower ha B
      have h₂ := reached_rows_upper ground hb miss
      rw [Nat.succ_mul]
      omega

end FiniteGround
end ShortcutCore

end

-- ClippedDistances.lean
section

/-!
# Persistence of clipped breadth-first distances

The old odd complements and even prefixes have full rank on the appropriate
side. The path replaces each selected column there by a distinct new row on
the same side. Thus these rank certificates still hold after augmentation.
Layer induction gives containment for all new prefixes strictly before the
old sink depth, even for elements that change sides.
-/

open Set Matroid
namespace ShortcutCore

variable {V : Type*} {A B M : Matroid V} {I J W : Set V} {row col : ℕ → V} {l i j : ℕ}

theorem path_row_in (h : Route A B I row col l) (hj : j ≤ l) :
    row j ∈ R A B I (j+1) := by
  refine ⟨row,col,j,by omega,⟨?_,?_,h.source,?_,?_⟩,rfl⟩
  · exact fun k hk ↦ h.rows k (by omega)
  · exact fun k hk ↦ h.cols k (by omega)
  · exact fun k hk ↦ h.intoRow k (by omega)
  · exact fun k hk ↦ h.intoCol k (by omega)

theorem path_row_tight (h : Route A B I row col l) (miss : NoShort A B I l)
    (hj : j ≤ l) : row j ∉ R A B I j := by
  refine Nat.decreasingInduction' (P := fun k ↦ row k ∉ R A B I k) ?_ hj ?_
  · intro k hk _ step
    rintro ⟨r,c,d,hd,t,heq⟩
    have prev := h.intoCol k hk
    rw [← heq] at prev
    obtain ⟨r',c',t',eq⟩ := extend_trace t (h.cols k hk) prev (h.rows _ hk) (h.intoRow k hk)
    exact step ⟨r',c',d+1,by omega,t',eq⟩
  · rintro ⟨r,c,d,hd,t,heq⟩
    have endArc := h.sink
    rw [← heq] at endArc
    exact miss d hd ⟨r,c,t,endArc⟩

theorem path_col_tight (h : Route A B I row col l) (miss : NoShort A B I l)
    (hj : j < l) : col j ∉ C A B I j := by
  rintro ⟨hx,e,⟨r,c,d,hd,t,rfl⟩,prev⟩
  obtain ⟨r',c',t',eq⟩ := extend_trace t hx prev (h.rows (j+1) hj) (h.intoRow j hj)
  exact path_row_tight h miss hj ⟨r',c',d+1,by omega,t',eq⟩

theorem path_col_in (h : Route A B I row col l) (hj : j < l) :
    col j ∈ C A B I (j+1) :=
  ⟨h.cols j hj,row j,path_row_in h hj.le,h.intoCol j hj⟩

theorem path_rows_distinct (h : Route A B I row col l) (miss : NoShort A B I l)
    (hi : i ≤ l) (hj : j ≤ l) (eq : row i = row j) : i = j := by
  rcases lt_trichotomy i j with a | a | a
  · have m := path_row_in h hi
    rw [eq] at m
    exact (path_row_tight h miss hj (R_mono a m)).elim
  · exact a
  · have m := path_row_in h hj
    rw [← eq] at m
    exact (path_row_tight h miss hi (R_mono a m)).elim

section ViaCounts
variable [_root_.Finite V]

/-- The old maximum size on W is preserved when the new independent set
has at least as many members there. This forbids any new crossing arc. -/
theorem transfer_closed (hi : M.Indep I) (hc : noCrossing M I W)
    (large : (I ∩ W).ncard ≤ (J ∩ W).ncard) : noCrossing M J W := by
  intro y hy hout
  have blocked : ¬ M.Indep (insert y (J ∩ W)) := by
    intro free
    have bd := side_count hi free hc
    rw [inter_eq_self_of_subset_left (insert_subset hy inter_subset_right),
        ncard_insert_of_notMem (show y ∉ J ∩ W from fun h ↦ hout h.1)] at bd
    omega
  constructor
  · exact fun free ↦ blocked (free.subset (insert_subset_insert inter_subset_left))
  · rintro x ⟨_,hn⟩ free
    apply blocked
    apply free.subset
    refine insert_subset_insert ?_
    rintro a ⟨ha,haw⟩
    exact ⟨ha,fun (e : a = x) ↦ hn (e ▸ haw)⟩

/-- Charge each departing column in W to a distinct arriving row in W. -/
theorem replacement_count (h : Route A B I row col l) (miss : NoShort A B I l)
    (f : ℕ → ℕ) (inj : Function.Injective f) (bound : ∀ j < l, f j ≤ l)
    (toRow : ∀ j < l, col j ∈ W → row (f j) ∈ W) :
    (I ∩ W).ncard ≤ (toggled I row col l ∩ W).ncard := by
  let P : Set ℕ := {j | j < l ∧ col j ∈ W}
  have fp : P.Finite := (finite_Iio l).subset (fun _ hj ↦ hj.1)
  have free : ∀ j ∈ P, row (f j) ∈ (toggled I row col l ∩ W) \ (I ∩ W) := by
    intro j hj
    refine ⟨⟨.inr ⟨f j,?_,rfl⟩,toRow j hj.1 hj.2⟩,fun he ↦ h.rows _ (bound j hj.1) he.1⟩
    exact Nat.lt_succ_of_le (bound j hj.1)
  have fi : InjOn (fun j ↦ row (f j)) P := by
    intro a ha b hb he
    exact inj (path_rows_distinct h miss (bound a ha.1) (bound b hb.1) he)
  have extra := ncard_le_ncard_of_injOn (fun j ↦ row (f j)) free fi
  have sub : (I ∩ W) \ (toggled I row col l ∩ W) ⊆ col '' P := by
    rintro y ⟨⟨hy,hw⟩,hn⟩
    have hd : y ∈ pathPrefix col l := by
      by_contra hh
      exact hn ⟨.inl ⟨hy,hh⟩,hw⟩
    obtain ⟨j,hj,rfl⟩ := hd
    exact ⟨j,⟨hj,hw⟩,rfl⟩
  have lost := (ncard_le_ncard sub).trans (ncard_image_le fp)
  have c₁ := ncard_inter_add_ncard_sdiff_eq_ncard (I ∩ W) (toggled I row col l ∩ W)
  have c₂ := ncard_inter_add_ncard_sdiff_eq_ncard (toggled I row col l ∩ W) (I ∩ W)
  rw [inter_comm (toggled I row col l ∩ W)] at c₂
  omega

theorem odd_preserved (ha : A.Indep I) (h : Route A B I row col l)
    (miss : NoShort A B I l) (i : ℕ) :
    noCrossing A (toggled I row col l) (region A B I (i+1) i)ᶜ := by
  apply transfer_closed ha (odd_closed A B I i)
  apply replacement_count h miss Nat.succ Nat.succ_injective (fun _ hj ↦ hj)
  intro j hj hout
  have hij : i ≤ j := by
    by_contra! hlt
    exact hout (.inr (C_mono hlt (path_col_in h hj)))
  intro hr
  rcases hr with r | c
  · exact path_row_tight h miss hj (R_mono (Nat.succ_le_succ hij) r)
  · exact h.rows _ hj c.1

theorem even_preserved (hb : B.Indep I) (h : Route A B I row col l)
    (miss : NoShort A B I l) (hi : i ≤ l) :
    noCrossing B (toggled I row col l) (region A B I i i) := by
  apply transfer_closed hb (even_closed miss hi)
  apply replacement_count h miss id Function.injective_id (fun _ hj ↦ hj.le)
  intro j hj hc
  have cm : col j ∈ C A B I i :=
    hc.resolve_left (disjoint_left.mp (R_outside A B I i) (h.cols j hj))
  have hji : j < i := by
    by_contra! hge
    exact path_col_tight h miss hj (C_mono hge cm)
  exact .inl (R_mono hji (path_row_in h hj.le))

end ViaCounts

/-- A new row from a preceding column in an old even prefix must lie in
the following old odd prefix. The direct source arc is included. -/
theorem next_rows (closed : noCrossing A J (region A B I (i+1) i)ᶜ)
    (cols : C A B J i ⊆ region A B I i i) :
    R A B J (i+1) ⊆ region A B I (i+1) i := by
  rintro y ⟨r,c,d,hd,t,rfl⟩
  by_contra hn
  obtain ⟨hf,hx⟩ := closed _ hn (t.rows d le_rfl)
  cases d with
  | zero => exact hf t.source
  | succ k =>
    have prev : r k ∈ R A B J i := by
      refine ⟨r,c,k,by omega,⟨?_,?_,t.source,?_,?_⟩,rfl⟩
      · exact fun j hj ↦ t.rows j (by omega)
      · exact fun j hj ↦ t.cols j (by omega)
      · exact fun j hj ↦ t.intoRow j (by omega)
      · exact fun j hj ↦ t.intoCol j (by omega)
    have cm := t.cols k (by omega)
    have old := cols (show c k ∈ C A B J i from ⟨cm,r k,prev,t.intoCol k (by omega)⟩)
    have old' : c k ∈ region A B I (i+1) i :=
      union_subset_union (R_mono (Nat.le_succ i)) (Subset.refl _) old
    exact hx (c k) ⟨cm, fun n ↦ n old'⟩ (t.intoRow k (by omega))

theorem next_cols (closed : noCrossing B J (region A B I (i+1) (i+1)))
    (rows : R A B J (i+1) ⊆ region A B I (i+1) i) :
    C A B J (i+1) ⊆ region A B I (i+1) (i+1) := by
  rintro x ⟨hx,e,he,arc⟩
  have old : e ∈ region A B I (i+1) (i+1) :=
    union_subset_union (Subset.refl _) (C_mono (Nat.le_succ i)) (rows he)
  have hout := fun h ↦ disjoint_left.mp (R_outside A B J (i+1)) h he
  by_contra hn
  exact (closed e old hout).2 x ⟨hx,hn⟩ arc

variable [_root_.Finite V]

/-- For the old optimum distance d=2l+2 this asserts containment in the
old ball at every radius strictly below d. A former row can become a column,
and vice versa, so each target is the union of both old sides. -/
theorem clipped_prefixes (ha : A.Indep I) (hb : B.Indep I) (h : Route A B I row col l)
    (miss : NoShort A B I l) (hi : i ≤ l) :
    C A B (toggled I row col l) i ⊆ region A B I i i ∧
    R A B (toggled I row col l) (i+1) ⊆ region A B I (i+1) i := by
  induction i with
  | zero =>
    have empty : C A B (toggled I row col l) 0 ⊆ region A B I 0 0 := by
      rintro x ⟨_,_,⟨_,_,d,hd,_,_⟩,_⟩
      omega
    exact ⟨empty,next_rows (odd_preserved ha h miss 0) empty⟩
  | succ i ih =>
    have cols := next_cols (even_preserved hb h miss hi) (ih (by omega)).2
    exact ⟨cols,next_rows (odd_preserved ha h miss (i+1)) cols⟩

/-- The new augmenting distance cannot be smaller than the old one. -/
theorem sink_nondecreasing (ha : A.Indep I) (hb : B.Indep I)
    (h : Route A B I row col l) (miss : NoShort A B I l) :
    NoShort A B (toggled I row col l) l := by
  rintro k hk ⟨r,c,t⟩
  have reached := (clipped_prefixes ha hb h miss hk.le).2 (path_row_in t le_rfl)
  have old : r k ∈ region A B I (k+1) (k+1) :=
    union_subset_union (Subset.refl _) (C_mono (Nat.le_succ k)) reached
  exact (even_preserved hb h miss hk (r k) old (t.rows k le_rfl)).1 t.sink

end ShortcutCore

end

-- MatroidOracle.lean
section

/-!
# The hidden input consists of two matroids

The only permissible input-dependent queries are independence tests of
a specified subset in one of the two matroids. The optimum is a parameter
in the analysis and is never provided to the tree.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section

abbrev Duo (V : Type) := Matroid V × Matroid V

def independence (V : Type) : Set (Duo V → Prop) :=
  {q | (∃ S : Set V, q = fun i => i.1.Indep S) ∨ (∃ S : Set V, q = fun i => i.2.Indep S)}

def Side {V : Type} (M : Duo V → Matroid V) :=
  ∀ S : Set V, (fun i => (M i).Indep S) ∈ independence V

variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

theorem left_side : Side (V:=V) Prod.fst := fun S => .inl ⟨S,rfl⟩

theorem right_side : Side (V:=V) Prod.snd := fun S => .inr ⟨S,rfl⟩

def Common (i : Duo V) (S : Set V) := i.1.Indep S ∧ i.2.Indep S

def Optimal (i : Duo V) (S : Set V) :=
  Common i S ∧ ∀ J, Common i J → J.ncard ≤ S.ncard

abbrev replaceOne (N : Matroid V) (S : Set V) (y x : V) := N.Indep (insert y (S \ {x}))

theorem Side.test (h : Side M) (P : Duo V → Prop) (S : Set V) :
    Test (independence V) P (fun i => (M i).Indep S) := Test.query (h S)

theorem Side.group (h : Side M) (a : ∀ i, P i → (M i).Indep S)
    (hy : y ∉ S) (D : Finset V) (sub : ∀ x ∈ D, x ∈ S) :
    Group (independence V) P D (fun i => replaceOne (M i) S y) := by
  intro E hE
  by_cases ne : E.Nonempty
  · have inS : (E : Set V) ⊆ S := fun z hz => sub z (hE hz)
    apply (h.test P (insert y (S \ (E : Set V)))).congr
    intro i hi
    exact exchange_or (a i hi) hy inS ne
  · exact (Test.fixed False).congr fun _ _ => iff_of_false id (fun ⟨_,hx,_⟩ => ne ⟨_,hx⟩)

variable [Fintype V]

theorem to_card (S : Set V) : S.toFinset.card = S.ncard := by
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

theorem count_le (S : Set V) : S.ncard ≤ size V := by
  rw [←to_card]
  exact card_le_univ _

theorem exists_optimal (i : Duo V) : ∃ S, Optimal i S := by
  let F := univ.filter (Common i)
  have h : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,i.1.empty_indep,i.2.empty_indep⟩
  obtain ⟨S,hs,hS⟩ := exists_max_image F Set.ncard ⟨_,h⟩
  exact ⟨S,(mem_filter.mp hs).2,fun J hj => hS J (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

def best (i : Duo V) := (exists_optimal i).choose
def optimum (i : Duo V) := (best i).ncard

theorem best_ok (i : Duo V) : Optimal i (best i) := (exists_optimal i).choose_spec

theorem Common.le (h : Common i S) : S.ncard ≤ optimum i := (best_ok i).2 S h

theorem Optimal.eq (h : Optimal i S) : S.ncard = optimum i :=
  le_antisymm h.1.le (h.2 _ (best_ok i).1)

theorem of_full (h : Common i S) (g : optimum i ≤ S.ncard) : Optimal i S :=
  ⟨h,fun _ a => a.le.trans g⟩

theorem by_cut {W : Set V} (a : Common i S)
    (l : noCrossing i.1 S Wᶜ) (r : noCrossing i.2 S W) : Optimal i S := by
  refine ⟨a,?_⟩
  intro J j
  rw [← ENat.natCast_le_natCast, (Set.toFinite _).cast_ncard_eq,(Set.toFinite _).cast_ncard_eq]
  exact closed_cut_optimal a.1 a.2 l r j.1 j.2

theorem improve {row col : ℕ → V} (a : Common i S)
    (p : ChordlessPath i.1 i.2 S row col l) :
    Common i (toggled S row col l) ∧ (toggled S row col l).ncard = S.ncard+1 := by
  obtain ⟨u,v,w⟩ := chordless_augmentation a.1 a.2 p
  refine ⟨⟨u,v⟩,?_⟩
  rw [← ENat.natCast_inj,Nat.cast_add,Nat.cast_one,(Set.toFinite _).cast_ncard_eq,
    (Set.toFinite _).cast_ncard_eq,w]

theorem shortest_improve {row col : ℕ → V} (a : Common i S)
    (p : Route i.1 i.2 S row col l) (short : NoShort i.1 i.2 S l) :
    Common i (toggled S row col l) ∧ (toggled S row col l).ncard = S.ncard+1 :=
  improve a (shortest_chordless p short)

theorem thin (g : i.1.E = i.2.E) (a : Common i S) (h : NoShort i.1 i.2 S m) :
    m * (optimum i - S.ncard) ≤ optimum i :=
  (thin_layers g a.1 a.2 (best_ok i).1.1 (best_ok i).1.2 h).trans (min_le_left ..)

end
end Oracle

end

-- ExchangeAccess.lean
section

/-!
# Row access to the exchange graph

The two terminals are columns. When a group contains a real column, a
free insertion already implies an exchange with that column. Thus a
mixed group also takes at most one independence query.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

abbrev Node (V : Type) := V ⊕ Bool

abbrev pt (x : V) : Node V := .inl x
abbrev term (b : Bool) : Node V := .inr b

def incident (M : Matroid V) (S : Set V) (y : V) (b : Bool) : Node V → Prop
  | .inl x => x ∈ S ∧ replaceOne M S y x
  | .inr a => a = b ∧ M.Indep (insert y S)

def exchange (i : Duo V) (S : Set V) (a b : Node V) :=
  (∃ y ∉ S, b = pt y ∧ incident i.1 S y false a) ∨
  (∃ y ∉ S, a = pt y ∧ incident i.2 S y true b)

variable {a b : Node V}

theorem enter_row (hy : y ∉ S) :
    exchange i S a (pt y) ↔ incident i.1 S y false a := by
  constructor
  · rintro (⟨z,_,e,h⟩|⟨z,_,_,h⟩)
    · exact (Sum.inl.inj e).symm ▸ h
    · exact (hy h.1).elim
  · exact fun h => .inl ⟨_,hy,rfl,h⟩

theorem leave_row (hy : y ∉ S) :
    exchange i S (pt y) b ↔ incident i.2 S y true b := by
  constructor
  · rintro (⟨z,_,_,h⟩|⟨z,_,e,h⟩)
    · exact (hy h.1).elim
    · exact (Sum.inl.inj e).symm ▸ h
  · exact fun h => .inr ⟨_,hy,rfl,h⟩

theorem not_into_start : ¬exchange i S a (term false) := by
  simp [exchange,pt,term,incident]

theorem not_from_end : ¬exchange i S (term true) b := by
  simp [exchange,pt,term,incident]

variable [Fintype V]

def columns (S : Set V) : Finset (Node V) :=
  insert (term false) (insert (term true) (S.toFinset.image pt))

@[simp] theorem real_column : pt x ∈ columns S ↔ x ∈ S := by
  simp [columns,pt,term]

@[simp] theorem terminal_column (b : Bool) (S : Set V) : term b ∈ columns S := by
  cases b <;> simp [columns]

theorem column_count (S : Set V) : (columns S).card = S.ncard + 2 := by
  have nodup : Function.Injective (pt (V:=V)) := fun _ _ e => Sum.inl.inj e
  rw [columns,card_insert_of_notMem,card_insert_of_notMem,card_image_of_injective _ nodup,to_card]
  · simp [term,pt]
  · simp [term,pt]

theorem node_size (V : Type) [Fintype V] : size (Node V) = size V + 2 := by
  simp [Node,size,Fintype.card_sum]

theorem row_form (h : a ∉ columns S) : ∃ y ∉ S, a = pt y := by
  cases a with
  | inl y => exact ⟨y,fun e => h (real_column.mpr e),rfl⟩
  | inr b => exact (h (terminal_column b S)).elim

theorem side_of {M : Matroid V} {z : Bool} (h : incident M S y z a) : a ∈ columns S := by
  cases a with
  | inl x => exact real_column.mpr h.1
  | inr b => exact terminal_column b S

theorem exchange_bip (i : Duo V) (S : Set V) : Bip (exchange i S) (columns S) := by
  intro a b h
  rcases h with ⟨y,hy,rfl,g⟩ | ⟨y,hy,rfl,g⟩
  · exact iff_of_true (side_of g) (fun e => hy (real_column.mp e))
  · exact iff_of_false (fun e => hy (real_column.mp e)) (fun e => e (side_of g))

theorem incident_group (h : Side M) (g : ∀ i, P i → (M i).Indep S) (hy : y ∉ S) (d : Bool) :
    Group (independence V) P (columns S) (fun i => incident (M i) S y d) := by
  intro D sub
  let W : Set V := {x | pt x ∈ D}
  have incl : W ⊆ S := fun _ m => real_column.mp (sub m)
  by_cases non : W.Nonempty
  · apply (h.test P (insert y (S \ W))).congr
    intro i hi
    rw [exchange_or (g i hi) hy incl non]
    constructor
    · rintro ⟨x,m,e⟩
      exact ⟨pt x,m,incl m,e⟩
    · rintro ⟨a,ma,e⟩
      cases a with
      | inl x => exact ⟨x,ma,e.2⟩
      | inr b =>
        obtain ⟨x,hx⟩ := non
        exact ⟨x,hx,e.2.subset (Set.insert_subset_insert Set.sdiff_subset)⟩
  · by_cases md : term d ∈ D
    · apply (h.test P (insert y S)).congr
      intro i _
      constructor
      · exact fun e => ⟨term d,md,rfl,e⟩
      · rintro ⟨a,ma,e⟩
        cases a with
        | inl x => exact (non ⟨x,ma⟩).elim
        | inr b => exact e.2
    · apply (Test.fixed False).congr
      intro i _
      refine iff_of_false id ?_
      rintro ⟨a,ma,e⟩
      cases a with
      | inl x => exact non ⟨x,ma⟩
      | inr b => exact md (e.1 ▸ ma)

theorem exchange_access (common : ∀ i, P i → Common i S) :
    Access (independence V) P (columns S) (fun i => exchange i S) := by
  constructor
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := row_form hv
    intro D sub
    apply (incident_group left_side (fun i hi => (common i hi).1) hy false D sub).congr
    exact fun _ _ => exists_congr fun _ => and_congr_right fun _ => (enter_row hy).symm
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := row_form hv
    intro D sub
    apply (incident_group right_side (fun i hi => (common i hi).2) hy true D sub).congr
    exact fun _ _ => exists_congr fun _ => and_congr_right fun _ => (leave_row hy).symm
  · intro i _ _ _ a b sameSide e
    have := exchange_bip i S a b e
    tauto

end
end Oracle

end

-- DecodePath.lean
section

/-!
# From paths and cuts in the queried graph to matroid witnesses
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

def reachCut (G : Digraph (Node V)) : Set V := {x | Reach G (term false) (pt x)}

theorem cut_sides (no : ¬Reach (exchange i S) (term false) (term true)) :
    noCrossing i.1 S (reachCut (exchange i S))ᶜ ∧ noCrossing i.2 S (reachCut (exchange i S)) := by
  constructor
  · intro y out row
    change ¬Reach (exchange i S) (term false) (pt y) at out
    constructor
    · exact fun e => out (direct ((enter_row row).mpr ⟨rfl,e⟩))
    · intro x hx e
      have reach : Reach (exchange i S) (term false) (pt x) := not_not.mp hx.2
      exact out (reach.trans (direct ((enter_row row).mpr ⟨hx.1,e⟩)))
  · intro y reach row
    change Reach (exchange i S) (term false) (pt y) at reach
    constructor
    · exact fun e => no (reach.trans (direct ((leave_row row).mpr ⟨rfl,e⟩)))
    · intro x hx e
      exact hx.2 (reach.trans (direct ((leave_row row).mpr ⟨hx.1,e⟩)))

variable [Fintype V]

theorem cut_optimal (h : Common i S)
    (no : ¬Reach (exchange i S) (term false) (term true)) : Optimal i S :=
  by_cut h (cut_sides no).1 (cut_sides no).2

abbrev AugPath (i : Duo V) (S : Set V) (f : ℕ → Node V) (m : ℕ) :=
  CleanPath (exchange i S) (term false) (term true) f m

variable {f : ℕ → Node V}

theorem even_at (p : AugPath i S f m) (j : ℕ) (hj : 2*j ≤ m) : f (2*j) ∈ columns S := by
  induction j with
  | zero => simpa only [Nat.mul_zero,p.start] using terminal_column false S
  | succ j ih =>
    have a := (exchange_bip i S _ _ (p.edge (2*j) (by omega))).mp (ih (by omega))
    have b := exchange_bip i S _ _ (p.edge (2*j+1) (by omega))
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact not_not.mp (fun e => a (b.mpr e))

theorem odd_at (p : AugPath i S f m) (j : ℕ) (hj : 2*j+1 ≤ m) : f (2*j+1) ∉ columns S :=
  (exchange_bip i S _ _ (p.edge (2*j) (by omega))).mp (even_at p j (by omega))

abbrev widthOf (m : ℕ) := m/2-1

theorem path_length (p : AugPath i S f m) : m = 2*widthOf m+2 := by
  have nz : m ≠ 0 := by
    intro e
    have h := p.stop
    rw [e,p.start] at h
    simp [term] at h
  have ne : m ≠ 2*(m/2)+1 := by
    intro e
    have s := odd_at p (m/2) (by omega)
    rw [←e,p.stop] at s
    exact s (terminal_column _ _)
  unfold widthOf
  omega

variable [Inhabited V]

def unpt : Node V → V
  | .inl x => x
  | .inr _ => default

abbrev rowOf (f : ℕ → Node V) (j : ℕ) := unpt (f (2*j+1))
abbrev colOf (f : ℕ → Node V) (j : ℕ) := unpt (f (2*j+2))

theorem row_at (p : AugPath i S f m) (j : ℕ) (hj : j ≤ widthOf m) :
    f (2*j+1) = pt (rowOf f j) ∧ rowOf f j ∉ S := by
  have len := path_length p
  obtain ⟨y,hy,e⟩ := row_form (odd_at p j (by omega))
  unfold rowOf
  rw [e]
  exact ⟨rfl,hy⟩

theorem col_at (p : AugPath i S f m) (j : ℕ) (hj : j < widthOf m) :
    f (2*j+2) = pt (colOf f j) ∧ colOf f j ∈ S := by
  have len := path_length p
  have e := p.edge (2*j+1) (by omega)
  have e' := p.edge (2*j+2) (by omega)
  have c := even_at p (j+1) (by omega)
  rw [show 2*(j+1) = 2*j+2 by omega] at c
  unfold colOf
  cases a : f (2*j+2) with
  | inl x =>
    rw [a] at c
    exact ⟨rfl,real_column.mp c⟩
  | inr b =>
    cases b with
    | false => rw [a] at e; exact (not_into_start e).elim
    | true => rw [a] at e'; exact (not_from_end e').elim

theorem decode (p : AugPath i S f m) :
    ChordlessPath i.1 i.2 S (rowOf f) (colOf f) (widthOf m) := by
  have len := path_length p
  refine ⟨fun j hj => (row_at p j hj).2,fun j hj => (col_at p j hj).2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have edge := p.edge 0 (by omega)
    have row := row_at p 0 (Nat.zero_le _)
    rw [p.start,show 0+1 = 2*0+1 by decide,row.1] at edge
    exact ((enter_row row.2).mp edge).2
  · have edge := p.edge (2*widthOf m+1) (by omega)
    have row := row_at p (widthOf m) le_rfl
    rw [show 2*widthOf m+1+1 = m by omega,p.stop,row.1] at edge
    exact ((leave_row row.2).mp edge).2
  · intro j hj
    have edge := p.edge (2*j+2) (by omega)
    have row := row_at p (j+1) hj
    rw [(col_at p j hj).1,show 2*j+2+1 = 2*(j+1)+1 by omega,row.1] at edge
    exact ((enter_row row.2).mp edge).2
  · intro j hj
    have edge := p.edge (2*j+1) (by omega)
    have row := row_at p j hj.le
    rw [row.1,(col_at p j hj).1] at edge
    exact ((leave_row row.2).mp edge).2
  · intro j hj chord
    have row := row_at p (j+1) hj
    apply p.clear 0 (2*(j+1)+1) (by omega) (by omega)
    rw [p.start,row.1]
    exact (enter_row row.2).mpr ⟨rfl,chord⟩
  · intro j hj chord
    have row := row_at p j hj.le
    apply p.clear (2*j+1) m (by omega) le_rfl
    rw [p.stop,row.1]
    exact (leave_row row.2).mpr ⟨rfl,chord⟩
  · intro j k lt hk chord
    have a := col_at p j (lt.trans hk)
    have b := row_at p (k+1) hk
    apply p.clear (2*j+2) (2*(k+1)+1) (by omega) (by omega)
    rw [a.1,b.1]
    exact (enter_row b.2).mpr ⟨a.2,chord⟩
  · intro j k lt hk chord
    have a := row_at p j (lt.trans hk).le
    have b := col_at p k hk
    apply p.clear (2*j+1) (2*k+2) (by omega) (by omega)
    rw [a.1,b.1]
    exact (leave_row a.2).mpr ⟨b.2,chord⟩

end
end Oracle

end

-- AugmentTree.lean
section

/-!
# Exact augmentation in the independence model
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

def Advance (i : Duo V) (S T : Set V) :=
  (Common i T ∧ T.ncard = S.ncard + 1) ∨ (T = S ∧ Optimal i S)

variable [Fintype V] [Inhabited V]

theorem from_graph (common : ∀ i, P i → Common i S)
    (n : size V+2 ≤ 2^L) (G : Digraph (Node V)) :
    Can (independence V) (fun i => P i ∧ Complete (exchange i S) G (term false))
      (fun i T => Advance i S T)
      (fun _ _ => 4*((size V:ℝ)+2)*((L:ℝ)+1)) := by
  by_cases found : Reach G (term false) (term true)
  · have cap : size (Node V) ≤ 2^L := by rw [node_size]; exact n
    apply (erase_chords ((exchange_access common).restrict (fun _ h => h.1)) cap
      (fun i _ => exchange_bip i S) (fun _ h => h.2.1) found).map
      (fun a => toggled S (rowOf a.2) (colOf a.2) (widthOf a.1))
    intro i hi a ok
    exact ⟨.inl (improve (common i hi.1) (decode ok)),by rw [node_size]; push_cast; exact le_rfl⟩
  · apply Can.done S
    intro i hi
    have no : ¬Reach (exchange i S) (term false) (term true) := fun h => found (hi.2.2 _ h)
    exact ⟨.inr ⟨rfl,cut_optimal (common i hi.1) no⟩,by positivity⟩

def augCost (n s L c : ℕ) :=
  graphBound (n+2) L (cube (s+2)) c + 4*((n:ℝ)+2)*((L:ℝ)+1)

theorem augment (common : ∀ i, P i → Common i S) (n : size V + 2 ≤ 2^L)
    (lp : 1 ≤ L) (c : ℕ) :
    Fast (independence V) P (fun i => Advance i S)
      (fun _ _ => augCost (size V) S.ncard L c) (fun _ => epsilon L c) := by
  have cap : size (Node V) ≤ 2^L := by rw [node_size]; exact n
  have pos : 1 ≤ (columns S).card := by rw [column_count]; omega
  let _ : Inhabited (Node V) := ⟨term false⟩
  apply (graph_search (exchange_access common) cap lp pos c (term false)).bind
  intro G
  apply Can.fast
  · apply (from_graph common n G).mono
    intro i _ T ok
    exact ⟨ok,by rw [node_size,column_count,augCost]; linarith⟩
  · exact fun _ _ => by simp

theorem augmentation_theorem (S : Set V) (c : ℕ) :
    ∃ t : Tree (independence V) (Set V), ∀ i, Common i S →
      t.safe i (Advance i S) ∧
      t.cost i ≤ augCost (size V) S.ncard (bits (size V)) c + epsilon (bits (size V)) c ∧
      t.tail i (augCost (size V) S.ncard (bits (size V)) c + 1) ≤ epsilon (bits (size V)) c :=
  (augment (P:=fun i => Common i S) (fun _ h => h) (bits_cover _) (bits_pos _) c).result

end
end Oracle

end

-- Finish.lean
section

/-!
# Finishing from a thin-layer guarantee

The algorithm knows an upper bound 2K³ on the optimum. After the
shortest-path phase at most floor(2K/L) increases are possible.
Stopping when this many increases have been made also handles the
case when the bound is zero, with no additional search.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

def unitCost (n k L c : ℕ) : ℝ :=
  33000*((c:ℝ)+9)*((n:ℝ)+2)*k*(L:ℝ)^2

def finishCost (n k L c : ℕ) : ℝ :=
  66000*((c:ℝ)+9)*((n:ℝ)+2)*(k:ℝ)^2*L

theorem unit_bound (n : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ L) (c : ℕ) {s : ℕ}
    (bound : s ≤ 2*k^3) :
    augCost n s L (c+1) ≤ unitCost n k L c := by
  have k₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have l₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have h : 1 ≤ k^3 := Nat.one_le_pow _ _ hk
  have m : cube (s+2) ≤ 2*k := cube_small (by linarith)
  have mc : (cube (s+2):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast m
  have small : (L:ℝ)+1 ≤ 2*(L:ℝ)^2 := by nlinarith
  have big : 1 ≤ ((c:ℝ)+9)*k := by nlinarith [Nat.cast_nonneg (α:=ℝ) c]
  have g : 4*((n:ℝ)+2)*((L:ℝ)+1) ≤
      1000*((c:ℝ)+9)*((n:ℝ)+2)*k*(L:ℝ)^2 := by
    have cmp : (L:ℝ)+1 ≤ 250*((c:ℝ)+9)*k*(L:ℝ)^2 := by
      linarith [mul_le_mul_of_nonneg_right big (sq_nonneg (L:ℝ)),sq_nonneg (L:ℝ)]
    linarith [mul_le_mul_of_nonneg_left cmp (by positivity : (0:ℝ) ≤ (n:ℝ)+2)]
  unfold augCost graphBound unitCost
  push_cast
  have a := mul_le_mul_of_nonneg_left mc
    (show 0 ≤ 16000*((c:ℝ)+9)*((n:ℝ)+2)*(L:ℝ)^2 by positivity)
  linarith

theorem finish_bound {t : ℕ} (le : L*t ≤ 2*k) (n c : ℕ) :
    (t:ℝ)*unitCost n k L c ≤ finishCost n k L c := by
  have h : (L:ℝ)*t ≤ 2*(k:ℝ) := by exact_mod_cast le
  unfold unitCost finishCost
  linarith [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 33000*((c:ℝ)+9)*((n:ℝ)+2)*k*L by positivity)]

def depth (k L : ℕ) := k^2*L+2

def slots (n k L : ℕ) := min n (2*k/L)

theorem slots_le (n k L : ℕ) : L*slots n k L ≤ 2*k := by
  unfold slots
  exact (Nat.mul_le_mul_left L (min_le_right ..)).trans (Nat.mul_div_le _ _)

theorem slots_enough {s r n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ L) (rn : r ≤ n)
    (rk : r ≤ 2*k^3) (gap : depth k L * (r-s) ≤ r) : r-s ≤ slots n k L := by
  apply le_min (by omega)
  apply (Nat.le_div_iff_mul_le hl).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
  unfold depth at gap
  linarith [Nat.zero_le (r-s)]

variable [Fintype V] [Inhabited V]

theorem finish_aux (n : size V+2 ≤ 2^L) (hl : 1 ≤ L) (hk : 1 ≤ k) (c : ℕ)
    (bound : ∀ i, P i → optimum i ≤ 2*k^3)
    (common : ∀ i, P i → Common i S) (t : ℕ)
    (gap : ∀ i, P i → optimum i-S.ncard ≤ t) :
    Fast (independence V) P Optimal
      (fun _ _ => (t:ℝ)*unitCost (size V) k L c) (fun _ => (t:ℝ)*epsilon L (c+1)) := by
  induction t generalizing S P with
  | zero =>
    apply Can.fast
    · apply Can.done S
      intro i hi
      have := gap i hi
      exact ⟨of_full (common i hi) (by omega),by simp⟩
    · simp
  | succ t ih =>
    have one : Fast (independence V) P (fun i => Advance i S)
        (fun _ _ => unitCost (size V) k L c) (fun _ => epsilon L (c+1)) := by
      apply (augment common n hl (c+1)).mono
      exact fun i hi _ ok => ⟨ok,unit_bound _ hk hl c ((common i hi).le.trans (bound i hi)),le_rfl⟩
    apply one.bind
    intro T
    have cb : (↑(t+1):ℝ)*unitCost (size V) k L c - unitCost (size V) k L c =
        (t:ℝ)*unitCost (size V) k L c := by push_cast; ring
    have eb : (↑(t+1):ℝ)*epsilon L (c+1) - epsilon L (c+1) =
        (t:ℝ)*epsilon L (c+1) := by push_cast; ring
    simp only [cb,eb]
    by_cases e : T = S
    · subst T
      apply Can.fast
      · apply Can.done S
        intro i hi
        have opt := (hi.2.resolve_left (fun a => by have := a.2; omega)).2
        exact ⟨opt,by unfold unitCost; positivity⟩
      · exact fun _ _ => mul_nonneg (Nat.cast_nonneg _) (eps_pos ..).le
    · have inc (i : Duo V) (a : Advance i S T) := a.resolve_right (fun x => e x.1)
      apply ih (S:=T) (fun i hi => bound i hi.1) (fun i hi => (inc i hi.2).1)
      intro i hi
      have := gap i hi.1
      rw [(inc i hi.2).2]
      omega

theorem finish (n : size V+2 ≤ 2^L) (hl : 1 ≤ L) (hk : 1 ≤ k) (c : ℕ)
    (ground : ∀ i, P i → i.1.E = i.2.E)
    (bound : ∀ i, P i → optimum i ≤ 2*k^3)
    (common : ∀ i, P i → Common i S)
    (short : ∀ i, P i → NoShort i.1 i.2 S (depth k L)) :
    Fast (independence V) P Optimal
      (fun _ _ => finishCost (size V) k L c) (fun _ => epsilon L c) := by
  have enough (i : Duo V) (hi : P i) : optimum i-S.ncard ≤ slots (size V) k L :=
    slots_enough hk hl (count_le (best i)) (bound i hi)
      (thin (ground i hi) (common i hi) (short i hi))
  have le : slots (size V) k L ≤ 2^L := (min_le_left ..).trans (by omega)
  apply (finish_aux n hl hk c bound common _ enough).mono
  exact fun _ _ _ ok => ⟨ok,finish_bound (slots_le ..) _ _,eps_scale le c⟩

end
end Oracle

end

-- StoredPaths.lean
section

/-!
# Information retained in a shortest-path search

A stored witness is one and the same alternating path on every input
compatible with the answers so far. Thus a path can be used for a
subsequent augmentation without reading any unqueried incidences.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable {U W D : Set V} {row col : ℕ → V}

abbrev rowSet (i : Duo V) (S : Set V) (m : ℕ) := R i.1 i.2 S m
abbrev colSet (i : Duo V) (S : Set V) (m : ℕ) := C i.1 i.2 S m
abbrev oddSet (i : Duo V) (S : Set V) (m : ℕ) := region i.1 i.2 S (m+1) m

theorem row_out (h : y ∈ rowSet i S m) : y ∉ S :=
  fun a => Set.disjoint_left.mp (R_outside i.1 i.2 S m) a h

theorem trace_prefix (h : TraceToRow i.1 i.2 S row col l) (le : m ≤ l) :
    TraceToRow i.1 i.2 S row col m :=
  ⟨fun _ a => h.rows _ (a.trans le),fun _ a => h.cols _ (a.trans_le le),h.source,
   fun _ a => h.intoRow _ (a.trans_le le),fun _ a => h.intoCol _ (a.trans_le le)⟩

theorem next_row_iff : y ∈ rowSet i S (m+1) ↔ y ∉ S ∧
    (i.1.Indep (insert y S) ∨ ∃ x ∈ colSet i S m, replaceOne i.1 S y x) := by
  constructor
  · intro a
    refine ⟨row_out a,?_⟩
    obtain ⟨r,c,t,lt,h,rfl⟩ := a
    cases t with
    | zero => exact .inl h.source
    | succ t =>
      have g : r t ∈ rowSet i S m :=
        ⟨r,c,t,by omega,trace_prefix h (Nat.le_succ _),rfl⟩
      exact .inr ⟨c t,⟨h.cols _ (by omega),r t,g,h.intoCol _ (by omega)⟩,h.intoRow t (by omega)⟩
  · rintro ⟨out,a|⟨x,⟨inside,z,⟨r,c,t,lt,h,rfl⟩,e⟩,b⟩⟩
    · exact ⟨fun _ => y,fun _ => y,0,by omega,
        ⟨fun _ _ => out,by omega,a,by omega,by omega⟩,rfl⟩
    · obtain ⟨r',c',t',e'⟩ := extend_trace h inside e out b
      exact ⟨r',c',t+1,by omega,t',e'⟩

theorem stored_extension (h : TraceToRow i.1 i.2 S row col l) (hx : x ∈ S)
    (a : replaceOne i.2 S (row l) x) (out : y ∉ S) (b : replaceOne i.1 S y x) :
    TraceToRow i.1 i.2 S (fun j => if j ≤ l then row j else y)
      (fun j => if j < l then col j else x) (l+1) := by
  refine ⟨?_,?_,by simpa using h.source,?_,?_⟩
  · intro j hj
    split
    · exact h.rows j (by omega)
    · exact out
  · intro j hj
    split
    · exact h.cols j (by omega)
    · exact hx
  · intro j hj
    by_cases e : j < l
    · rw [if_pos (by omega : j+1 ≤ l),if_pos e]
      exact h.intoRow _ e
    · rw [if_neg (by omega : ¬j+1 ≤ l),if_neg e]
      exact b
  · intro j hj
    rw [if_pos (by omega : j ≤ l)]
    by_cases e : j < l
    · rw [if_pos e]
      exact h.intoCol _ e
    · rw [if_neg e,show j = l by omega]
      exact a

def RowPaths (P : Duo V → Prop) (S D : Set V) (m : ℕ) :=
  ∀ y ∈ D, ∃ r c t, t < m ∧ r t = y ∧ ∀ i, P i → TraceToRow i.1 i.2 S r c t

def ColPaths (P : Duo V → Prop) (S W : Set V) (m : ℕ) :=
  ∀ x ∈ W, ∃ r c t, t < m ∧ ∀ i, P i →
      TraceToRow i.1 i.2 S r c t ∧ replaceOne i.2 S (r t) x

theorem RowPaths.restrict {P' : Duo V → Prop} (h : RowPaths P S D m)
    (sub : ∀ i, P' i → P i) : RowPaths P' S D m := by
  intro y hy
  obtain ⟨r,c,t,lt,eq,a⟩ := h y hy
  exact ⟨r,c,t,lt,eq,fun i hi => a i (sub i hi)⟩

theorem ColPaths.restrict {P' : Duo V → Prop} (h : ColPaths P S W m)
    (sub : ∀ i, P' i → P i) : ColPaths P' S W m := by
  intro x hx
  obtain ⟨r,c,t,lt,a⟩ := h x hx
  exact ⟨r,c,t,lt,fun i hi => a i (sub i hi)⟩

theorem RowPaths.sink (h : RowPaths P S D (m+1))
    (miss : ∀ i, P i → NoShort i.1 i.2 S m) (ad : ∃ i, P i)
    (hy : y ∈ D) (free : ∀ i, P i → i.2.Indep (insert y S)) :
    ∃ r c, ∀ i, P i → Route i.1 i.2 S r c m := by
  obtain ⟨r,c,t,lt,rfl,a⟩ := h y hy
  have p (i : Duo V) (hi : P i) : Route i.1 i.2 S r c t := ⟨a i hi,free i hi⟩
  obtain ⟨i,hi⟩ := ad
  have eq : t = m := by
    have : ¬ t < m := fun u => miss i hi _ u ⟨r,c,p i hi⟩
    omega
  subst t
  exact ⟨r,c,p⟩

theorem no_sink_step (h : NoShort i.1 i.2 S m)
    (none : ∀ y ∈ rowSet i S (m+1) \ rowSet i S m, ¬i.2.Indep (insert y S)) :
    NoShort i.1 i.2 S (m+1) := by
  rintro t lt ⟨r,c,p⟩
  have e : r t ∈ rowSet i S (m+1) := ⟨r,c,t,lt,p.toTraceToRow,rfl⟩
  have nz : r t ∉ rowSet i S m := by
    rintro ⟨r',c',d,l',g,e'⟩
    exact h d l' ⟨r',c',g,by rw [e']; exact p.sink⟩
  exact none _ ⟨e,nz⟩ p.sink

end
end Oracle

end

-- OddLayer.lean
section

/-!
# The row step of a breadth-first search

Only eligible, undiscovered rows are tested. A negative answer costs
one query. We pay for binary search only on the newly reached rows.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable [Fintype V] {U W D U' : Set V} {f : V → Node V}

def elems (S : Set V) := S.toFinset

@[simp] theorem elems_card (S : Set V) : (elems S).card = S.ncard := to_card S

@[simp] theorem in_elems : x ∈ elems S ↔ x ∈ S := Set.mem_toFinset

def sources (W : Set V) : Finset (Node V) := insert (term false) (W.toFinset.image pt)

@[simp] theorem source_real : pt x ∈ sources W ↔ x ∈ W := by
  simp [sources,pt,term]

@[simp] theorem source_start (W : Set V) : term false ∈ sources W := mem_insert_self _ _

theorem sources_subset (h : W ⊆ S) : sources W ⊆ columns S := by
  intro a ha
  cases a with
  | inl x => exact real_column.mpr (h (source_real.mp ha))
  | inr b => exact terminal_column b _

def candidates (S U D : Set V) := D \ (S ∪ U)

def seen (S W : Set V) (i : Duo V) (y : V) :=
  ∃ a ∈ sources W, incident i.1 S y false a

theorem seen_iff (out : y ∉ S) (eq : W = colSet i S m) :
    seen S W i y ↔ y ∈ rowSet i S (m+1) := by
  subst W
  rw [next_row_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨out,?_⟩
    cases a with
    | inr _ => exact .inl h.2
    | inl _ => exact .inr ⟨_,source_real.mp ha,h.2⟩
  · rintro ⟨_,e|⟨x,hx,e⟩⟩
    · exact ⟨term false,source_start _,rfl,e⟩
    · exact ⟨pt x,source_real.mpr hx,hx.1,e⟩

theorem identify_rows (U : Set V) (g : W = colSet i S m)
    (bound : oddSet i S m ⊆ D) :
    (elems (candidates S U D)).filter (seen S W i) = elems (rowSet i S (m+1) \ U) := by
  ext y
  simp only [mem_filter,in_elems,Set.mem_sdiff,candidates,Set.mem_union]
  constructor
  · rintro ⟨⟨_,h⟩,a⟩
    exact ⟨(seen_iff (fun t => h (.inl t)) g).mp a,fun t => h (.inr t)⟩
  · rintro ⟨a,b⟩
    have out := row_out a
    exact ⟨⟨bound (.inl a),fun z => z.elim out b⟩,(seen_iff out g).mpr a⟩

def RowAnswer (i : Duo V) (S U W : Set V) (m : ℕ) (u : Set V × (V → Node V)) :=
  u.1 = rowSet i S (m+1) ∧
  ∀ y ∈ u.1 \ U, u.2 y ∈ sources W ∧ incident i.1 S y false (u.2 y)

theorem query_rows (common : ∀ i, P i → Common i S) (n : size V + 2 ≤ 2^L)
    (rows : ∀ i, P i → U = rowSet i S m) (cols : ∀ i, P i → W = colSet i S m)
    (bound : ∀ i, P i → oddSet i S m ⊆ D) :
    Can (independence V) P (fun i => RowAnswer i S U W m)
      (fun _ u => ((candidates S U D).ncard:ℝ) + (L:ℝ)*(u.1 \ U).ncard) := by
  apply Can.byWitness
  intro i₀ hi₀
  have sub : W ⊆ S := by rw [cols i₀ hi₀]; exact C_inside ..
  let E := elems (candidates S U D)
  have g (y : V) (hy : y ∈ E) :
      Group (independence V) P (sources W) (fun i => incident i.1 S y false) := by
    have e : y ∈ candidates S U D := in_elems.mp hy
    exact (incident_group left_side (fun i hi => (common i hi).1)
      (y:=y) (fun z => e.2 (.inl z)) false).restrict (sources_subset sub) (fun _ => id)
  apply (readSet E (seen S W) (fun y hy => g y hy _ (Subset.refl _))).bind
  intro F
  let P' := fun i => P i ∧ F = E.filter (seen S W i)
  have mem (i : Duo V) (hi : P' i) : F = elems (rowSet i S (m+1) \ U) :=
    hi.2.trans (identify_rows U (cols i hi.1) (bound i hi.1))
  have eq (i : Duo V) (hi : P' i) : U ∪ (F : Set V) = rowSet i S (m+1) := by
    rw [mem i hi,rows i hi.1]
    ext y
    have imp : y ∈ rowSet i S m → y ∈ rowSet i S (m+1) := fun h => R_mono (Nat.le_succ _) h
    simp only [Set.mem_union,mem_coe,in_elems,Set.mem_sdiff]
    tauto
  apply Can.byWitness
  intro j hj
  have each (y : V) (hy : y ∈ F) :
      Can (independence V) P' (fun i a => a ∈ sources W ∧ incident i.1 S y false a)
        (fun _ _ => (L:ℝ)) := by
    have he : y ∈ E := (mem_filter.mp (hj.2 ▸ hy)).1
    have d := (g y he).restrict (Subset.refl _) (P':=P') (fun _ h => h.1)
    apply d.find _ _ (small _ (show size (Node V) ≤ 2^L by rw [node_size]; exact n))
    intro i hi
    have ey : y ∈ E.filter (seen S W i) := hi.2 ▸ hy
    exact (mem_filter.mp ey).2
  let _ : Inhabited (Node V) := ⟨term false⟩
  apply (Can.gather F (fun y i a => a ∈ sources W ∧ incident i.1 S y false a)
    (fun _ _ _ => (L:ℝ)) each).map (fun f => (U ∪ (F : Set V),f))
  intro i hi f hf
  have d : F = elems ((U ∪ (F : Set V)) \ U) := by
    rw [eq i hi]
    exact mem i hi
  refine ⟨⟨eq i hi,?_⟩,?_⟩
  · intro y hy
    exact hf y (by rw [d]; exact in_elems.mpr hy)
  · have num := congrArg Finset.card d
    rw [elems_card] at num
    unfold E
    rw [sum_const,nsmul_eq_mul,num,elems_card]
    linarith

theorem row_paths (a : ∀ i, P i → RowAnswer i S U W m (U',f))
    (paths : ColPaths P S W m) (ad : ∃ i, P i) :
    RowPaths P S (U' \ U) (m+1) := by
  intro y hy
  obtain ⟨i,hi⟩ := ad
  have out : y ∉ S := row_out (show y ∈ rowSet i S (m+1) by rw [←(a i hi).1]; exact hy.1)
  have d (j : Duo V) (hj : P j) : f y ∈ sources W ∧ incident j.1 S y false (f y) :=
    (a j hj).2 y hy
  cases e : f y with
  | inl x =>
    have get (j : Duo V) (hj : P j) : pt x ∈ sources W ∧ x ∈ S ∧ replaceOne j.1 S y x := by
      have g := d j hj
      rw [e] at g
      exact g
    obtain ⟨r,c,t,lt,z⟩ := paths x (source_real.mp (get i hi).1)
    refine ⟨fun j => if j ≤ t then r j else y,fun j => if j < t then c j else x,
      t+1,by omega,by simp,?_⟩
    intro j hj
    exact stored_extension (z j hj).1 (get j hj).2.1 (z j hj).2 out (get j hj).2.2
  | inr b =>
    refine ⟨fun _ => y,fun _ => y,0,by omega,rfl,?_⟩
    intro j hj
    have g := (d j hj).2
    rw [e] at g
    exact ⟨fun _ _ => out,by omega,g.2,by omega,by omega⟩

end
end Oracle

end

-- EvenLayer.lean
section

/-!
# The column step and the terminal check

A row is processed just when it is first reached. Once a column is
reported, it is removed from the target set of the remaining row tests.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable [Fintype V] {U W U' W' : Set V} {D : Set (V × V)}

def colHits (S U U' W : Set V) (i : Duo V) :=
  hits (elems (U' \ U)) (elems (S \ W))
    (fun i : Duo V => replaceOne i.2 S) i

theorem identify_cols (h : U = rowSet i S m) (g : W = colSet i S m)
    (r : U' = rowSet i S (m+1)) :
    colHits S U U' W i = elems (colSet i S (m+1) \ W) := by
  ext x
  simp only [colHits,hits,mem_filter,in_elems,Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hx,nw⟩,y,⟨hy,_⟩,a⟩
    exact ⟨⟨hx,y,show y ∈ rowSet i S (m+1) from r ▸ hy,a⟩,nw⟩
  · rintro ⟨⟨hx,y,hy,e⟩,nw⟩
    refine ⟨⟨hx,nw⟩,y,⟨r.symm ▸ hy,?_⟩,e⟩
    exact fun u => nw (g.symm ▸ (show x ∈ colSet i S m from ⟨hx,y,show y ∈ rowSet i S m from h ▸ u,e⟩))

def ColGood (S U U' W : Set V) (i : Duo V) (p : V × V) :=
  p.1 ∈ U' \ U ∧ p.2 ∈ S \ W ∧ replaceOne i.2 S p.1 p.2

def ColAnswer (i : Duo V) (S U U' W : Set V) (m : ℕ) (out : Set V × Set (V × V)) :=
  out.1 = colSet i S (m+1) ∧
  (∀ w ∈ out.2, ColGood S U U' W i w) ∧
  ∀ x ∈ out.1 \ W, ∃ w ∈ out.2, w.2 = x

theorem query_cols [Inhabited V] (common : ∀ i, P i → Common i S) (n : size V + 2 ≤ 2^L)
    (rows : ∀ i, P i → U = rowSet i S m) (cols : ∀ i, P i → W = colSet i S m)
    (newr : ∀ i, P i → U' = rowSet i S (m+1)) :
    Can (independence V) P (fun i => ColAnswer i S U U' W m)
      (fun _ out => ((U' \ U).ncard:ℝ) + ((L:ℝ)+1)*(out.1 \ W).ncard) := by
  apply Can.byWitness
  intro i₀ hi₀
  let F := elems (U' \ U)
  let T := elems (S \ W)
  have g (y : V) (hy : y ∈ F) : Group (independence V) P T (fun i => replaceOne i.2 S y) := by
    have a : y ∈ U' := (in_elems.mp hy).1
    have b := row_out (show y ∈ rowSet i₀ S (m+1) by rw [←newr i₀ hi₀]; exact a)
    exact right_side.group (fun i hi => (common i hi).2) b T (fun _ e => (in_elems.mp e).1)
  have q := cover_report (U:=F) (T:=T) (l:=0) (fun i : Duo V => replaceOne i.2 S)
    (ColGood S U U' W) (fun x w => w.2 = x) (small T (show size V ≤ 2^L by omega)) g
    (fun y hy x hx => Can.done (y,x) fun _ hi =>
      ⟨⟨⟨in_elems.mp hy,in_elems.mp hx,hi.2⟩,rfl⟩,by simp⟩)
  apply q.map (fun D => (W ∪ {x | ∃ w ∈ D, w.2 = x},D))
  intro i hi D hd
  have H : Covered (elems (colSet i S (m+1) \ W)) (ColGood S U U' W i)
      (fun x w => w.2 = x) D := by
    rw [← identify_cols (rows i hi) (cols i hi) (newr i hi)]
    exact hd
  have eq : W ∪ {x | ∃ w ∈ D, w.2 = x} = colSet i S (m+1) := by
    ext x
    constructor
    · rintro (a|⟨w,mw,rfl⟩)
      · exact C_mono (Nat.le_succ m) (show x ∈ colSet i S m by rw [←cols i hi]; exact a)
      · obtain ⟨r,t,e⟩ := H.1 w mw
        exact ⟨t.1,w.1,by rw [←show U' = R i.1 i.2 S (m+1) from newr i hi]; exact r.1,e⟩
    · intro a
      by_cases b : x ∈ W
      · exact .inl b
      · exact .inr (H.2 _ (in_elems.mpr ⟨a,b⟩))
  refine ⟨⟨eq,H.1,?_⟩,?_⟩
  · intro x hx
    apply H.2
    exact in_elems.mpr ⟨by rw [←eq]; exact hx.1,hx.2⟩
  · change (F.card:ℝ) + ((L:ℝ)+1+↑(0:ℕ))*(colHits S U U' W i).card ≤ _
    rw [identify_cols (rows i hi) (cols i hi) (newr i hi)]
    simp only [F,elems_card,eq,Nat.cast_zero,add_zero,le_refl]

omit [Fintype V] in
theorem col_paths (a : ∀ i, P i → ColAnswer i S U U' W m (W',D))
    (paths : RowPaths P S (U' \ U) (m+1)) (old : ColPaths P S W m)
    (ad : ∃ i, P i) : ColPaths P S W' (m+1) := by
  intro x hx
  by_cases e : x ∈ W
  · obtain ⟨r,c,t,lt,p⟩ := old x e
    exact ⟨r,c,t,by omega,p⟩
  obtain ⟨i,hi⟩ := ad
  obtain ⟨w,mw,rfl⟩ := (a i hi).2.2 x ⟨hx,e⟩
  obtain ⟨r,c,t,lt,eq,p⟩ := paths _ ((a i hi).2.1 w mw).1
  exact ⟨r,c,t,lt,fun j hj => ⟨p j hj,by rw [eq]; exact ((a j hj).2.1 w mw).2.2⟩⟩

def sinkHits (S F : Set V) (i : Duo V) := (elems F).filter (fun y => i.2.Indep (insert y S))

theorem query_sink (P : Duo V → Prop) (S F : Set V) :
    Can (independence V) P (fun i D => D = sinkHits S F i) (fun _ _ => (F.ncard:ℝ)) := by
  apply (readSet (elems F) (fun i : Duo V => fun y => i.2.Indep (insert y S))
    (fun y _ => right_side.test P (insert y S))).mono
  exact fun _ _ _ h => ⟨h,by rw [elems_card]⟩

end
end Oracle

end

-- LayerCredit.lean
section

/-!
# Reusing the odd prefixes

At index j the stored set contains the rows at distances at most 2j+1
and the columns at distances at most 2j. A failed test permanently
removes its row from this stored set. At a shortest augmentation the
entire updated family remains valid, even for elements changing sides.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

abbrev Labels (V : Type) := ℕ → Set V
def initial (V : Type) : Labels V := fun _ => Set.univ

def mark (D : Labels V) (m : ℕ) (Z : Set V) : Labels V :=
  fun j => if j = m then Z else D j

structure Bounds (i : Duo V) (S : Set V) (D : Labels V) (H : ℕ) : Prop where
  valid : ∀ j < H, oddSet i S j ⊆ D j
  guard : ∀ j < H, D j ≠ Set.univ → NoShort i.1 i.2 S j

def Recorded (i : Duo V) (S : Set V) (D : Labels V) (m : ℕ) :=
  ∀ j < m, D j = oddSet i S j

variable {D : Labels V} {H : ℕ} {U U' W W' : Set V}

theorem initially (i : Duo V) (S : Set V) (H : ℕ) : Bounds i S (initial V) H :=
  ⟨fun _ _ => Set.subset_univ _,fun _ _ e => (e rfl).elim⟩

theorem advance_labels (b : Bounds i S D H) (e : Recorded i S D m)
    (miss : NoShort i.1 i.2 S m) (u : U' = rowSet i S (m+1)) (w : W = colSet i S m) :
    Bounds i S (mark D m (U' ∪ W)) H ∧ Recorded i S (mark D m (U' ∪ W)) (m+1) := by
  have eq : U' ∪ W = oddSet i S m := by rw [u,w]; rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    by_cases same : j = m
    · subst j
      rw [mark,if_pos rfl,eq]
    · rw [mark,if_neg same]
      exact b.valid _ hj
  · intro j hj a
    by_cases same : j = m
    · exact same.symm ▸ miss
    · rw [mark,if_neg same] at a
      exact b.guard j hj a
  · intro j hj
    by_cases same : j = m
    · subst j
      rw [mark,if_pos rfl,eq]
    · rw [mark,if_neg same]
      exact e _ (by omega)

variable [Fintype V]

theorem reuse {r c : ℕ → V} (a : Common i S) (b : Bounds i S D H)
    (e : Recorded i S D (m+1))
    (p : Route i.1 i.2 S r c m) (miss : NoShort i.1 i.2 S m) :
    Bounds i (toggled S r c m) D H := by
  constructor
  · intro j hj
    by_cases all : D j = Set.univ
    · rw [all]
      exact Set.subset_univ _
    have le : j ≤ m := le_of_not_gt fun lt => b.guard j hj all m lt ⟨r,c,p⟩
    rw [e j (by omega)]
    obtain ⟨cols,rows⟩ := clipped_prefixes a.1 a.2 p miss le
    exact Set.union_subset rows (cols.trans
      (Set.union_subset_union (R_mono (Nat.le_succ _)) (Set.Subset.refl _)))
  · intro j hj part
    have le : j ≤ m := le_of_not_gt fun lt => b.guard j hj part m lt ⟨r,c,p⟩
    exact fun k hk => sink_nondecreasing a.1 a.2 p miss k (hk.trans_le le)

/-- Total number of elements still eligible at the H odd depths. -/
def balance (D : Labels V) (H : ℕ) : ℝ := ∑ j ∈ range H, ((D j).ncard:ℝ)

omit [Fintype V] in
theorem balance_pos (D : Labels V) (H : ℕ) : 0 ≤ balance D H :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem initial_balance (V : Type) [Fintype V] (H : ℕ) :
    balance (initial V) H = (H:ℝ)*size V := by simp [balance,initial,size,nsmul_eq_mul]

omit [Fintype V] in
theorem balance_mark (D : Labels V) (Z : Set V) (h : m < H) :
    balance D H - balance (mark D m Z) H = ((D m).ncard:ℝ) - Z.ncard := by
  unfold balance
  rw [←sum_sub_distrib,sum_eq_single_of_mem m (mem_range.mpr h)]
  · simp [mark]
  · intro j _ ne
    simp [mark,ne]

theorem odd_charge (U : Set V) (w : W = colSet i S m)
    (v : U' = rowSet i S (m+1)) (b : Bounds i S D H) (h : m < H) :
    ((candidates S U (D m)).ncard:ℝ) ≤ balance D H - balance (mark D m (U' ∪ W)) H +
      (U' \ U).ncard := by
  have inc : U' ∪ W ⊆ D m := by rw [v,w]; exact b.valid m h
  have cov : candidates S U (D m) ⊆ (D m \ (U' ∪ W)) ∪ (U' \ U) := by
    rintro x ⟨d,e⟩
    by_cases row : x ∈ U'
    · exact .inr ⟨row,fun a => e (.inr a)⟩
    · refine .inl ⟨d,fun a => ?_⟩
      rcases a with t|t
      · exact row t
      · have ws : W ⊆ S := by rw [w]; exact C_inside ..
        exact e (.inl (ws t))
  have z := (Set.ncard_le_ncard cov).trans (Set.ncard_union_le _ _)
  have y := Set.ncard_sdiff_add_ncard_of_subset inc
  rw [balance_mark _ _ h,sub_add_eq_add_sub,le_sub_iff_add_le]
  exact_mod_cast (show (candidates S U (D m)).ncard + (U' ∪ W).ncard ≤
    (D m).ncard + (U' \ U).ncard by omega)

def scanCredit (V : Type) [Fintype V] (U W : Set V) (L : ℕ) : ℝ :=
  ((L:ℝ)+3)*((size V:ℝ)-U.ncard-W.ncard)

theorem scan_pos (u : U = rowSet i S m) (w : W = colSet i S m) (L : ℕ) :
    0 ≤ scanCredit V U W L := by
  have dis : Disjoint U W := by
    rw [u,w]
    exact Disjoint.mono_right (C_inside ..) (R_outside ..).symm
  have le := count_le (U ∪ W)
  rw [Set.ncard_union_eq dis] at le
  have le' : (U.ncard:ℝ)+W.ncard ≤ size V := by exact_mod_cast le
  exact mul_nonneg (by positivity) (by linarith)

theorem scan_drop (u : U = rowSet i S m) (w : W = colSet i S m)
    (v : U' = rowSet i S (m+1)) (z : W' = colSet i S (m+1)) (L : ℕ) :
    scanCredit V U W L - scanCredit V U' W' L =
      ((L:ℝ)+3)*((U' \ U).ncard+(↑(W' \ W).ncard:ℝ)) := by
  have a : U ⊆ U' := by rw [u,v]; exact R_mono (Nat.le_succ _)
  have d : W ⊆ W' := by rw [w,z]; exact C_mono (Nat.le_succ _)
  have t : ((U' \ U).ncard:ℝ)+U.ncard = U'.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset a
  have q : ((W' \ W).ncard:ℝ)+W.ncard = W'.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset d
  unfold scanCredit
  rw [←t,←q]
  ring

end
end Oracle

end

-- BreadthStep.lean
section

/-!
# One pair of breadth-first layers in the independence model

The updated stored sets and the two frontiers pay for the entire step.
The terminal check is included, even on the last step.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable {D : Labels V} {H : ℕ} {U W : Set V}

structure State (P : Duo V → Prop) (S : Set V) (D : Labels V)
    (H m : ℕ) (U W : Set V) : Prop where
  common : ∀ i, P i → Common i S
  bounds : ∀ i, P i → Bounds i S D H
  record : ∀ i, P i → Recorded i S D m
  miss : ∀ i, P i → NoShort i.1 i.2 S m
  rows : ∀ i, P i → U = rowSet i S m
  cols : ∀ i, P i → W = colSet i S m
  paths : ColPaths P S W m

structure Layer (V : Type) where
  rows : Set V
  parent : V → Node V
  cols : Set V
  edges : Set (V × V)
  ends : Finset V

abbrev updated (D : Labels V) (m : ℕ) (W : Set V) (a : Layer V) :=
  mark D m (a.rows ∪ W)

variable [Fintype V] {a : Layer V}

structure Observed (i : Duo V) (S U W : Set V) (m : ℕ) (a : Layer V) : Prop where
  row : RowAnswer i S U W m (a.rows,a.parent)
  col : ColAnswer i S U a.rows W m (a.cols,a.edges)
  endEq : a.ends = sinkHits S (a.rows \ U) i

def available (D : Labels V) (H L : ℕ) (U W : Set V) :=
  balance D H + scanCredit V U W L

theorem State.step [Inhabited V] (st : State P S D H m U W)
    (n : size V + 2 ≤ 2^L) (lt : m < H) :
    Can (independence V) P (fun i => Observed i S U W m)
      (fun _ a => available D H L U W -
        available (updated D m W a) H L a.rows a.cols) := by
  apply (query_rows st.common n st.rows st.cols (fun i h => (st.bounds i h).valid m lt)).bind
  intro r
  apply (query_cols (fun i h => st.common i h.1) n (fun i h => st.rows i h.1)
    (fun i h => st.cols i h.1) (U':=r.1) (fun _ h => h.2.1)).bind
  intro c
  apply (query_sink _ S (r.1 \ U)).map (fun z => ⟨r.1,r.2,c.1,c.2,z⟩)
  intro i hi z hz
  refine ⟨⟨hi.1.2,hi.2,hz⟩,?_⟩
  have u := st.rows i hi.1.1
  have w := st.cols i hi.1.1
  have v : r.1 = rowSet i S (m+1) := hi.1.2.1
  have t : c.1 = colSet i S (m+1) := hi.2.1
  have a := odd_charge U w v (st.bounds i hi.1.1) lt
  have b := scan_drop u w v t L
  dsimp only [available,updated]
  linarith [Nat.cast_nonneg (α:=ℝ) (c.1 \ W).ncard]

theorem Observed.freshRows (h : ∀ i, P i → Observed i S U W m a)
    (col : ColPaths P S W m) (ad : ∃ i, P i) :
    RowPaths P S (a.rows \ U) (m+1) :=
  row_paths (fun i hi => (h i hi).row) col ad

def afterLayer (P : Duo V → Prop) (S U W : Set V) (m : ℕ) (a : Layer V) :=
  fun i => P i ∧ Observed i S U W m a

theorem State.pass (st : State P S D H m U W) (empty : ¬a.ends.Nonempty)
    (ad : ∃ i, afterLayer P S U W m a i) :
    State (afterLayer P S U W m a) S (updated D m W a) H (m+1) a.rows a.cols := by
  let P' := afterLayer P S U W m a
  have known (i : Duo V) (hi : P' i) := hi.2
  have cp := st.paths.restrict (P':=P') (fun _ e => e.1)
  have rp := Observed.freshRows known cp ad
  have lab (i : Duo V) (hi : P' i) :=
    advance_labels (st.bounds i hi.1) (st.record i hi.1) (st.miss i hi.1)
      (show a.rows = rowSet i S (m+1) from hi.2.row.1) (st.cols i hi.1)
  refine ⟨fun i hi => st.common i hi.1,fun i hi => (lab i hi).1,fun i hi => (lab i hi).2,
    ?_,fun _ h => h.2.row.1,fun _ h => h.2.col.1,
    col_paths (fun i hi => (known i hi).col) rp cp ad⟩
  intro i hi
  apply no_sink_step (st.miss i hi.1)
  intro y hy free
  apply empty
  refine ⟨y,?_⟩
  rw [hi.2.endEq]
  apply mem_filter.mpr
  refine ⟨in_elems.mpr ?_,free⟩
  rw [show a.rows = rowSet i S (m+1) from hi.2.row.1,st.rows i hi.1]
  exact hy

theorem State.found (st : State P S D H m U W) (yes : a.ends.Nonempty)
    (ad : ∃ i, afterLayer P S U W m a i) :
    ∃ T : Set V, ∀ i, afterLayer P S U W m a i →
      Common i T ∧ T.ncard = S.ncard+1 ∧ Bounds i T (updated D m W a) H := by
  let P' := afterLayer P S U W m a
  have cp := st.paths.restrict (P':=P') (fun _ e => e.1)
  have rp := Observed.freshRows (P:=P') (fun _ h => h.2) cp ad
  obtain ⟨y,hy⟩ := yes
  have get (i : Duo V) (hi : P' i) : y ∈ a.rows \ U ∧ i.2.Indep (insert y S) := by
    have e : y ∈ sinkHits S (a.rows \ U) i := hi.2.endEq ▸ hy
    exact ⟨in_elems.mp (mem_filter.mp e).1,(mem_filter.mp e).2⟩
  obtain ⟨i₀,h₀⟩ := ad
  obtain ⟨r,c,p⟩ := rp.sink (fun i hi => st.miss i hi.1) ⟨_,h₀⟩
    (get i₀ h₀).1 (fun i hi => (get i hi).2)
  refine ⟨toggled S r c m,?_⟩
  intro i hi
  have lab := advance_labels (st.bounds i hi.1) (st.record i hi.1) (st.miss i hi.1)
    (show a.rows = rowSet i S (m+1) from hi.2.row.1) (st.cols i hi.1)
  have g := shortest_improve (st.common i hi.1) (p i hi) (st.miss i hi.1)
  exact ⟨g.1,g.2,reuse (st.common i hi.1) lab.1 lab.2 (p i hi) (st.miss i hi.1)⟩

end
end Oracle

end

-- Middle.lean
section

/-!
# The entire shortest-path phase

The credit for stored sets is paid only once. The per-search credit
is renewed on each augmentation, hence at most the initial deficit
many times. The family of stored sets need not be nested.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable {D : Labels V} {H d : ℕ} {U W : Set V}

theorem start_state (common : ∀ i, P i → Common i S)
    (bounds : ∀ i, P i → Bounds i S D H) : State P S D H 0 ∅ ∅ := by
  refine ⟨common,bounds,fun _ _ _ lt => by omega,fun _ _ _ lt => by omega,?_,?_,?_⟩
  · intro i _
    ext y
    exact iff_of_false (by simp) (by rintro ⟨_,_,_,lt,_,_⟩; omega)
  · intro i _
    ext x
    exact iff_of_false (by simp) (by rintro ⟨_,_,⟨_,_,_,lt,_,_⟩,_⟩; omega)
  · exact fun _ h => h.elim

variable [Fintype V] [Inhabited V]

def restart (V : Type) [Fintype V] (L : ℕ) := ((L:ℝ)+3)*size V

def ready (S : Set V) (H : ℕ) (i : Duo V) := Common i S ∧ NoShort i.1 i.2 S H

theorem State.run (st : State P S D H m U W) (n : size V+2 ≤ 2^L)
    (gap : ∀ i, P i → optimum i-S.ncard ≤ d)
    (fuel : ℕ) (enough : d*(H+1)+(H-m) ≤ fuel) (mh : m ≤ H) :
    Can (independence V) P (fun i T => ready T H i)
      (fun _ _ => available D H L U W + (d:ℝ)*restart V L) := by
  induction fuel using Nat.strong_induction_on generalizing S D P U W m d with
  | h fuel ih =>
    by_cases stop : m = H
    · subst m
      apply Can.done S
      intro i hi
      have nn := scan_pos (st.rows i hi) (st.cols i hi) L
      have more : 0 ≤ (d:ℝ)*restart V L := by unfold restart; positivity
      exact ⟨⟨st.common i hi,st.miss i hi⟩,
        add_nonneg (add_nonneg (balance_pos ..) nn) more⟩
    have lt : m < H := by omega
    apply (st.step n lt).bind
    intro a
    apply Can.byWitness
    intro i₀ hi₀
    have ad : ∃ i, afterLayer P S U W m a i := ⟨i₀,hi₀⟩
    by_cases yes : a.ends.Nonempty
    · obtain ⟨T,g⟩ := st.found yes ad
      have inc := g i₀ hi₀
      have incLe := inc.1.le
      have cur := gap i₀ hi₀.1
      have dp : 1 ≤ d := by omega
      have init := start_state (fun i hi => (g i hi).1) (fun i hi => (g i hi).2.2)
      have nextGap : ∀ i, afterLayer P S U W m a i → optimum i-T.ncard ≤ d-1 := by
        intro i hi
        have := gap i hi.1
        rw [(g i hi).2.1]
        omega
      have small : (d-1)*(H+1)+(H-0) < fuel := by
        have id : d*(H+1) = (d-1)*(H+1)+(H+1) := by
          conv => lhs; lhs; rw [← Nat.sub_add_cancel dp]
          rw [add_mul,one_mul]
        omega
      apply (ih _ small init nextGap le_rfl (Nat.zero_le _)).mono
      intro i hi Z hz
      have nn := scan_pos
        (show a.rows = rowSet i S (m+1) from hi.2.row.1)
        (show a.cols = colSet i S (m+1) from hi.2.col.1) L
      have eq : scanCredit V ∅ ∅ L = restart V L := by simp [scanCredit,restart]
      refine ⟨hz,?_⟩
      unfold available
      rw [eq,Nat.cast_sub dp,Nat.cast_one]
      linarith
    · have go := st.pass yes ad
      have small : d*(H+1)+(H-(m+1)) < fuel := by omega
      apply (ih _ small go (fun i hi => gap i hi.1) le_rfl lt).mono
      exact fun _ _ _ ok => ⟨ok,by linarith⟩

def middleCost (n L H d : ℕ) : ℝ := ((H:ℝ)+((d:ℝ)+1)*((L:ℝ)+3))*n

theorem middle (common : ∀ i, P i → Common i S) (n : size V+2 ≤ 2^L)
    (gap : ∀ i, P i → optimum i-S.ncard ≤ d) (H : ℕ) :
    Can (independence V) P (fun i T => ready T H i)
      (fun _ _ => middleCost (size V) L H d) := by
  have st := start_state common (fun i _ => initially i S H)
  apply (st.run n gap _ le_rfl (Nat.zero_le H)).mono
  intro i _ T ok
  refine ⟨ok,?_⟩
  simp only [available,initial_balance,scanCredit,restart,middleCost,Set.ncard_empty,Nat.cast_zero]
  exact le_of_eq (by ring)

end
end Oracle

end

-- MatroidAccounting.lean
section

/-!
# Accounting for the matroid reduction

This section checks scalar implications of the matroid statements in the paper.
It does not construct matroids or derive those inputs from matroid axioms.
-/

namespace ShortcutCore
open Finset
noncomputable section

/-- Sum of the clipped prefix ranks f₁ through f_K. -/
def prefixTotal (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range K, f (i+1)

/-- If the layer inequalities hold, the deficit of f_K is at most b/K. -/
theorem top_rank_bound (K : ℕ) (b fK : ℝ) (layer : ℕ → ℝ)
    (cut : ∀ i < K, b ≤ fK + layer i) (size : (∑ i ∈ range K, layer i) ≤ b) :
    (K:ℝ) * (b-fK) ≤ b := by
  calc
    _ = ∑ _ ∈ range K, (b-fK) := by simp [nsmul_eq_mul,mul_sub]
    _ ≤ ∑ i ∈ range K, layer i := by
      apply sum_le_sum
      intro i hi
      linarith [cut i (mem_range.mp hi)]
    _ ≤ b := size

/-- The telescoping inequality for one frozen auction round. The item prices
are represented by their sum P, and add i counts the proposals at level i+1. -/
theorem round_gain (K : ℕ) (f g : ℕ → ℝ) (size add : ℕ → ℝ) (P P' : ℝ)
    (zero : f 0 = 0)
    (prefix_bound : ∀ i < K, g (i+1) ≤ f i + size i + add i)
    (price_gain : P' = P + ∑ i ∈ range K, add i) :
    f K - (∑ i ∈ range K, size i) ≤
        (P' - prefixTotal K g) - (P - prefixTotal K f) := by
  have step : (∑ i ∈ range K, g (i+1)) ≤
      ∑ i ∈ range K, (f i + size i + add i) := by
    apply sum_le_sum
    intro i hi
    exact prefix_bound i (mem_range.mp hi)
  rw [sum_add_distrib, sum_add_distrib] at step
  have tel := sum_range_sub f K
  rw [sum_sub_distrib, zero] at tel
  unfold prefixTotal
  linarith

/-- Multiply the gain bound by K to avoid dividing by a rounded parameter.
The hypothesis top is the conclusion of top_rank_bound. -/
theorem scaled_gain (K b g f gain : ℝ) (k : 0 ≤ K)
    (top : K * (b-f) ≤ b) (improve : f-g ≤ gain) :
    K*b - b - K*g ≤ K*gain := by
  linarith [mul_le_mul_of_nonneg_left improve k]

/-- After 2K² rounds, the deficit of the nondecreasing solution sizes is at
most 2b/K. Phi is the potential from the text, up to an additive constant. -/
theorem auction_deficit {K : ℕ} (hk : 0 < K) (b : ℝ) (size Phi : ℕ → ℝ)
    (T : ℕ) (rounds : T = 2*K^2)
    (monotoneSize : ∀ i < T, size i ≤ size T)
    (bounded : Phi T - Phi 0 ≤ 2*b*K)
    (gain : ∀ i < T, K*b - b - K*size i ≤ (K:ℝ)*(Phi (i+1) - Phi i)) :
    (K:ℝ) * (b - size T) ≤ 2*b := by
  have k : 0 < (K:ℝ) := by positivity
  have step : (∑ _ ∈ range T, ((K:ℝ)*b-b-K*size T)) ≤
      ∑ i ∈ range T, ((K:ℝ)*(Phi (i+1)-Phi i)) := by
    apply sum_le_sum
    intro i h
    have hi := mem_range.mp h
    have hsize := mul_le_mul_of_nonneg_left (monotoneSize i hi) k.le
    linarith [gain i hi]
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub] at step
  have ht : (T:ℝ) = 2*(K:ℝ)^2 := by rw [rounds]; simp
  rw [ht] at step
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(K:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left bounded k.le]

/-- The initial deficit after the auction is at most 4K². -/
theorem initial_gap {K beta deficit : ℝ} (hk : 0 < K)
    (greedy : beta ≤ 2*K^3) (auction : K*deficit ≤ 2*beta) :
    deficit ≤ 4*K^2 := by
  apply le_of_mul_le_mul_left _ hk
  linarith

end
end ShortcutCore

end

-- BasisTools.lean
section

/-!
# Basis extension facts used by the initial approximation

Only the mathematical analysis refers to rank. The algorithms themselves
will be built from insertions into independent sets.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def CanAdd (A : Matroid V) (S : Set V) (x : V) := x ∉ S ∧ A.Indep (insert x S)

def FreeOver (A : Matroid V) (X D : Set V) :=
  ∀ T ⊆ X, A.Indep T → A.Indep (T ∪ D)

theorem FreeOver.weaken (h : FreeOver A X D) (s : U ⊆ X) (t : Y ⊆ D) :
    FreeOver A U Y :=
  fun T v a => (h T (v.trans s) a).subset (Set.union_subset_union (Set.Subset.refl _) t)

theorem maximal_basis (a : A.Indep S) (s : S ⊆ X)
    (h : ∀ x ∈ X, ¬CanAdd A S x) : A.IsBasis' S X := by
  refine ⟨⟨a,s⟩,?_⟩
  intro Y hx inc y hy
  by_contra no
  exact h y (hx.2 hy) ⟨no,hx.1.subset (Set.insert_subset hy inc)⟩

theorem empty_basis (A : Matroid V) : A.IsBasis' ∅ ∅ :=
  maximal_basis A.empty_indep (Set.Subset.refl _) (fun _ e => e.elim)

variable [Fintype V]

/-- Extension over one basis implies extension over every independent subset. -/
theorem free_of_basis (b : A.IsBasis' S X) (d : Disjoint X D)
    (g : A.Indep (S ∪ D)) : FreeOver A X D := by
  intro T hT ht
  obtain ⟨U,u,inc⟩ := ht.subset_isBasis'_of_subset hT
  apply Matroid.Indep.subset _ (Set.union_subset_union inc (Set.Subset.refl D))
  apply (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
  rw [u.eRk_eq_eRk_union,← b.eRk_eq_eRk_union,g.eRk_eq_encard,
    Set.encard_union_eq (d.mono_left b.subset),Set.encard_union_eq (d.mono_left u.subset),
    b.encard_eq_eRk,u.encard_eq_eRk]

omit [Fintype V] in
theorem add_outside (b : A.IsBasis' S X) (h : CanAdd A S x) : x ∉ X :=
  fun e => h.1 (b.mem_of_insert_indep e h.2)

theorem transfer_add (b : A.IsBasis' S X) (h : CanAdd A S x)
    (sub : T ⊆ X) (ind : A.Indep T) : CanAdd A T x := by
  have out := add_outside b h
  have d : Disjoint X {x} := Set.disjoint_singleton_right.mpr out
  have a : A.Indep (S ∪ {x}) := by rw [Set.union_singleton]; exact h.2
  exact ⟨fun e => out (sub e),by simpa only [Set.union_singleton] using free_of_basis b d a T sub ind⟩

def rankOf (A : Matroid V) (X : Set V) := (A.eRk X).toNat

omit [Fintype V] in
theorem rank_basis (h : A.IsBasis' S X) : rankOf A X = S.ncard := by
  rw [rankOf,h.eRk_eq_encard,Set.ncard_def]

omit [Fintype V] in
theorem rank_empty (A : Matroid V) : rankOf A ∅ = 0 := by rw [rank_basis (empty_basis A)]; simp

theorem card_if_blocked (a : A.Indep S) (b : A.Indep T)
    (h : ∀ x ∈ T, ¬CanAdd A S x) : T.ncard ≤ S.ncard := by
  rw [← ENat.natCast_le_natCast,(Set.toFinite _).cast_ncard_eq,(Set.toFinite _).cast_ncard_eq]
  apply le_of_not_gt
  intro lt
  obtain ⟨x,hx,e⟩ := a.augment b lt
  exact h _ hx.1 ⟨hx.2,e⟩

theorem le_rank (a : A.Indep S) (s : S ⊆ X) : S.ncard ≤ rankOf A X := by
  obtain ⟨U,b⟩ := A.exists_isBasis' X
  rw [rank_basis b]
  exact card_if_blocked b.indep a (fun _ x y => add_outside b y (s x))

theorem rank_if_blocked (a : A.Indep S)
    (h : ∀ x ∈ X, ¬CanAdd A S x) : rankOf A X ≤ S.ncard := by
  obtain ⟨U,b⟩ := A.exists_isBasis' X
  rw [rank_basis b]
  exact card_if_blocked a b.indep (fun _ x => h _ (b.subset x))

omit [Fintype V] in
theorem extend_basis (b : A.IsBasis' S X) (e : A.IsBasis' T (S ∪ D)) (sub : S ⊆ T) :
    A.IsBasis' T (X ∪ D) := by
  have inc := e.subset.trans (Set.union_subset_union b.subset (Set.Subset.refl _))
  apply maximal_basis e.indep inc
  rintro y (hy|hy) g
  · have a := g.2.subset (Set.insert_subset_insert sub)
    exact g.1 (sub (b.mem_of_insert_indep hy a))
  · exact add_outside e g (.inr hy)

end
end Oracle

end

-- GreedyTools.lean
section

/-!
# Greedy routines for one and two independence oracles

The costs below are deterministic and apply to every input. A maximal
common extension is sufficient for each price class.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def MaxPick (F : Set V → Prop) (X Y : Set V) :=
  Y ⊆ X ∧ F Y ∧ ∀ x ∈ X, x ∉ Y → ¬F (insert x Y)

def Joint (i : Duo V) (U W Y : Set V) :=
  i.1.Indep (U ∪ Y) ∧ i.2.Indep (W ∪ Y)

theorem greedy_set (F : Duo V → Set V → Prop) (X : Finset V)
    (base : ∀ i, P i → F i ∅) (down : ∀ i, P i → ∀ T U, T ⊆ U → F i U → F i T)
    (test : ∀ Y, Can (independence V) P (fun i b => b ↔ F i Y) (fun _ _ => 2)) :
    Can (independence V) P (fun i Y => MaxPick (F i) X Y)
      (fun _ _ => 2*(X.card:ℝ)) := by
  induction X using Finset.induction_on with
  | empty =>
    apply Can.done ∅
    intro i hi
    rw [coe_empty]
    exact ⟨⟨Set.Subset.refl _,base i hi,fun _ h => h.elim⟩,by simp⟩
  | @insert x X hx ih =>
    apply ih.bind
    intro Y
    apply ((test (insert x Y)).restrict (fun _ h => h.1)).map (fun b => if b then insert x Y else Y)
    intro i hi b hb
    obtain ⟨sub,ok,mx⟩ := hi.2
    refine ⟨?_,by rw [card_insert_of_notMem hx]; push_cast; linarith⟩
    rw [coe_insert]
    by_cases e : b
    · rw [if_pos e]
      refine ⟨Set.insert_subset_insert sub,hb.mp e,?_⟩
      intro y hy no f
      rcases hy with rfl|hy
      · exact no (Set.mem_insert _ _)
      · exact mx y hy (fun t => no (.inr t))
          (down i hi.1 _ _ (Set.insert_subset_insert (Set.subset_insert x Y)) f)
    · rw [if_neg e]
      refine ⟨sub.trans (Set.subset_insert _ _),ok,?_⟩
      intro y hy no f
      rcases hy with rfl|hy
      · exact e (hb.mpr f)
      · exact mx _ hy no f

theorem together {f g : Duo V → Prop} (a : Test (independence V) P f)
    (b : Test (independence V) P g) :
    Can (independence V) P (fun i t => t ↔ f i ∧ g i) (fun _ _ => 2) := by
  apply Can.bind a
  intro v
  apply (Can.restrict b (fun _ h => h.1)).map (fun w => v ∧ w)
  intro i hi w hw
  exact ⟨and_congr hi.2 hw,by norm_num⟩

variable [Fintype V]

theorem both_pick (a : ∀ i, P i → i.1.Indep U) (b : ∀ i, P i → i.2.Indep W) (X : Set V) :
    Can (independence V) P (fun i Y => MaxPick (Joint i U W) X Y)
      (fun _ _ => 2*(X.ncard:ℝ)) := by
  have empty (i : Duo V) (hi : P i) : Joint i U W ∅ := by
    simpa only [Joint,Set.union_empty] using And.intro (a i hi) (b i hi)
  have d (i : Duo V) (_ : P i) (Y Z : Set V) (sub : Y ⊆ Z) (ok : Joint i U W Z) :
      Joint i U W Y :=
    ⟨ok.1.subset (Set.union_subset_union (Set.Subset.refl _) sub),
      ok.2.subset (Set.union_subset_union (Set.Subset.refl _) sub)⟩
  apply (greedy_set (fun i => Joint i U W) (elems X) empty d
    (fun Y => together (left_side.test P (U ∪ Y)) (right_side.test P (W ∪ Y)))).mono
  intro i _ Y ok
  have eq : (elems X : Set V) = X := by ext; simp
  rw [eq] at ok
  exact ⟨ok,by rw [elems_card]⟩

/-- Extend a known independent set by scanning one block. -/
theorem grow (h : Side M) (a : ∀ i, P i → (M i).Indep U) (X : Set V) :
    Can (independence V) P (fun i T => U ⊆ T ∧ (M i).IsBasis' T (U ∪ X))
      (fun _ _ => 2*(X.ncard:ℝ)) := by
  have empty (i : Duo V) (hi : P i) : (M i).Indep (U ∪ ∅) := by simpa using a i hi
  have d (i : Duo V) (_ : P i) (Y Z : Set V) (sub : Y ⊆ Z) (ok : (M i).Indep (U ∪ Z)) :=
    ok.subset (Set.union_subset_union (Set.Subset.refl U) sub)
  have test (Y : Set V) : Can (independence V) P (fun i t => t ↔ (M i).Indep (U ∪ Y))
      (fun _ _ => 2) := by
    apply Can.mono (h.test P (U ∪ Y))
    exact fun _ _ _ t => ⟨t,by norm_num⟩
  apply (greedy_set (fun i Y => (M i).Indep (U ∪ Y)) (elems X) empty d test).map
    (fun Y => U ∪ Y)
  intro i _ Y ok
  have eq : (elems X : Set V) = X := by ext; simp
  rw [eq] at ok
  refine ⟨⟨Set.subset_union_left,?_⟩,by rw [elems_card]⟩
  apply maximal_basis ok.2.1 (Set.union_subset_union (Set.Subset.refl _) ok.1)
  rintro x (hx|hx) add
  · exact add.1 (.inl hx)
  · apply ok.2.2 x hx (fun e => add.1 (.inr e))
    rw [Set.union_insert]
    exact add.2

theorem greedy_start (P : Duo V → Prop) :
    Can (independence V) P
      (fun i S => Common i S ∧ optimum i ≤ 2*S.ncard) (fun _ _ => 2*(size V:ℝ)) := by
  apply (both_pick (fun i _ => i.1.empty_indep) (fun i _ => i.2.empty_indep) Set.univ).mono
  intro i _ S h
  simp only [MaxPick,Joint,Set.empty_union] at h
  obtain ⟨_,a,mx⟩ := h
  refine ⟨⟨a,?_⟩,by simp [size]⟩
  have b := (best_ok i).1
  have le := greedy_half a.1 a.2 (fun x => mx x (Set.mem_univ _)) b.1 b.2
  rw [optimum,←ENat.natCast_le_natCast,Nat.cast_mul,Nat.cast_ofNat,
    (Set.toFinite _).cast_ncard_eq,(Set.toFinite _).cast_ncard_eq]
  exact le

end
end Oracle

end

-- PriceSets.lean
section

/-!
# Price classes

Levels run from 0 through k-1. Price k is reserved for elements
outside the current solution. Low j and high j split at j.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def low (p : V → ℕ) (j : ℕ) := {x | p x < j}
def high (S : Set V) (p : V → ℕ) (j : ℕ) := {x ∈ S | j ≤ p x}
def tier (S : Set V) (p : V → ℕ) (j : ℕ) := {x ∈ S | p x = j}
def pool (p : V → ℕ) (j : ℕ) := {x | p x = j}

@[simp] theorem low_zero (p : V → ℕ) : low p 0 = ∅ := by ext; simp [low]

@[simp] theorem high_zero (S : Set V) (p : V → ℕ) : high S p 0 = S := by ext; simp [high]

theorem high_end (h : S ⊆ low p k) : high S p k = ∅ := by
  ext x
  exact iff_of_false (fun e => (not_le_of_gt (h e.1)) e.2) (by simp)

theorem high_sub (S : Set V) (p : V → ℕ) (j : ℕ) : high S p j ⊆ S := fun _ a => a.1

theorem high_mono (h : S ⊆ T) : high S p j ⊆ high T p j :=
  fun _ a => ⟨h a.1,a.2⟩

theorem high_antitone (h : j ≤ k) : high S p k ⊆ high S p j :=
  fun _ a => ⟨a.1,h.trans a.2⟩

theorem high_self (h : S ⊆ high T p j) : high S p j = S := by
  ext x
  exact ⟨fun a => a.1,fun a => ⟨a,(h a).2⟩⟩

theorem low_mono (h : j ≤ k) : low p j ⊆ low p k := fun _ a => Nat.lt_of_lt_of_le a h

theorem low_succ (p : V → ℕ) (j : ℕ) : low p (j+1) = low p j ∪ pool p j := by
  ext x
  simp only [low,pool,Set.mem_ofPred_eq,Set.mem_union]
  omega

theorem high_parts (S : Set V) (p : V → ℕ) (j : ℕ) :
    high S p j = high S p (j+1) ∪ tier S p j := by
  ext x
  simp only [high,tier,Set.mem_ofPred_eq,Set.mem_union]
  grind

theorem tier_low (S : Set V) (p : V → ℕ) (j : ℕ) : tier S p j ⊆ low p (j+1) :=
  fun _ h => Nat.lt_succ_of_le h.2.le

theorem diff_low (p : V → ℕ) (j : ℕ) : Disjoint (low p j) (pool p j) :=
  Set.disjoint_left.mpr fun _ h e => (Nat.ne_of_lt h) e

theorem diff_high (S : Set V) (p : V → ℕ) (j : ℕ) :
    Disjoint (high S p (j+1)) (tier S p j) :=
  Set.disjoint_left.mpr fun _ h e => (Nat.ne_of_gt h.2) e.2

variable [Fintype V]

theorem low_count (p : V → ℕ) (j : ℕ) :
    (low p (j+1)).ncard = (low p j).ncard + (pool p j).ncard := by
  rw [low_succ,Set.ncard_union_eq (diff_low ..)]

theorem high_count (S : Set V) (p : V → ℕ) (j : ℕ) :
    (high S p j).ncard = (high S p (j+1)).ncard + (tier S p j).ncard := by
  rw [high_parts,Set.ncard_union_eq (diff_high ..)]

theorem tier_sum (S : Set V) (p : V → ℕ) (k : ℕ) :
    (∑ j ∈ range k, ((tier S p j).ncard:ℝ)) + (high S p k).ncard = S.ncard := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,←ih]
    have e : ((high S p k).ncard:ℝ) =
        (high S p (k+1)).ncard + ((tier S p k).ncard:ℝ) := by exact_mod_cast high_count S p k
    linarith

theorem tier_total (h : S ⊆ low p k) :
    (∑ j ∈ range k, ((tier S p j).ncard:ℝ)) = S.ncard := by
  simpa only [high_end h,Set.ncard_empty,Nat.cast_zero,add_zero] using tier_sum S p k

theorem tier_bound (S : Set V) (p : V → ℕ) (k : ℕ) :
    (∑ j ∈ range k, ((tier S p j).ncard:ℝ)) ≤ size V := by
  have h : (S.ncard:ℝ) ≤ size V := Nat.cast_le.mpr (count_le _)
  linarith [tier_sum S p k,Nat.cast_nonneg (α:=ℝ) (high S p k).ncard]

end
end Oracle

end

-- OrderedBases.lean
section

/-!
# All prefix or suffix bases in linear query cost

The first scan yields bases for every lower price prefix. The second
scan returns one set whose higher price suffixes are all bases.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def LowerBases (A : Matroid V) (p : V → ℕ) (k : ℕ) (F : ℕ → Set V) :=
  ∀ j ≤ k, A.IsBasis' (F j) (low p j)

def UpperBasis (B : Matroid V) (p : V → ℕ) (k j : ℕ) (Z J : Set V) :=
  J ⊆ high Z p j ∧ ∀ t, j ≤ t → t ≤ k → B.IsBasis' (high J p t) (high Z p t)

theorem UpperBasis.first (u : UpperBasis B p k j Z J) (le : j ≤ k) :
    B.IsBasis' J (high Z p j) := by
  have a := u.2 j le_rfl le
  rw [high_self u.1] at a
  exact a

theorem UpperBasis.prepend (u : UpperBasis B p k (j+1) Z J) (lt : j < k)
    (sub : J ⊆ T) (b : B.IsBasis' T (J ∪ tier Z p j)) :
    UpperBasis B p k j Z T := by
  have t := extend_basis (u.first lt) b sub
  rw [←high_parts] at t
  refine ⟨t.subset,?_⟩
  intro r le rk
  rcases Nat.eq_or_lt_of_le le with e|e
  · subst r
    rw [high_self t.subset]
    exact t
  · have eq : high T p r = high J p r := by
      refine Set.Subset.antisymm ?_ (high_mono sub)
      intro x hx
      rcases b.subset hx.1 with h|h
      · exact ⟨h,hx.2⟩
      · have a : p x = j := h.2
        have bnd : r ≤ p x := hx.2
        omega
    rw [eq]
    exact u.2 r e rk

variable [Fintype V]

theorem lower_scan (h : Side M) (P : Duo V → Prop) (p : V → ℕ) (k : ℕ) :
    Can (independence V) P (fun i F => LowerBases (M i) p k F)
      (fun _ _ => 2*((low p k).ncard:ℝ)) := by
  induction k with
  | zero =>
    apply Can.done (fun _ => ∅)
    intro i _
    refine ⟨?_,by simp⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj,low_zero]
    exact empty_basis _
  | succ k ih =>
    apply ih.bind
    intro F
    apply (grow h (U:=F k) (fun i hi => (hi.2 k le_rfl).indep) (pool p k)).map
      (fun T => Function.update F (k+1) T)
    intro i hi T ht
    refine ⟨?_,by rw [low_count]; push_cast; linarith⟩
    intro j hj
    by_cases e : j = k+1
    · subst j
      rw [Function.update_self,low_succ]
      exact extend_basis (hi.2 k le_rfl) ht.2 ht.1
    · rw [Function.update_of_ne e]
      exact hi.2 j (by omega)

theorem upper_scan (h : Side M) (P : Duo V → Prop) (cap : Z ⊆ low p k)
    (le : j ≤ k) :
    Can (independence V) P (fun i => UpperBasis (M i) p k j Z)
      (fun _ _ => 2*((high Z p j).ncard:ℝ)) := by
  induction le using Nat.decreasingInduction with
  | self =>
    apply Can.done ∅
    intro i _
    refine ⟨⟨Set.empty_subset _,?_⟩,by positivity⟩
    intro t kt tk
    have e : t = k := by omega
    subst t
    rw [high_end cap,high_end (p:=p) (k:=k) (Set.empty_subset _)]
    exact empty_basis _
  | of_succ j lt ih =>
    apply ih.bind
    intro J
    apply (grow h (U:=J) (fun i hi => (hi.2.first lt).indep) (tier Z p j)).mono
    intro i hi T ht
    refine ⟨hi.2.prepend lt ht.1 ht.2,?_⟩
    rw [high_count Z p j]
    push_cast
    linarith

end
end Oracle

end

-- AuctionState.lean
section

/-!
# Auction invariants

The outside price rule needs only one direction. Above a threshold j,
the element must be blocked by the selected elements at prices at least j
in the second matroid. In the first matroid each selected class extends
every independent subset of the lower prefix.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

structure Auction (i : Duo V) (S : Set V) (p : V → ℕ) (k : ℕ) : Prop where
  cap : S ⊆ low p k
  common : Common i S
  free : ∀ j < k, FreeOver i.1 (low p j) (tier S p j)
  block : ∀ j < k, ∀ x, j < p x → ¬CanAdd i.2 (high S p j) x

theorem start_auction (i : Duo V) (k : ℕ) : Auction i ∅ (fun _ => 0) k := by
  refine ⟨Set.empty_subset _,⟨i.1.empty_indep,i.2.empty_indep⟩,?_,?_⟩
  · intro j _ T _ ht
    simpa [tier] using ht
  · intro j _ x h
    omega

theorem extend_levels (cap : S ⊆ low p k)
    (free : ∀ j < k, FreeOver A (low p j) (tier S p j))
    (le : j ≤ k) (sub : T ⊆ low p j) (a : A.Indep T) :
    A.Indep (T ∪ high S p j) := by
  induction le using Nat.decreasingInduction generalizing T with
  | self => simpa only [high_end cap,Set.union_empty] using a
  | of_succ j lt ih =>
    have g := ih (Set.union_subset (sub.trans (low_mono (Nat.le_succ j))) (tier_low S p j))
      (free j lt T sub a)
    rw [high_parts,Set.union_comm (high S p (j+1)),←Set.union_assoc]
    exact g

theorem joined_levels (cap : S ⊆ low p k)
    (free : ∀ j < k, FreeOver A (low p j) (tier S p j)) : A.Indep S := by
  simpa only [high_zero,Set.empty_union] using
    extend_levels cap free (Nat.zero_le k) (Set.empty_subset _) A.empty_indep

abbrev Plan (V : Type) := ℕ → Set V

def Offers (i : Duo V) (S : Set V) (p : V → ℕ) (k : ℕ) (F Y : Plan V) :=
  ∀ j < k, MaxPick (Joint i (F j ∪ tier S p j) (high S p j)) (tier Sᶜ p j) (Y j)

def bundle (S : Set V) (p : V → ℕ) (k : ℕ) (Y : Plan V) :=
  S ∪ {x | p x < k ∧ x ∈ Y (p x)}

variable {F Y' : Plan V}

theorem bundle_cap (h : S ⊆ low p k) (Y : Plan V) : bundle S p k Y ⊆ low p k :=
  fun _ e => e.elim (fun a => h a) (fun b => b.1)

theorem offer_price (y : Offers i S p k F Y') (lt : j < k) (mem : x ∈ Y' j) :
    x ∉ S ∧ p x = j := (y j lt).1 mem

theorem tier_bundle (y : Offers i S p k F Y') (lt : j < k) :
    tier (bundle S p k Y') p j = tier S p j ∪ Y' j := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    rcases h with s|⟨_,b⟩
    · exact .inl ⟨s,e⟩
    · exact .inr (e ▸ b)
  · rintro (⟨s,e⟩|b)
    · exact ⟨.inl s,e⟩
    · have h := (offer_price y lt b).2
      exact ⟨.inr ⟨h.trans_lt lt,by rw [h]; exact b⟩,h⟩

theorem offers_in (y : Offers i S p k F Y') (lt : j < k) :
    high S p j ∪ Y' j ⊆ high (bundle S p k Y') p j := by
  rintro x (a|b)
  · exact ⟨.inl a.1,a.2⟩
  · have h := (offer_price y lt b).2
    exact ⟨.inr ⟨h.trans_lt lt,by rw [h]; exact b⟩,h.ge⟩

theorem disjoint_offers (y : Offers i S p k F Y') (lt : j < k) :
    Disjoint (high S p j) (Y' j) :=
  Set.disjoint_left.mpr fun _ a b => (offer_price y lt b).1 a.1

variable [Fintype V]

theorem offers_free (y : Offers i S p k F Y') (f : LowerBases i.1 p k F) (lt : j < k) :
    FreeOver i.1 (low p j) (tier (bundle S p k Y') p j) := by
  apply free_of_basis (f j lt.le) ((diff_low p j).mono_right (fun _ e => e.2))
  rw [tier_bundle y lt,←Set.union_assoc]
  exact (y j lt).2.1.1

theorem get_offers (au : ∀ i, P i → Auction i S p k)
    (f : ∀ i, P i → LowerBases i.1 p k F) :
    Can (independence V) P (fun i => Offers i S p k F)
      (fun _ _ => 2*(size V:ℝ)) := by
  have pick (j : ℕ) (lt : j ∈ range k) := both_pick (P:=P)
    (fun i hi => (au i hi).free j (mem_range.mp lt) (F j)
      (f i hi j (mem_range.mp lt).le).subset (f i hi j (mem_range.mp lt).le).indep)
    (fun i hi => (au i hi).common.2.subset (high_sub S p j)) (tier Sᶜ p j)
  apply (Can.gather (range k)
    (fun j i => MaxPick (Joint i (F j ∪ tier S p j) (high S p j)) (tier Sᶜ p j))
    (fun j _ _ => 2*((tier Sᶜ p j).ncard:ℝ)) pick).mono
  intro i _ Y h
  refine ⟨fun j lt => h j (mem_range.mpr lt),?_⟩
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (tier_bound ..) (by norm_num)

end
end Oracle

end

-- Reprice.lean
section

/-!
# A single price test per element

A price below the cap is increased by one exactly when insertion into
the new suffix at that price fails in the second matroid. The suffix
can be taken with respect to the old prices because all retained
elements pass the test. Neither binary search nor an amortization
over price increases is required.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def stays (B : Matroid V) (J : Set V) (p : V → ℕ) (x : V) :=
  B.Indep (insert x (high J p (p x)))

def reprice (B : Matroid V) (J : Set V) (p : V → ℕ) (k : ℕ) (x : V) :=
  if p x < k ∧ ¬stays B J p x then p x+1 else p x

theorem price_up (B : Matroid V) (J : Set V) (p : V → ℕ) (k : ℕ) (x : V) :
    p x ≤ reprice B J p k x := by unfold reprice; split <;> omega

theorem price_in (a : B.Indep J) (k : ℕ) (e : x ∈ J) : reprice B J p k x = p x := by
  have pass : stays B J p x := a.subset (Set.insert_subset e (high_sub ..))
  exact if_neg (fun h => h.2 pass)

theorem high_fixed (a : B.Indep J) (p : V → ℕ) (k j : ℕ) :
    high J (reprice B J p k) j = high J p j := by
  ext x
  exact and_congr_right fun hx => by rw [price_in a k hx]

theorem tier_fixed (a : B.Indep J) (p : V → ℕ) (k j : ℕ) :
    tier J (reprice B J p k) j = tier J p j := by
  ext x
  exact and_congr_right fun hx => by rw [price_in a k hx]

theorem low_shrinks (B : Matroid V) (J : Set V) (p : V → ℕ) (k j : ℕ) :
    low (reprice B J p k) j ⊆ low p j :=
  fun x hx => (price_up B J p k x).trans_lt hx

theorem unchanged (lt : j < k) (h : x ∈ low (reprice B J p k) (j+1))
    (notLow : x ∉ low p j) :
    p x = j ∧ B.Indep (insert x (high J p j)) := by
  have hi : reprice B J p k x < j+1 := h
  have lo : ¬p x < j := notLow
  have eq : p x = j := by have := price_up B J p k x; omega
  have pass : stays B J p x := by
    by_contra bad
    rw [reprice,if_pos ⟨eq.trans_lt lt,bad⟩] at hi
    omega
  unfold stays at pass
  rw [eq] at pass
  exact ⟨eq,pass⟩

variable [Fintype V]

theorem read_prices (J : Set V) (p : V → ℕ) (k : ℕ) (P : Duo V → Prop) :
    Can (independence V) P (fun i q => q = reprice i.2 J p k) (fun _ _ => (size V:ℝ)) := by
  apply (readSet univ (fun i : Duo V => stays i.2 J p)
    (fun x _ => right_side.test P (insert x (high J p (p x))))).map
    (fun D x => if p x < k ∧ x ∉ D then p x + 1 else p x)
  intro i _ D eq
  refine ⟨?_,by rw [card_univ]⟩
  subst D
  funext x
  simp [reprice]

variable {F Y' : Plan V}

structure Round (i : Duo V) (S J : Set V) (p : V → ℕ) (k : ℕ) (F Y : Plan V) : Prop where
  au : Auction i S p k
  bases : LowerBases i.1 p k F
  offer : Offers i S p k F Y
  pick : UpperBasis i.2 p k 0 (bundle S p k Y) J

namespace Round
variable (r : Round i S J p k F Y')
include r

omit [Fintype V] in
theorem sub : J ⊆ bundle S p k Y' := by simpa only [high_zero] using r.pick.1

omit [Fintype V] in
theorem right : i.2.Indep J := (r.pick.first (Nat.zero_le _)).indep

omit [Fintype V] in
theorem basis (lt : j < k) :
    i.2.IsBasis' (high J p j) (high (bundle S p k Y') p j) :=
  r.pick.2 j (Nat.zero_le _) lt.le

theorem blocked (lt : j < k) (x : V) (above : j < reprice i.2 J p k x) :
    ¬CanAdd i.2 (high J p j) x := by
  intro add
  by_cases h : j < p x
  · have sub : high S p j ⊆ high (bundle S p k Y') p j := high_mono Set.subset_union_left
    exact r.au.block j lt x h (transfer_add (r.basis lt) add sub
      (r.au.common.2.subset (high_sub ..)))
  · unfold reprice at above
    split at above
    · rename_i e
      have pass : stays i.2 J p x := by
        unfold stays
        rw [show p x = j by omega]
        exact add.2
      exact e.2 pass
    · omega

theorem next : Auction i J (reprice i.2 J p k) k := by
  have cap : J ⊆ low (reprice i.2 J p k) k := by
    intro x hx
    change reprice i.2 J p k x < k
    rw [price_in r.right k hx]
    exact bundle_cap r.au.cap Y' (r.sub hx)
  have free (j : ℕ) (lt : j < k) :
      FreeOver i.1 (low (reprice i.2 J p k) j) (tier J (reprice i.2 J p k) j) := by
    rw [tier_fixed r.right]
    exact (offers_free r.offer r.bases lt).weaken (low_shrinks ..)
      (fun _ e => ⟨r.sub e.1,e.2⟩)
  refine ⟨cap,⟨joined_levels cap free,r.right⟩,free,?_⟩
  intro j lt x gt
  rw [high_fixed r.right]
  exact r.blocked lt x gt

theorem gain (lt : j < k) :
    (high S p j).ncard + (Y' j).ncard ≤ (high J p j).ncard := by
  rw [←Set.ncard_union_eq (disjoint_offers r.offer lt),←rank_basis (r.basis lt)]
  exact le_rank (r.offer j lt).2.1.2 (offers_in r.offer lt)

theorem grows (hk : 0 < k) : S.ncard ≤ J.ncard := by
  have h := r.gain hk
  rw [high_zero,high_zero] at h
  omega

end Round
end
end Oracle

end

-- AuctionProgress.lean
section

/-!
# Rank bounds for the price update

Each level gives an upper bound on the optimum. If an element keeps
price j despite not having been proposed, it could have been added on
the second side. Maximality therefore blocks it on the first side.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

variable [Fintype V] {F Y' : Plan V}

def clipped (i : Duo V) (p : V → ℕ) (j : ℕ) : ℝ :=
  ↑(min (optimum i) (rankOf i.1 (low p j)))

@[simp] theorem clipped_zero (i : Duo V) (p : V → ℕ) : clipped i p 0 = 0 := by
  simp [clipped,rank_empty]

theorem cut_price (a : Auction i S p k) (lt : j < k) :
    optimum i ≤ rankOf i.1 (low p (j+1)) + (high S p j).ncard := by
  have best := (best_ok i).1
  have lowLe := le_rank (best.1.inter_right (low p (j+1))) Set.inter_subset_right
  have highLe : (Oracle.best i \ low p (j+1)).ncard ≤ (high S p j).ncard := by
    apply card_if_blocked (a.common.2.subset (high_sub ..)) (best.2.subset Set.sdiff_subset)
    intro x hx
    have ge : ¬p x < j+1 := hx.2
    exact a.block j lt x (by omega)
  rw [optimum,←Set.ncard_inter_add_ncard_sdiff_eq_ncard (Oracle.best i) (low p (j+1))]
  exact Nat.add_le_add lowLe highLe

theorem bounded_high (a : Auction i S p k) (le : j ≤ k) :
    rankOf i.1 (low p j) + (high S p j).ncard ≤ rankOf i.1 (low p k) := by
  obtain ⟨D,b⟩ := i.1.exists_isBasis' (low p j)
  have dis : Disjoint D (high S p j) :=
    Set.disjoint_left.mpr fun _ x y => not_lt_of_ge y.2 (b.subset x)
  rw [rank_basis b,←Set.ncard_union_eq dis]
  exact le_rank (extend_levels a.cap a.free le b.subset b.indep)
    (Set.union_subset (b.subset.trans (low_mono le)) ((high_sub ..).trans a.cap))

theorem auction_top (a : Auction i S p k) :
    (k:ℝ)*((optimum i:ℝ)-clipped i p k) ≤ optimum i := by
  apply top_rank_bound k (optimum i) (clipped i p k) (fun j => ((tier S p j).ncard:ℝ))
  · intro j lt
    have h := cut_price a lt
    have b := bounded_high (j:=j+1) a lt
    have eq := high_count S p j
    unfold clipped
    exact_mod_cast (show optimum i ≤ min (optimum i) (rankOf i.1 (low p k)) +
      (tier S p j).ncard by omega)
  · rw [tier_total a.cap]
    exact Nat.cast_le.mpr a.common.le

namespace Round
variable (r : Round i S J p k F Y')
include r

theorem no_extension (lt : j < k) (x : V) (hx : x ∈ low (reprice i.2 J p k) (j+1)) :
    ¬CanAdd i.1 (F j ∪ tier S p j ∪ Y' j) x := by
  intro add
  by_cases old : x ∈ low p j
  · have h : F j ⊆ F j ∪ tier S p j ∪ Y' j :=
      Set.subset_union_left.trans Set.subset_union_left
    exact add.1 (h ((r.bases j lt.le).mem_of_insert_indep old
      (add.2.subset (Set.insert_subset_insert h))))
  obtain ⟨atj,pass⟩ := unchanged lt hx old
  have out : x ∉ S := fun a => add.1 (.inl (.inr ⟨a,atj⟩))
  have no : x ∉ Y' j := fun a => add.1 (.inr a)
  have notBundle : x ∉ bundle S p k Y' := by
    rintro (e|⟨_,y⟩)
    · exact out e
    · rw [atj] at y
      exact no y
  have good : CanAdd i.2 (high J p j) x := ⟨fun e => notBundle (r.sub e.1),pass⟩
  have b := transfer_add (r.basis lt) good (offers_in r.offer lt) (r.offer j lt).2.1.2
  apply (r.offer j lt).2.2 x ⟨out,atj⟩ no
  unfold Joint
  rw [Set.union_insert,Set.union_insert]
  exact ⟨add.2,b.2⟩

theorem rank_step (lt : j < k) :
    rankOf i.1 (low (reprice i.2 J p k) (j+1)) ≤
      rankOf i.1 (low p j) + (tier S p j).ncard + (Y' j).ncard := by
  have h := rank_if_blocked (r.offer j lt).2.1.1 (r.no_extension lt)
  rw [rank_basis (r.bases j lt.le)]
  exact h.trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl))

theorem prefix_step (lt : j < k) :
    clipped i (reprice i.2 J p k) (j+1) ≤ clipped i p j +
      (tier S p j).ncard + ((high J p j).ncard - ((high S p j).ncard:ℝ)) := by
  have h := r.rank_step lt
  have g := r.gain lt
  have cmp : min (optimum i) (rankOf i.1 (low (reprice i.2 J p k) (j+1))) +
      (high S p j).ncard ≤ min (optimum i) (rankOf i.1 (low p j)) + (tier S p j).ncard +
      (high J p j).ncard := by omega
  rw [←add_sub_assoc,le_sub_iff_add_le]
  unfold clipped
  exact_mod_cast cmp

end Round
end
end Oracle

end

-- AuctionStep.lean
section

/-!
# A full auction round and its gain

Price mass is the sum of the sizes of the selected suffixes. The
potential subtracts the clipped ranks. The additive constant used to
make the potential nonnegative in the paper cancels in the proof.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}
variable {A B : Matroid V} {U W X Y Z D : Set V} {p q : V → ℕ} {j : ℕ}

def priceMass (S : Set V) (p : V → ℕ) (k : ℕ) :=
  ∑ j ∈ range k, ((high S p j).ncard:ℝ)

variable [Fintype V] {F Y' : Plan V}

def phi (i : Duo V) (S : Set V) (p : V → ℕ) (k : ℕ) :=
  priceMass S p k - prefixTotal k (clipped i p)

theorem phi_range (a : Auction i S p k) :
    -((k:ℝ)*optimum i) ≤ phi i S p k ∧ phi i S p k ≤ (k:ℝ)*optimum i := by
  have bnd : (k:ℝ)*optimum i = ∑ _ ∈ range k, (optimum i:ℝ) := by simp [nsmul_eq_mul]
  rw [bnd,phi,priceMass,prefixTotal]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply le_add_of_nonneg_of_le
    · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    · exact sum_le_sum fun _ _ => Nat.cast_le.mpr (min_le_left ..)
  · apply sub_le_iff_le_add.mpr
    apply le_add_of_le_of_nonneg
    · exact sum_le_sum fun _ _ => Nat.cast_le.mpr
        ((Set.ncard_le_ncard (high_sub ..)).trans a.common.le)
    · exact sum_nonneg fun _ _ => Nat.cast_nonneg _

def Improved (i : Duo V) (S : Set V) (p : V → ℕ) (k : ℕ) (J : Set V) (q : V → ℕ) :=
  Auction i J q k ∧ S.ncard ≤ J.ncard ∧
  (k:ℝ)*optimum i - optimum i - k*S.ncard ≤ (k:ℝ)*(phi i J q k - phi i S p k)

theorem Round.progress (r : Round i S J p k F Y') (hk : 0 < k) :
    Improved i S p k J (reprice i.2 J p k) := by
  let q := reprice i.2 J p k
  let gain := fun j => ((high J p j).ncard:ℝ) - (high S p j).ncard
  have cost : priceMass J q k = priceMass S p k + ∑ j ∈ range k, gain j := by
    simp only [q,gain,priceMass,high_fixed r.right,sum_sub_distrib,add_sub_cancel]
  have u := round_gain k (clipped i p) (clipped i q)
    (fun j => ((tier S p j).ncard:ℝ)) gain (priceMass S p k) (priceMass J q k)
    (clipped_zero ..) (fun _ h => r.prefix_step h) cost
  rw [tier_total r.au.cap] at u
  exact ⟨r.next,r.grows hk,scaled_gain _ _ _ _ _ (Nat.cast_nonneg _) (auction_top r.au) u⟩

abbrev PriceState (V : Type) := Set V × (V → ℕ)

theorem auction_round (hk : 0 < k) (a : ∀ i, P i → Auction i S p k) :
    Can (independence V) P (fun i (z : PriceState V) => Improved i S p k z.1 z.2)
      (fun _ _ => 7*(size V:ℝ)) := by
  apply (lower_scan left_side P p k).bind
  intro F
  apply (get_offers (fun i h => a i h.1) (F:=F) (fun _ h => h.2)).bind
  intro Y
  apply Can.byWitness
  intro i₀ hi₀
  let Z := bundle S p k Y
  have cap : Z ⊆ low p k := bundle_cap (a i₀ hi₀.1.1).cap Y
  apply (upper_scan right_side _ cap (Nat.zero_le _)).bind
  intro J
  apply (read_prices J p k _).map (fun q => (J,q))
  intro i hi q hq
  subst q
  have r : Round i S J p k F Y := ⟨a i hi.1.1.1,hi.1.1.2,hi.1.2,hi.2⟩
  refine ⟨r.progress hk,?_⟩
  have l : ((low p k).ncard:ℝ) ≤ size V := Nat.cast_le.mpr (count_le _)
  have z : ((high Z p 0).ncard:ℝ) ≤ size V := Nat.cast_le.mpr (count_le _)
  linarith

end
end Oracle

end

-- Approximation.lean
section

/-!
# The deterministic approximation tree

Every one of 2k² rounds takes at most 7n queries. The progress
inequality for the last solution size is summed inductively, so the
decision tree need not retain the history of earlier states.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

variable [Fintype V]

def shortage (i : Duo V) (S : Set V) (k : ℕ) : ℝ :=
  (k:ℝ)*optimum i - optimum i - (k:ℝ)*S.ncard

theorem shortage_mono (i : Duo V) (k : ℕ) (e : S.ncard ≤ T.ncard) :
    shortage i T k ≤ shortage i S k :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (Nat.cast_nonneg _)) _

def lowerPrices (V : Type) : V → ℕ := fun _ => 0

theorem rounds (V : Type) [Fintype V] (hk : 0 < k) (t : ℕ) :
    Can (independence V) (fun _ => True)
      (fun i (z : PriceState V) => Auction i z.1 z.2 k ∧
        (t:ℝ)*shortage i z.1 k ≤ (k:ℝ)*(phi i z.1 z.2 k - phi i ∅ (lowerPrices V) k))
      (fun _ _ => (t:ℝ)*(7*size V)) := by
  induction t with
  | zero =>
    apply Can.done (∅,lowerPrices V)
    intro i _
    exact ⟨⟨start_auction ..,by simp⟩,by simp⟩
  | succ t ih =>
    apply ih.bind
    intro z
    apply (auction_round (S:=z.1) (p:=z.2) hk (fun _ h => h.2.1)).mono
    intro i hi w hw
    have cmp := shortage_mono i k hw.2.1
    have d : shortage i z.1 k ≤ (k:ℝ)*(phi i w.1 w.2 k - phi i z.1 z.2 k) := hw.2.2
    have a := hi.2.2
    refine ⟨⟨hw.1,?_⟩,?_⟩
    · push_cast
      linarith [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) t)]
    · push_cast
      linarith

theorem approximation (V : Type) [Fintype V] (hk : 0 < k) :
    Can (independence V) (fun _ => True)
      (fun i T => Common i T ∧ k*(optimum i-T.ncard) ≤ 2*optimum i)
      (fun _ _ => 14*(size V:ℝ)*(k:ℝ)^2) := by
  apply (rounds V hk (2*k^2)).map Prod.fst
  intro i _ z hz
  have d := hz.2
  have hi := (phi_range hz.1).2
  have lo : -((k:ℝ)*optimum i) ≤ phi i ∅ (lowerPrices V) k :=
    (phi_range (start_auction i k)).1
  have c : shortage i z.1 k ≤ optimum i := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ)^2 by positivity)
    push_cast at d
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨⟨hz.1.common,?_⟩,by push_cast; linarith⟩
  have cmp : (k:ℝ)*↑(optimum i-z.1.ncard) ≤ 2*(optimum i:ℝ) := by
    rw [Nat.cast_sub hz.1.common.le]
    unfold shortage at c
    linarith
  exact_mod_cast cmp

theorem approximate_start (hk : 0 < k) (b : ∀ i, P i → optimum i ≤ 2*k^3) :
    Can (independence V) P (fun i T => Common i T ∧ optimum i-T.ncard ≤ 4*k^2)
      (fun _ _ => 14*(size V:ℝ)*(k:ℝ)^2) := by
  apply ((approximation V hk).restrict (fun _ _ => trivial)).mono
  intro i hi T ht
  refine ⟨⟨ht.1,?_⟩,le_rfl⟩
  apply Nat.le_of_mul_le_mul_left _ hk
  linarith [ht.2,b i hi]

end
end Oracle

end

-- Exact.lean
section

/-!
# Exact two-matroid intersection by sequential independence queries

One decision tree must solve all pairs of matroids on a common finite
ground set. Only the proof of the bound uses the optimum. The algorithm
chooses its scale from the result of a greedy scan.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

def queryBound (n r c : ℕ) : ℝ :=
  67000*((c:ℝ)+9)*((n:ℝ)+2)*((cube r:ℝ)+1)^2*bits n

theorem cube_mono {a b : ℕ} (h : a ≤ b) : cube a ≤ cube b :=
  Nat.find_min' (cube_exists a) (h.trans_lt (cube_upper b))

theorem total_bound {n r g : ℕ} (c : ℕ) (h : g ≤ r) :
    2*(n:ℝ) + 14*(n:ℝ)*(↑(cube g+1):ℝ)^2 +
        middleCost n (bits n) (depth (cube g+1) (bits n)) (4*(cube g+1)^2) +
        finishCost n (cube g+1) (bits n) c ≤ queryBound n r c := by
  let t := (cube g:ℝ)+1
  let L := (bits n:ℝ)
  have l : 1 ≤ L := by unfold L; exact_mod_cast bits_pos n
  have kp : 1 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) (cube g)]
  have k2 : 1 ≤ t^2 := one_le_pow₀ kp
  have xl : L ≤ t^2*L := by nlinarith
  have xk : t^2 ≤ t^2*L := by nlinarith
  have p : (7+26*t^2+5*t^2*L+L)*n ≤ 39*t^2*L*n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have q : 39*t^2*L*n ≤ 1000*((c:ℝ)+9)*((n:ℝ)+2)*t^2*L := by
    have z : 39*(n:ℝ) ≤ 1000*((c:ℝ)+9)*((n:ℝ)+2) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) n]
    linarith [mul_le_mul_of_nonneg_right z (show 0 ≤ t^2*L by linarith)]
  have upper : 67000*((c:ℝ)+9)*((n:ℝ)+2)*t^2*L ≤ queryBound n r c := by
    unfold queryBound
    have k : t ≤ (cube r:ℝ)+1 := add_le_add (Nat.cast_le.mpr (cube_mono h)) le_rfl
    have nn : 0 ≤ t := by linarith
    unfold L
    gcongr
  apply le_trans _ upper
  unfold t L at p q ⊢
  unfold middleCost depth finishCost
  push_cast
  linarith only [p,q]

abbrev sameGround (i : Duo V) := i.1.E = i.2.E

variable [Fintype V]

theorem solve_nonempty (V : Type) [Fintype V] [Inhabited V] (c : ℕ) :
    Fast (independence V) sameGround Optimal (fun i _ => queryBound (size V) (optimum i) c)
      (fun _ => epsilon (bits (size V)) c) := by
  let n := size V
  let L := bits n
  have le := bits_cover n
  have lp := bits_pos n
  apply (greedy_start sameGround).before
  intro G
  let k := cube G.ncard + 1
  have kp : 0 < k := Nat.succ_pos _
  have bound (i : Duo V) (hi : sameGround i ∧ Common i G ∧ optimum i ≤ 2*G.ncard) :
      optimum i ≤ 2*k^3 := hi.2.2.trans (Nat.mul_le_mul_left _ (cube_upper _).le)
  apply (approximate_start kp bound).before
  intro S
  apply (middle (S:=S) (fun _ h => h.2.1) le (d:=4*k^2) (fun _ h => h.2.2) (depth k L)).before
  intro T
  apply (finish (S:=T) le lp kp c (fun _ h => h.1.1.1) (fun i h => bound i h.1.1)
    (fun _ h => h.2.1) (fun _ h => h.2.2)).mono
  intro i hi A ok
  have total := total_bound (n:=n) c (show Common i G from hi.1.1.2.1).le
  refine ⟨ok,?_,le_rfl⟩
  unfold k L n at *
  linarith only [total]

theorem exact_fast (V : Type) [Fintype V] (c : ℕ) :
    Fast (independence V) sameGround Optimal (fun i _ => queryBound (size V) (optimum i) c)
      (fun _ => epsilon (bits (size V)) c) := by
  cases isEmpty_or_nonempty V with
  | inr h =>
    let _ : Inhabited V := ⟨h.some⟩
    exact solve_nonempty V c
  | inl h =>
    apply Can.fast
    · apply Can.done ∅
      intro i _
      have a : Common i ∅ := ⟨i.1.empty_indep,i.2.empty_indep⟩
      have z : size V = 0 := Fintype.card_eq_zero
      have ne := count_le (best i)
      exact ⟨of_full a (by unfold optimum; omega),by unfold queryBound; positivity⟩
    · exact fun _ _ => (eps_pos ..).le

theorem eps_bound (n c : ℕ) : epsilon (bits n) c ≤ 1/((n:ℝ)+2)^c := by
  unfold epsilon
  rw [pow_mul]
  have h : (n:ℝ)+2 ≤ 2^bits n := by exact_mod_cast bits_cover n
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)

/-- An always-correct adaptive independence-query tree. For every input
the expectation and the probability tail refer to the same tree. -/
theorem exact_intersection (V : Type) [Fintype V] (c : ℕ) :
    ∃ t : Tree (independence V) (Set V), ∀ i : Duo V, i.1.E = i.2.E →
      t.safe i (Optimal i) ∧
      t.cost i ≤ queryBound (size V) (optimum i) c + 1 ∧
      t.tail i (queryBound (size V) (optimum i) c + 1) ≤ 1/((size V:ℝ)+2)^c := by
  obtain ⟨t,ht⟩ := (exact_fast V c).result
  refine ⟨t,fun i ground => ?_⟩
  obtain ⟨ok,a,b⟩ := ht i ground
  exact ⟨ok,a.trans (add_le_add le_rfl (eps_le ..)),b.trans (eps_bound ..)⟩

end
end Oracle

end

-- Certificate.lean
section

/-!
# Returning an explicit certificate of optimality

Once a maximum common independent set is known, its exchange graph has
no path between the terminals. For small solutions we can afford to read
every incidence. For larger solutions we use the shortcut search.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section

section
variable {I V A : Type} {Q : Set (I → Prop)} {P : I → Prop} {X : Finset V}
    {G : I → Digraph V} {R : I → A → Prop} {b : I → A → ℝ}

theorem Can.realize (h : Can Q P R b) (i : I) (hi : P i) : ∃ a, R i a := by
  obtain ⟨t,st,ht⟩ := h
  obtain ⟨x,_,tr⟩ := Tree.traced st (ht i hi).1
  exact ⟨x,tr.safe_eq.mp (ht i hi).1⟩

theorem Group.one {f : I → V → Prop} (g : Group Q P X f) {x : V} (hx : x ∈ X) :
    Test Q P (fun i => f i x) := by
  apply (g {x} (singleton_subset_iff.mpr hx)).congr
  simp

variable [Fintype V]

theorem read_side (a : Access Q P X G) :
    Can Q P (fun i (f : V → Finset V) => ∀ y ∈ rows X, f y = X.filter (fun x => G i x y))
      (fun _ _ => (size V:ℝ) * X.card) := by
  have get (y : V) (hy : y ∈ rows X) :=
    readSet X (fun i x => G i x y) (fun _ m => (a.incoming y (inRows.mp hy)).one m)
  apply (Can.gather (rows X) (fun y i F => F = X.filter (fun x => G i x y))
    (fun _ _ _ => (X.card:ℝ)) get).mono
  intro _ _ _ h
  rw [sum_const,nsmul_eq_mul]
  exact ⟨h,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)⟩

theorem read_all (a : Access Q P X G) :
    Can Q P (fun i D => D = G i) (fun _ _ => 2*(size V:ℝ) * X.card) := by
  apply Can.byWitness
  intro i₀ h₀
  apply (read_side a).bind
  intro f
  apply ((read_side a.rev).restrict (fun _ h => h.1)).map
    (fun g x y => if x ∈ X ↔ y ∈ X then G i₀ x y else if y ∈ X then y ∈ g x else x ∈ f y)
  intro i hi g hg
  refine ⟨?_,by linarith⟩
  ext x y
  by_cases eq : x ∈ X ↔ y ∈ X
  · rw [if_pos eq]
    exact ⟨a.known _ h₀ _ hi.1 _ _ eq,a.known _ hi.1 _ h₀ _ _ eq⟩
  rw [if_neg eq]
  by_cases hy : y ∈ X
  · have hx : x ∈ rows X := inRows.mpr (by tauto)
    rw [if_pos hy,hg _ hx,mem_filter]
    exact and_iff_right hy
  · have hx : x ∈ X := by tauto
    rw [if_neg hy,hi.2 _ (inRows.mpr hy),mem_filter]
    exact and_iff_right hx

end

variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S W : Set V} {L c : ℕ}

def Certified (i : Duo V) (z : Set V × Set V) : Prop :=
  Optimal i z.1 ∧ sideCheck i.1 z.1 z.2ᶜ ∧ sideCheck i.2 z.1 z.2 ∧
    i.1.eRk z.2ᶜ + i.2.eRk z.2 = z.1.encard

variable [Fintype V] [Inhabited V]

theorem optimal_no_path (a : Optimal i S) :
    ¬Reach (exchange i S) (term false) (term true) := by
  intro reach
  have access := exchange_access (P:=fun j => j=i) (S:=S)
    (fun j h => by change j = i at h; subst j; exact a.1)
  have n : size (Node V) ≤ 2^bits (size V) := by rw [node_size]; exact bits_cover _
  have e := erase_chords access n (fun j _ => exchange_bip j S)
    (fun j h => by change j = i at h; subst j; exact fun _ _ => id) reach
  obtain ⟨_,ok⟩ := e.realize i rfl
  have g := improve a.1 (decode ok)
  have b := a.2 _ g.1
  rw [g.2] at b
  omega

theorem from_cut (a : Optimal i S) {G : Digraph (Node V)}
    (complete : Complete (exchange i S) G (term false)) :
    Certified i (S,reachCut G) := by
  have eq : reachCut G = reachCut (exchange i S) := by
    ext x
    exact ⟨fun h => Reach.mono h complete.1,complete.2 _⟩
  rw [eq]
  obtain ⟨l,r⟩ := cut_sides (optimal_no_path a)
  have u := noCrossing_checks a.1.1 l
  have v := noCrossing_checks a.1.2 r
  exact ⟨a,u,v,certificate_rank_sum a.1.1 a.1.2 u v⟩

end
end Oracle

end

-- CertifiedTree.lean
section

/-!
# Cost of the certificate

A complete scan costs at most 2(n+2)(r+2) queries. Use it when
the cube-root scale is at most the logarithm. Otherwise a single
shortcut search fits in the total budget.
-/
namespace Oracle
open ShortcutCore ShortcutCore.Concise Finset
open scoped Classical
noncomputable section
variable {V : Type} {i : Duo V} {P : Duo V → Prop} {S T J : Set V}
    {L c k l m : ℕ} {M : Duo V → Matroid V} {x y : V}

def certCost (n r c : ℕ) : ℝ :=
  33000*((c:ℝ)+10)*((n:ℝ)+2)*((cube r:ℝ)+1)^2*bits n

theorem cert_small (n r c : ℕ) (small : cube r+1 ≤ bits n) :
    2*(↑(n+2):ℝ)*↑(r+2) ≤ certCost n r c := by
  let t := cube r+1
  have big : r+2 ≤ 3*t^2*bits n := by
    have a : 1 ≤ t^3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have b : r < t^3 := cube_upper _
    have e : t^2*t ≤ t^2*bits n := Nat.mul_le_mul_left _ small
    linarith
  have g : (r:ℝ)+2 ≤ 3*((cube r:ℝ)+1)^2*bits n := by unfold t at big; exact_mod_cast big
  have m : 2*((n:ℝ)+2)*(r+2) ≤ 2*((n:ℝ)+2)*(3*((cube r:ℝ)+1)^2*bits n) :=
    mul_le_mul_of_nonneg_left g (by positivity)
  have u : (6:ℝ) ≤ 33000*((c:ℝ)+10) := by linarith [Nat.cast_nonneg (α:=ℝ) c]
  unfold certCost
  push_cast
  linarith [mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ ((n:ℝ)+2)*((cube r:ℝ)+1)^2*bits n)]

theorem cert_large (n r c : ℕ) (large : bits n ≤ cube r+1) :
    graphBound (n+2) (bits n) (cube (r+2)) (c+1) ≤ certCost n r c := by
  have ub : r+2 ≤ (2*(cube r+1))^3 := by
    have a := cube_upper r
    have b : 1 ≤ (cube r+1)^3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    linarith
  have lim : (cube (r+2):ℝ) ≤ 2*((cube r:ℝ)+1) := by exact_mod_cast cube_small ub
  have t : (bits n:ℝ) ≤ (cube r:ℝ)+1 := by exact_mod_cast large
  have x : (cube (r+2):ℝ)*bits n ≤ 2*((cube r:ℝ)+1)*((cube r:ℝ)+1) := by gcongr
  have h := mul_le_mul_of_nonneg_left x
    (show 0 ≤ 16000*((c:ℝ)+9)*((n:ℝ)+2)*bits n by positivity)
  have a := mul_le_mul_of_nonneg_right (show 32000*((c:ℝ)+9) ≤ 33000*((c:ℝ)+10) by
    linarith [Nat.cast_nonneg (α:=ℝ) c]) (by positivity :
      0 ≤ ((n:ℝ)+2)*((cube r:ℝ)+1)^2*bits n)
  unfold graphBound certCost
  push_cast
  linarith only [a,h]

def totalCost (n r c : ℕ) : ℝ := queryBound n r (c+1) + certCost n r c

variable [Fintype V]

theorem cert_search (opt : ∀ i, P i → Optimal i S) (c : ℕ) :
    Fast (independence V) P
      (fun i G => Complete (exchange i S) G (term false))
      (fun _ _ => certCost (size V) S.ncard c) (fun _ => epsilon (bits (size V)) (c+1)) := by
  let n := size V
  have g := exchange_access (S:=S) (P:=P) (fun i hi => (opt i hi).1)
  by_cases small : cube S.ncard+1 ≤ bits n
  · apply Can.fast
    · apply (read_all g).mono
      intro i _ G h
      subst G
      rw [node_size,column_count]
      exact ⟨⟨fun _ _ => id,fun _ => id⟩,cert_small _ _ _ small⟩
    · exact fun _ _ => (eps_pos ..).le
  · let _ : Inhabited (Node V) := ⟨term false⟩
    have cover : size (Node V) ≤ 2^bits n := by rw [node_size]; exact bits_cover _
    have pos : 1 ≤ (columns S).card := by rw [column_count]; omega
    apply (graph_search g cover (bits_pos _) pos (c+1) (term false)).mono
    intro _ _ _ h
    rw [node_size,column_count]
    exact ⟨h,cert_large _ _ _ (le_of_not_ge small),le_rfl⟩

theorem certified_fast (V : Type) [Fintype V] (c : ℕ) :
    Fast (independence V) sameGround Certified (fun i _ => totalCost (size V) (optimum i) c)
      (fun _ => epsilon (bits (size V)) c) := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    apply Can.fast
    · apply Can.done (∅,∅)
      intro i _
      have z : size V = 0 := Fintype.card_eq_zero
      have ne := count_le (best i)
      have a : Common i ∅ := ⟨i.1.empty_indep,i.2.empty_indep⟩
      have l : sideCheck i.1 ∅ (∅ : Set V)ᶜ := fun x => (h.false x).elim
      have r : sideCheck i.2 ∅ ∅ := fun x => (h.false x).elim
      refine ⟨⟨of_full a (by unfold optimum; omega),l,r,certificate_rank_sum a.1 a.2 l r⟩,?_⟩
      unfold totalCost queryBound certCost
      positivity
    · exact fun _ _ => (eps_pos ..).le
  | inr h =>
    let _ : Inhabited V := ⟨h.some⟩
    apply (exact_fast V (c+1)).bind
    intro S
    apply (cert_search (S:=S) (fun _ hi => hi.2) c).map (fun G => (S,reachCut G))
    intro i hi G ok
    refine ⟨from_cut hi.2 ok,?_,?_⟩
    · rw [hi.2.eq,totalCost]
      linarith
    · have cap : 2 ≤ 2^bits (size V) := (by omega : 2 ≤ size V+2).trans (bits_cover _)
      have a := eps_scale cap c
      push_cast at a
      linarith

theorem certified_intersection (V : Type) [Fintype V] (c : ℕ) :
    ∃ t : Tree (independence V) (Set V × Set V), ∀ i : Duo V, i.1.E = i.2.E →
      t.safe i (Certified i) ∧
      t.cost i ≤ totalCost (size V) (optimum i) c + 1 ∧
      t.tail i (totalCost (size V) (optimum i) c + 1) ≤ 1/((size V:ℝ)+2)^c := by
  obtain ⟨t,ht⟩ := (certified_fast V c).result
  refine ⟨t,fun i ground => ?_⟩
  obtain ⟨ok,a,b⟩ := ht i ground
  exact ⟨ok,a.trans (add_le_add le_rfl (eps_le ..)),b.trans (eps_bound ..)⟩

end
end Oracle

end

-- Sequential.lean
section

/-!
# Sequential independence-query complexity of exact matroid intersection

Here n is the size of the finite ambient set, r the maximum common
independent size and c the desired tail exponent. All constants are
explicit. No knowledge of r is supplied to the tree.
-/
namespace Oracle
open scoped Classical
noncomputable section

theorem power_bound (r : ℕ) :
    ((cube r:ℝ)+1)^2 ≤ 4*((r:ℝ)+1)^(2/3:ℝ) := by
  have a : (cube r:ℝ)^3 ≤ (r:ℝ)+1 :=
    le_trans (by exact_mod_cast cube_le r : (cube r:ℝ)^3 ≤ r) (by linarith)
  have b : (cube r:ℝ)^2 ≤ ((r:ℝ)+1)^(2/3:ℝ) := by
    have z := Real.rpow_le_rpow (by positivity) a (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 3,show (↑(3:ℕ):ℝ)*(2/3) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast] at z
    exact z
  have h := Real.one_le_rpow (show (1:ℝ) ≤ (r:ℝ)+1 by simp) (show (0:ℝ) ≤ 2/3 by norm_num)
  nlinarith [sq_nonneg ((cube r:ℝ)-1)]

def budget (n r c : ℕ) : ℝ :=
  400000*((c:ℝ)+10)*((n:ℝ)+2)*((r:ℝ)+1)^(2/3:ℝ)*Nat.clog 2 (n+2)

theorem total_le_budget (n r c : ℕ) : totalCost n r c ≤ budget n r c := by
  have u := mul_le_mul_of_nonneg_left (power_bound r)
    (show 0 ≤ 100000*((c:ℝ)+10)*((n:ℝ)+2)*bits n by positivity)
  unfold totalCost queryBound certCost budget
  push_cast
  unfold bits at *
  linarith only [u]

/-- A single randomized decision tree for all inputs on V. It uses only
    independence queries, returns a maximum common independent set and a
    matching rank certificate on every execution, and satisfies both bounds. -/
theorem sequential_bound (V : Type) [Fintype V] (c : ℕ) :
    ∃ t : Tree (independence V) (Set V × Set V), ∀ i : Duo V, i.1.E = i.2.E →
      t.safe i (Certified i) ∧
      t.cost i ≤ budget (size V) (optimum i) c + 1 ∧
      t.tail i (budget (size V) (optimum i) c + 1) ≤ 1/((size V:ℝ)+2)^c := by
  have result : Fast (independence V) sameGround Certified
      (fun i _ => budget (size V) (optimum i) c) (fun _ => epsilon (bits (size V)) c) := by
    apply (certified_fast V c).mono
    exact fun _ _ _ h => ⟨h,total_le_budget ..,le_rfl⟩
  obtain ⟨t,ht⟩ := result.result
  refine ⟨t,fun i ground => ?_⟩
  obtain ⟨ok,a,b⟩ := ht i ground
  exact ⟨ok,a.trans (add_le_add le_rfl (eps_le ..)),b.trans (eps_bound ..)⟩

end
end Oracle

end

-- Statement.lean
section

/-!
# Exact matroid intersection on n labeled elements

The statement below expands the independence oracle, the optimum, the
certificate, and both cost bounds. The only definitions specific to the
query model are Tree, safe, and pay. Here t.pay i f is the expectation
of f evaluated on the output and the number of queries on input i.
-/
open scoped Classical
open Finset
noncomputable section

private theorem weaken_safe {I A : Type} {Q : Set (I → Prop)}
    {i : I} {t : Oracle.Tree Q A} {p q : A → Prop}
    (h : t.safe i p) (imp : ∀ a, p a → q a) : t.safe i q := by
  induction t with
  | impossible => exact h.elim
  | done x => exact imp x h
  | ask u _ _ _ yes no =>
    simp only [Oracle.Tree.safe] at h ⊢
    by_cases hu : u i
    · rw [if_pos hu] at h ⊢
      exact yes h
    · rw [if_neg hu] at h ⊢
      exact no h
  | mix _ _ _ _ _ step => exact fun o ho => step o (h o ho)

/-- For fixed n and c the tree is chosen before either matroid.
    Every run is correct. The last two expectations are for the
    query count and the indicator of exceeding the displayed bound. -/
theorem exact_matroid_intersection (n c : ℕ) :
    ∃ t : Oracle.Tree
        {q : Matroid (Fin n) × Matroid (Fin n) → Prop |
          (∃ S : Set (Fin n), q = fun i => i.1.Indep S) ∨
          (∃ S : Set (Fin n), q = fun i => i.2.Indep S)}
        (Set (Fin n) × Set (Fin n)),
    ∀ M₁ M₂ : Matroid (Fin n), M₁.E = M₂.E →
      let r := (univ.filter fun S : Set (Fin n) => M₁.Indep S ∧ M₂.Indep S).sup Set.ncard
      let Q : ℝ := 400000*((c:ℝ)+10)*((n:ℝ)+2)*((r:ℝ)+1)^(2/3:ℝ)*Nat.clog 2 (n+2) + 1
      t.safe (M₁,M₂) (fun z =>
        M₁.Indep z.1 ∧ M₂.Indep z.1 ∧ z.1.ncard = r ∧
        M₁.eRk z.2ᶜ + M₂.eRk z.2 = z.1.encard) ∧
      t.pay (M₁,M₂) (fun _ j => (j:ℝ)) ≤ Q ∧
      t.pay (M₁,M₂) (fun _ j => if Q < (j:ℝ) then 1 else 0) ≤ 1/((n:ℝ)+2)^c := by
  obtain ⟨t, ht⟩ := Oracle.sequential_bound (Fin n) c
  refine ⟨t, ?_⟩
  intro M₁ M₂ ground
  let i := (M₁,M₂)
  have r_eq :
      (univ.filter fun S : Set (Fin n) => M₁.Indep S ∧ M₂.Indep S).sup Set.ncard =
      Oracle.optimum i := by
    apply le_antisymm
    · exact Finset.sup_le fun _ h => Oracle.Common.le (i := i) (mem_filter.mp h).2
    · exact Finset.le_sup (b := Oracle.best i) (f := Set.ncard)
        (mem_filter.mpr ⟨mem_univ _, (Oracle.best_ok i).1⟩)
  obtain ⟨safe, cost, tail⟩ := ht i ground
  dsimp only
  rw [r_eq]
  refine ⟨weaken_safe safe fun z hz => ⟨hz.1.1.1, hz.1.1.2, hz.1.eq, hz.2.2.2⟩, ?_, ?_⟩
  · rw [← Oracle.Tree.pay_cost safe] at cost
    simp only [Oracle.size, Fintype.card_fin] at cost
    exact cost
  · simp only [Oracle.size, Fintype.card_fin] at tail
    exact tail

end

end

#check exact_matroid_intersection
#print axioms exact_matroid_intersection
#print axioms Oracle.sequential_bound
