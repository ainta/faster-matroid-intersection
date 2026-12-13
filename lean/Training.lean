import Intersect
import SampleTail

/-! # Fitting the rule from finitely many sampled greedy bases

Only O(n²) statistics are required, even though there may be
exponentially many rules. Costs and prediction frequencies are
computed from the same sample. Errors below ε for the individual
statistics give an additive 2 n ε population cost guarantee.
-/
noncomputable section
namespace BatchMI.Smooth.Rule
open Finset BatchMI.Finite Scores
open scoped Classical

variable {α S I : Type*} [LinearOrder α] [Fintype α]
variable (R : Rule α) (M : Rank α) (z : α → S → ℝ)

def option (i : α) (k : α ⊕ Bool) : (α → S) → Prop :=
  match k with
  | .inl j => beats z i j
  | .inr b => Bits.point (b = true)

def code (i : α) : α ⊕ Bool :=
  if R.pair.mate i = i then .inr (decide (R.fixed i)) else .inl (R.pair.mate i)

@[simp] theorem encoded (i : α) : option z i (R.code i) = R.decision z i := by
  by_cases h : R.pair.mate i = i <;> simp [code,option,decision,h]

abbrev Index (α : Type*) := α × (α ⊕ Bool) × Bool

def obs (j : Index α) (o : α → S) : ℝ :=
  let b := flag (option z j.1 j.2.1 o)
  if j.2.2 then b else |flag (event M z j.1 o)-b|

theorem obs_range (j : Index α) (o : α → S) :
    0 ≤ obs M z j o ∧ obs M z j o ≤ 1 := by
  unfold obs flag
  dsimp only
  split_ifs <;> norm_num

omit [LinearOrder α] in
theorem index_count :
    Fintype.card (Index α) = Fintype.card α * ((Fintype.card α + 2) * 2) := by
  simp [Index]

variable [Fintype I] (x : I → α → S)

def estimate (i : α) : ℝ := empirical (fun o => flag (R.decision z i o)) x

def sample_cost (i : α) : ℝ :=
  empirical (fun o => |flag (event M z i o)-flag (R.decision z i o)|) x

def objective := ∑ i, R.sample_cost M z x i

def optimal := ∀ Q : Rule α, R.objective M z x ≤ Q.objective M z x

instance : Nonempty (Rule α) := ⟨⟨⟨id,fun _ => rfl⟩,fun _ => False⟩⟩

instance : Fintype (Rule α) := Fintype.ofInjective
  (fun r : Rule α => (r.pair.mate,r.fixed)) (by
    rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,b⟩ he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩; rfl)

theorem minimizer : ∃ Q : Rule α, Q.optimal M z x := by
  obtain ⟨Q,_,hq⟩ := univ.exists_min_image (fun r : Rule α => r.objective M z x)
    univ_nonempty
  exact ⟨Q,fun r => hq r (mem_univ _)⟩

theorem valid [Nonempty I] : R.profile (R.estimate z x) := by
  constructor
  · intro i hi
    simp [estimate,empirical,decision,hi,Bits.point]
  intro i hi
  simp only [estimate,empirical,complementary z hi,flag_not,avg_sub,avg_const]

variable [Fintype S] (ε : ℝ)

def reliable := ∀ j, |empirical (obs M z j) x - avg (obs M z j)| ≤ ε

theorem prediction (h : reliable M z x ε) : R.accurate z (R.estimate z x) ε := by
  intro i
  have hh := h (i,R.code i,true)
  have he : obs M z (i,R.code i,true) = fun o => flag (R.decision z i o) := by
    funext o; simp [obs]
  rw [he] at hh
  exact hh

theorem component (h : reliable M z x ε) (i : α) :
    |R.sample_cost M z x i-R.error_at M z i| ≤ ε := by
  have hh := h (i,R.code i,false)
  have he : obs M z (i,R.code i,false) = fun o =>
      |flag (event M z i o)-flag (R.decision z i o)| := by
    funext o; simp [obs]
  rw [he] at hh
  exact hh

theorem objective_gap (h : reliable M z x ε) :
    |R.objective M z x-R.error M z| ≤ Fintype.card α * ε := by
  rw [objective,error,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=univ) (fun i _ => R.component M z x ε h i)

theorem cost_bound (h : reliable M z x ε) (hk : R.optimal M z x) (Q : Rule α) :
    R.error M z ≤ Q.error M z + 2 * Fintype.card α * ε := by
  linarith only [(abs_le.mp (R.objective_gap M z x ε h)).1,
    (abs_le.mp (Q.objective_gap M z x ε h)).2,hk Q]

theorem confidence [Nonempty S] [DecidableEq I] [Nonempty I]
    (he : 0 ≤ ε) (hu : ε ≤ 1) :
    pr (fun y : I → α → S => ¬reliable M z y ε) ≤
     Fintype.card α * (Fintype.card α + 2:ℝ) * 4 * Real.exp (-Fintype.card I * ε^2 / 4) := by
  apply (sample_all (obs M z) (obs_range M z) he hu).trans_eq
  rw [index_count]
  push_cast; ring

end BatchMI.Smooth.Rule
#print axioms BatchMI.Smooth.Rule.minimizer
#print axioms BatchMI.Smooth.Rule.valid
#print axioms BatchMI.Smooth.Rule.cost_bound
#print axioms BatchMI.Smooth.Rule.confidence

