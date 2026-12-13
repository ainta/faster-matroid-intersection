import ConeFinite
import Trace

/-! # A transportation linear program on the complete graph

The constraint matrix encodes a loopless undirected weighting with
prescribed degrees and an upper bound on the total cost. Either orientation
of an edge is allowed. A dummy variable and diagonal entries supply slack.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*}

def edgeData (c : α → α → ℝ) : Option (α × α) → Option α → ℝ
  | none, none => 1
  | none, some _ => 0
  | some (i,j), none => if i=j then 1 else c i j
  | some (i,j), some k => if i=j then 0 else Network.unit i k + Network.unit j k

def target (d : α → ℝ) (E : ℝ) : Option α → ℝ
  | none => E
  | some k => d k

theorem edge_pos {c : α → α → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    ∀ e i, 0 ≤ edgeData c e i := by
  rintro (_ | ⟨i,j⟩) (_|k)
  · simp [edgeData]
  · simp [edgeData]
  · simp only [edgeData]
    split
    · norm_num
    exact hc _ _
  · simp only [edgeData]
    split
    · exact le_rfl
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

theorem edge_column (c : α → α → ℝ) : ∀ e, ∃ i, 1 ≤ edgeData c e i := by
  rintro (_|⟨i,j⟩)
  · exact ⟨none,le_rfl⟩
  by_cases he : i = j
  · exact ⟨none,by simp [edgeData,he]⟩
  exact ⟨some i,by simp [edgeData,he,Network.unit,Ne.symm he]⟩

variable [Fintype α]

theorem edge_dual {c : α → α → ℝ} {d : α → ℝ} {E : ℝ}
    (hd : ∀ p : α → ℝ, ∀ β : ℝ, 0 ≤ β →
      (∀ i j, i ≠ j → p i + p j ≤ β*c i j) → ∑ i, p i*d i ≤ β*E)
    (q : Option α → ℝ)
    (h : ∀ e, ∑ i, q i * edgeData c e i ≤ 0) :
    ∑ i, q i * target d E i ≤ 0 := by
  have hq : q none ≤ 0 := by simpa [Fintype.sum_option,edgeData] using h none
  let p := fun i => q (some i)
  have he (i j : α) (hn : i ≠ j) : p i + p j ≤ -q none * c i j := by
    have hh := h (some (i,j))
    rw [Fintype.sum_option] at hh
    simp only [edgeData,hn,if_false,mul_add,sum_add_distrib] at hh
    have hg (x : α) : ∑ k, q (some k)*Network.unit x k = p x := by
      simp only [p,mul_comm _ (Network.unit x _)]
      exact Network.eval_unit x p
    rw [hg i,hg j] at hh
    linarith
  have hi := hd p (-q none) (neg_nonneg.mpr hq) he
  rw [Fintype.sum_option]
  change q none*E + ∑ i, p i*d i ≤ 0
  linarith

def alive (x : Option (α × α) → ℝ) (i j : α) : ℝ :=
  if i=j then 0 else x (some (i,j))

def merge (x : Option (α × α) → ℝ) (hx : 0 ≤ x) : Network α where
  w i j := alive x i j + alive x j i
  sym i j := add_comm _ _
  pos i j := by
    apply add_nonneg <;> unfold alive <;> split
    · exact le_rfl
    · exact hx _
    · exact le_rfl
    · exact hx _

theorem merge_degree (c : α → α → ℝ) {x : Option (α × α) → ℝ} (hx : 0 ≤ x)
    (k : α) :
    (merge x hx).degree k = Cone.linear (edgeData c) x (some k) := by
  have he (i j : α) : x (some (i,j)) * edgeData c (some (i,j)) (some k) =
      (if i=k then alive x i j else 0) + (if j=k then alive x i j else 0) := by
    by_cases h : i=j <;> by_cases hi : i=k <;> by_cases hj : j=k <;>
      simp_all [edgeData,alive,Network.unit]
  rw [Cone.linear,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,Network.degree,merge,show edgeData c none (some k)=0 from rfl,
    mul_zero,zero_add]
  rw [sum_comm (f:=fun i j => if i=k then alive x i j else 0)]
  simp only [Fintype.sum_ite_eq']

def charge (A : Network α) (c : α → α → ℝ) :=
  (∑ i, ∑ j, A.w i j * c i j) / 2

theorem merge_cost (c : α → α → ℝ) (hc : ∀ i j, c i j = c j i)
    {x : Option (α × α) → ℝ} (hx : 0 ≤ x) :
    charge (merge x hx) c ≤ Cone.linear (edgeData c) x none := by
  have he : ∑ i, ∑ j, alive x j i * c i j = ∑ i, ∑ j, alive x i j * c i j := by
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hc j i]
  simp only [charge,merge,add_mul,sum_add_distrib,he,add_self_div_two]
  rw [Cone.linear,Fintype.sum_option,Fintype.sum_prod_type]
  apply le_add_of_nonneg_of_le (show 0 ≤ x none * edgeData c none none from
    mul_nonneg (hx _) (show 0 ≤ (1:ℝ) from zero_le_one))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : i=j
  · simpa [h,edgeData,alive] using (show 0 ≤ x (some (j,j)) from hx _)
  simp [h,edgeData,alive]

theorem transport_duality {c : α → α → ℝ} {d : α → ℝ} {E : ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hd : ∀ p : α → ℝ, ∀ β : ℝ, 0 ≤ β →
      (∀ i j, i ≠ j → p i + p j ≤ β*c i j) → ∑ i, p i*d i ≤ β*E) :
    ∃ B : Network α, (∀ i, B.w i i = 0) ∧
      (∀ i, B.degree i = d i) ∧ charge B c ≤ E := by
  obtain ⟨x,hx,he⟩ := Cone.alternative (edgeData c) (target d E)
    (edge_pos hc) (edge_column c) (edge_dual hd)
  refine ⟨merge x hx,fun i => ?_, fun i => ?_,?_⟩
  · simp [merge,alive]
  · exact (merge_degree c hx i).trans (he (some i))
  exact (merge_cost c hs hx).trans_eq (he none)

end BatchMI.Smooth
#print axioms BatchMI.Smooth.transport_duality

