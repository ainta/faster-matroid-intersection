import Bump

/-! # Charging the dual objective to the variances

For a signed difference of two bit vectors, compare each positive center
against the total possible cancellation on its support. The supports
are disjoint. This turns a family of variance bounds into one bound on
the objective of every dual solution.
-/
noncomputable section
namespace BatchMI.Smooth.Geometry
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α]

omit [Fintype α] in
theorem cancel (S : Finset α) (z : α → ℝ) {r h : ℝ}
    (hz : ∀ j, 0 ≤ z j) (hr : ∀ j, z j ≤ r) (hr0 : 0 ≤ r)
    (hc : r ≤ h + ∑ j ∈ S, z j) :
    r^2 ≤ h^2 + ∑ j ∈ S, (2*r*z j - z j^2) := by
  rw [sum_sub_distrib,← mul_sum]
  by_cases ha : ∑ j ∈ S, z j ≤ r
  · have hs : ∑ j ∈ S, z j ^ 2 ≤ (∑ j ∈ S, z j)^2 := by
      conv_rhs => rw [sq,mul_sum]
      exact sum_le_sum fun j hj => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (single_le_sum (f:=z) (fun k _ => hz k) hj) (hz j)
    have hdiff := pow_le_pow_left₀ (sub_nonneg.mpr ha)
      (show r - ∑ j ∈ S, z j ≤ h by linarith) 2
    nlinarith only [hs,hdiff]
  have hs : ∑ j ∈ S, z j ^ 2 ≤ r * ∑ j ∈ S, z j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hr j) (hz j)
  nlinarith only [hs,mul_le_mul_of_nonneg_left (not_le.mp ha).le hr0,sq_nonneg h]

theorem triangle_sum (f v : α → ℝ) (i : α) (hf : ∀ j, 0 ≤ f j) (hi : |v i| = 1) :
    f i ≤ |∑ j, f j * v j| + ∑ j ∈ univ.erase i, f j * |v j| := by
  have he := add_sum_erase univ (fun j => f j * v j) (mem_univ i)
  calc
    _ = |(∑ j, f j*v j) - ∑ j ∈ univ.erase i, f j * v j| := by
      rw [← he, add_sub_cancel_right,abs_mul,abs_of_nonneg (hf i),hi,mul_one]
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      apply add_le_add_right
      apply (abs_sum_le_sum_abs _ _).trans_eq
      apply sum_congr rfl
      intro j _
      rw [abs_mul,abs_of_nonneg (hf j)]

variable (G : Geometry α) {p : α → ℝ} {β : ℝ}

omit [Fintype α] in
theorem charge_out (hb : 0 ≤ β) (hf : G.feasible p β)
    {v : α → ℝ} (hv : ∀ j, |v j| = 0 ∨ |v j| = 1) (i j : α) (hne : i ≠ j) :
    flag (0 < G.bump p β i j) * (p j * |v j|) ≤
      -(2*Real.sqrt (p i)*(G.bump p β i j * |v j|) - (G.bump p β i j * |v j|)^2) := by
  rcases hv j with h | h
  · simp [h]
  by_cases ht : 0 < G.bump p β i j
  · rw [flag_yes ht,h,one_mul,mul_one,mul_one]
    linarith [G.negative_charge hb hf hne ht]
  rw [flag_no ht,le_antisymm (not_lt.mp ht) (G.bump_pos _ _)]
  simp

theorem center (hb : 0 ≤ β) (hf : G.feasible p β)
    {v : α → ℝ} (hv : ∀ j, |v j| = 0 ∨ |v j| = 1) (i : α) :
    ∑ j, flag (0 < G.bump p β i j) * (p j * |v j|) ≤
      (∑ j, G.bump p β i j * v j)^2 := by
  let f := G.bump p β i
  let r := Real.sqrt (p i)
  let z := fun j => f j * |v j|
  let q := ∑ j ∈ univ.erase i, (2*r*z j - z j^2)
  have hn : ∀ j, 0 ≤ z j := fun j => mul_nonneg (G.bump_pos _ _) (abs_nonneg _)
  have hu : ∀ j, z j ≤ r := by
    intro j
    rcases hv j with h|h
    · simp [z,h,r]
    simpa [z,h,f,r] using (G.bump_le (p:=p) (β:=β) i j)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by
    apply sum_nonneg
    intro j _
    nlinarith [hn j,hu j]
  have hs : ∑ j ∈ univ.erase i, flag (0 < f j) * (p j * |v j|) ≤ -q := by
    unfold q
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j hj => G.charge_out hb hf hv i j (mem_erase.mp hj).1.symm
  rw [← add_sum_erase _ _ (mem_univ i)]
  change flag (0 < f i)*(p i * |v i|) +
    ∑ j ∈ univ.erase i, flag (0 < f j) * (p j * |v j|) ≤ (∑ j, f j*v j)^2
  by_cases ht : 0 < f i
  · rcases hv i with h | h
    · rw [h,mul_zero,mul_zero,zero_add]
      exact hs.trans ((neg_nonpos.mpr hq).trans (sq_nonneg _))
    have hp : 0 < p i := G.bump_center ht
    have hi : f i = r := G.bump_top _
    have hc := triangle_sum f v i (fun _ => G.bump_pos _ _) h
    rw [hi] at hc
    have hh : r^2 ≤ |∑ j, f j * v j|^2 + q :=
      cancel _ z hn hu hr hc
    rw [sq_abs,show r^2 = p i from Real.sq_sqrt hp.le] at hh
    rw [flag_yes ht,h,mul_one,one_mul]
    linarith
  rw [flag_no ht,zero_mul,zero_add]
  exact hs.trans ((neg_nonpos.mpr hq).trans (sq_nonneg _))

theorem pointwise (hb : 0 ≤ β) (hf : G.feasible p β)
    {v : α → ℝ} (hv : ∀ j, |v j| = 0 ∨ |v j| = 1) :
    ∑ j, p j * |v j| ≤ ∑ i, (∑ j, G.bump p β i j*v j)^2 := by
  apply le_trans _ (sum_le_sum (s:=univ) fun i _ => G.center hb hf hv i)
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  by_cases hj : 0 < p j
  · have h : 0 < G.bump p β j j := by
      rw [G.bump_top]
      exact Real.sqrt_pos.2 hj
    have ht := single_le_sum (s:=univ) (f:=fun i => flag (0 < G.bump p β i j))
      (fun _ _ => flag_nonneg _) (mem_univ j)
    rw [flag_yes h] at ht
    exact le_mul_of_one_le_left (mul_nonneg hj.le (abs_nonneg _)) ht
  exact le_trans (one_mul _).symm.le
    (mul_le_mul_of_nonpos_right (G.flag_sum hb hf j)
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (abs_nonneg _)))

end BatchMI.Smooth.Geometry
#print axioms BatchMI.Smooth.Geometry.pointwise

