import LowLoss

/-! # Summing the vertex charges

A single linear test against the vector toll / 2 - bias on each side
suffices. The two bias terms cancel up to the difference of the marginal
variances. This argument uses no transportation LP or entropy identity.
-/
noncomputable section
namespace BatchMI.Smooth.Frame
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (E : Frame α)

theorem distance_triangle (s : Bool) (i j k : α) :
    Real.sqrt (E.distance s i k) ≤ Real.sqrt (E.distance s i j)+Real.sqrt (E.distance s j k) := by
  let u := fun l => E.y s i l-E.y s j l
  let v := fun l => E.y s j l-E.y s k l
  have h₁ : (∑ l, u l*v l)^2 ≤ E.distance s i j * E.distance s j k :=
    sum_mul_sq_le_sq_mul_sq univ u v
  have h₂ : ∑ l, u l*v l ≤ Real.sqrt (E.distance s i j) * Real.sqrt (E.distance s j k) := by
    rw [← Real.sqrt_mul (E.dist_nn _ _ _)]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h₁)
  have he : E.distance s i k = E.distance s i j + E.distance s j k + 2*∑ l, u l*v l := by
    simp only [distance,mul_sum,← sum_add_distrib,u,v]
    exact sum_congr rfl fun _ _ => by ring
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  nlinarith only [h₂,he,Real.sq_sqrt (E.dist_nn s i j),Real.sq_sqrt (E.dist_nn s j k)]

def metric (s : Bool) : Geometry α where
  d i j := Real.sqrt (E.distance s i j)
  self i := by simp [distance]
  pos _ _ := Real.sqrt_nonneg _
  sym i j := by rw [E.distance_sym s i j]
  triangle := E.distance_triangle s

theorem metric_cost (s : Bool) : (E.metric s).cost = E.distance s := by
  funext i j
  exact Real.sq_sqrt (E.dist_nn s i j)

def adj (s : Bool) (i : α) := E.toll s i/2-E.bias s i

theorem admissible (s : Bool) :
    (E.metric s).feasible (E.adj s) (8*rate α) := by
  intro i j he
  have hi := E.toll_min s i j
  have hj := E.toll_min s j i
  rw [price,if_neg he] at hi
  rw [price,if_neg he.symm,E.distance_sym s j i] at hj
  rw [E.metric_cost]
  unfold adj
  linarith

variable {Ω : Type*} [Fintype Ω]

def variance_row (P : Law Ω) (X : Ω → α → ℝ) (i : α) :=
  P.mean (fun o => X o i)*(1-P.mean (fun o => X o i))

def robust (A : Network α) (P : Law Ω) (X : Ω → α → ℝ) :=
  (∀ o i, X o i = 0 ∨ X o i = 1) ∧
  (∀ f : α → ℝ, P.variance (fun o => ∑ i, f i * X o i) ≤ 2*A.energy f)

theorem test_side (s : Bool) (A : Network α) (P : Law Ω) (X : Ω → α → ℝ)
    (h : robust A P X) :
    ∑ i, (E.toll s i/2-E.bias s i)*variance_row P X i ≤
    128*rate α * charge A (E.distance s) := by
  have ht := variance_test (E.metric s) A P X h.1 h.2 (E.adj s) (8*rate α)
    (mul_nonneg (by norm_num) rate_nn) (E.admissible s)
  rw [E.metric_cost] at ht
  exact ht.trans_eq (by ring)

def cost_of (s : Bool) (ν : α → ℝ) := ∑ i, ν i * E.toll s i

theorem joint (A B : Network α) (P : Law Ω) {Ω' : Type*} [Fintype Ω'] (Q : Law Ω')
    (X : Ω → α → ℝ) (Y : Ω' → α → ℝ) (hx : robust A P X) (hy : robust B Q Y) :
    E.cost_of false (variance_row P X) + E.cost_of true (variance_row Q Y) ≤
      256*rate α*(charge A (E.distance false) + charge B (E.distance true)) +
      2*Real.log ((Fintype.card α:ℝ)+1) * ∑ i, |variance_row P X i - variance_row Q Y i| := by
  let a := variance_row P X
  let b := variance_row Q Y
  let L := Real.log ((Fintype.card α:ℝ)+1)
  have hh (i : α) :
      a i * E.toll false i + b i * E.toll true i ≤
        2*((E.toll false i/2 - E.bias false i)*a i) +
        2*((E.toll true i/2 - E.bias true i)*b i) + 2*L * |a i-b i| := by
    have h1 : |E.bias false i| ≤ L := by
      simp only [bias,Bool.not_false,L,abs_le]
      constructor <;> linarith [E.phi_lower false i,E.phi_lower true i,
        E.phi_upper false i,E.phi_upper true i]
    have h2 : E.bias false i*(a i-b i) ≤ L*|a i-b i| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have ht : E.bias true i = -E.bias false i := by simp [bias]
    rw [ht]
    linarith
  have hu := sum_le_sum (s:=univ) fun i _ => hh i
  simp only [sum_add_distrib,← mul_sum] at hu
  apply hu.trans
  have ha := E.test_side false A P X hx
  have hb := E.test_side true B Q Y hy
  unfold L a b
  linarith only [ha,hb]

def alone (s : Bool) (i : α) := ¬∃ j, E.pair s i j
def unpaid (s : Bool) (ν : α → ℝ) := ∑ i, ν i * flag (E.alone s i)
def cross (s : Bool) (A : Network α) :=
  ∑ i, ∑ j, A.w i j * flag (i≠j ∧ ¬E.pair s i j)

theorem alone_bound (s : Bool) (ν : α → ℝ) (hn : ∀ i, 0 ≤ ν i) :
    E.unpaid s ν ≤ 2*E.cost_of s ν := by
  rw [unpaid,cost_of,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hn i)
  by_cases h : E.alone s i
  · have hh : 1/2 ≤ E.toll s i := le_of_not_gt fun ht =>
      let ⟨j,hj,_⟩ := E.cheap_partner ht
      h ⟨j,hj⟩
    rw [flag_yes h]
    linarith
  rw [flag_no h]
  exact mul_nonneg (by norm_num) (E.toll_nn _ _)

theorem cross_bound (s : Bool) (A : Network α) (ν : α → ℝ)
    (hd : ∀ i, A.degree i ≤ 2*ν i) :
    E.cross s A ≤ 32*rate α*charge A (E.distance s) + 8*E.cost_of s ν := by
  have hh (i j : α) :
      A.w i j * flag (i≠j ∧ ¬E.pair s i j) ≤
        16*rate α*(A.w i j*E.distance s i j) + 2*(A.w i j*E.toll s i) +
          2*(A.w j i*E.toll s j) := by
    have hi : flag (i≠j ∧ ¬E.pair s i j) ≤
        2*(8*rate α*E.distance s i j + E.toll s i + E.toll s j) := by
      by_cases h : i≠j ∧ ¬E.pair s i j
      · rw [flag_yes h]; linarith [E.nonmatch h.1 h.2]
      rw [flag_no h]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) rate_nn) (E.dist_nn _ _ _))
        (E.toll_nn _ _)) (E.toll_nn _ _))
    rw [A.sym j i]
    exact (mul_le_mul_of_nonneg_left hi (A.pos i j)).trans_eq (by ring)
  have ht : ∑ i, ∑ j, A.w i j * E.toll s i ≤ 2*E.cost_of s ν := by
    rw [cost_of,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd i) (E.toll_nn _ _)
  have hu := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hh i j
  simp only [sum_add_distrib,← mul_sum] at hu
  rw [sum_comm (f:=fun i j => A.w j i * E.toll s j)] at hu
  apply hu.trans
  unfold charge
  linarith only [ht]

end BatchMI.Smooth.Frame
#print axioms BatchMI.Smooth.Frame.joint
#print axioms BatchMI.Smooth.Frame.alone_bound
#print axioms BatchMI.Smooth.Frame.cross_bound

