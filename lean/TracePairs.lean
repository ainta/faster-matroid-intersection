import MatchBound

/-! # From the linear response equations to pairs with small interaction

This combines the inverse Laplacian estimate, the variance test and
the low-cost path argument. The two inputs are networks, finite laws on
bit vectors, and the variance hypotheses on each side. Neither graph of
pairs is provided as an input.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical
variable {α Ω Ω' : Type*} [Fintype α] [Fintype Ω] [Fintype Ω']

namespace Network

def vectors (A B : Network α) {τ : ℝ} (ht : 0 < τ) : Frame α where
  y s i k := if s then -A.price B ht k i else A.tangent B ht k i
  jump i k := by
    simp only [tangent,Bool.false_eq_true,if_false,if_true,sub_neg_eq_add,sub_add_cancel]
    by_cases h : i=k
    · simp [unit,h]
    simp [unit,h,Ne.symm h]

theorem sum_energy (A : Network α) (u : α → α → ℝ) :
    (∑ i, ∑ j, A.w i j * ∑ k, (u k i-u k j)^2) / 2 = ∑ k, A.energy (u k) := by
  simp only [energy,div_eq_mul_inv,← sum_mul,mul_sum]
  congr 1
  rw [sum_comm (f:=fun k i => ∑ j, A.w i j * (u k i - u k j)^2)]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem left_charge (A B : Network α) {τ : ℝ} (ht : 0 < τ) :
    charge A ((A.vectors B ht).distance false) = ∑ k, A.energy (A.tangent B ht k) :=
  A.sum_energy _

theorem right_charge (A B : Network α) {τ : ℝ} (ht : 0 < τ) :
    charge B ((A.vectors B ht).distance true) = ∑ k, B.energy (A.price B ht k) := by
  unfold charge Frame.distance
  simp only [vectors,if_true,neg_sub_neg]
  simp_rw [sub_sq_comm (A.price B ht _ _) (A.price B ht _ _)]
  exact B.sum_energy _

end Network

namespace Frame

def marginal (P : Law Ω) (X : Ω → α → ℝ) (i : α) := P.mean fun o => X o i

theorem marginal_range {A : Network α} {P : Law Ω} {X : Ω → α → ℝ}
    (hx : robust A P X) (i : α) : 0 ≤ marginal P X i ∧ marginal P X i ≤ 1 := by
  constructor
  · rw [← P.const 0]
    apply P.mono
    intro o
    rcases hx.1 o i with h|h <;> simp [h]
  rw [← P.const 1]
  apply P.mono
  intro o
  rcases hx.1 o i with h|h <;> simp [h]

theorem var_range {A : Network α} {P : Law Ω} {X : Ω → α → ℝ}
    (hx : robust A P X) (i : α) : 0 ≤ variance_row P X i ∧ variance_row P X i ≤ 1/4 := by
  change 0 ≤ marginal P X i*(1-marginal P X i) ∧ marginal P X i*(1-marginal P X i) ≤ 1/4
  obtain ⟨hn,hu⟩ := marginal_range hx i
  exact ⟨mul_nonneg hn (sub_nonneg.mpr hu),by nlinarith [sq_nonneg (2*marginal P X i-1)]⟩

theorem var_lip {A B : Network α} {P : Law Ω} {Q : Law Ω'} {X : Ω → α → ℝ} {Y : Ω' → α → ℝ}
    (hx : robust A P X) (hy : robust B Q Y) (i : α) :
    |variance_row P X i-variance_row Q Y i| ≤ |marginal P X i-marginal Q Y i| := by
  obtain ⟨ha,hb⟩ := marginal_range hx i
  obtain ⟨hc,hd⟩ := marginal_range hy i
  have he : variance_row P X i - variance_row Q Y i =
      (marginal P X i-marginal Q Y i)*(1-marginal P X i-marginal Q Y i) :=
    by unfold variance_row marginal; ring
  rw [he,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

def burden (E : Frame α) (s : Bool) (A : Network α) (ν : α → ℝ) :=
  E.unpaid s ν + E.cross s A

theorem loss_bound (E : Frame α) (A B : Network α) (P : Law Ω) (Q : Law Ω')
    (X : Ω → α → ℝ) (Y : Ω' → α → ℝ)
    (hx : robust A P X) (hy : robust B Q Y)
    (ha : ∀ i, A.degree i ≤ 2*variance_row P X i)
    (hb : ∀ i, B.degree i ≤ 2*variance_row Q Y i) :
    E.burden false A (variance_row P X) + E.burden true B (variance_row Q Y) ≤
      2592*rate α*(charge A (E.distance false)+charge B (E.distance true)) +
      20*Real.log ((Fintype.card α:ℝ)+1) * ∑ i, |marginal P X i - marginal Q Y i| := by
  have hu := E.joint A B P Q X Y hx hy
  have hl := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun i _ => var_lip hx hy i)
    (Real.log_nonneg (show 1 ≤ (Fintype.card α : ℝ)+1 by simp))
  have ha' := E.alone_bound false _ (fun i => (var_range hx i).1)
  have hb' := E.alone_bound true _ (fun i => (var_range hy i).1)
  unfold burden
  linarith only [hu,hl,ha',hb',E.cross_bound false A _ ha,E.cross_bound true B _ hb]

theorem pairs_from_trace (A B : ℕ → Network α) {τ : ℝ} (ht : 0 < τ) (m : ℕ)
    (P : Law Ω) (Q : Law Ω') (X : Ω → α → ℝ) (Y : Ω' → α → ℝ)
    (hx : robust (A m) P X) (hy : robust (B m) Q Y)
    (ha : ∀ i, (A m).degree i ≤ 2*variance_row P X i)
    (hb : ∀ i, (B m).degree i ≤ 2*variance_row Q Y i) :
    let E := (A m).vectors (B m) ht
    E.burden false (A m) (variance_row P X) + E.burden true (B m) (variance_row Q Y) ≤
      2592*rate α*((∑ j, (A m).deriv (B m) ht (Network.carry A B ht m) j) +
        Fintype.card α*(m*Real.sqrt (8*τ*Real.log (Fintype.card α+1)))) +
      20*Real.log ((Fintype.card α:ℝ)+1) * ∑ i, |marginal P X i-marginal Q Y i| := by
  intro E
  have hd (i : α) : ((A m).plus (B m)).degree i ≤ 1 := by
    have he : ((A m).plus (B m)).degree i = (A m).degree i + (B m).degree i := by
      simp only [Network.degree,Network.plus,sum_add_distrib]
    linarith [ha i,hb i,(var_range hx i).2,(var_range hy i).2]
  apply (E.loss_bound (A m) (B m) P Q X Y hx hy ha hb).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) rate_nn)
  unfold E
  rw [Network.left_charge,Network.right_charge,← sum_add_distrib]
  exact Network.multiscale_trace A B ht m hd

end Frame
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Frame.pairs_from_trace

