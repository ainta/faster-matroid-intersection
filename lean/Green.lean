import Network

/-! # Total flow in the price derivative

For a column z of the regularized inverse, one has
τ (Σ |(Bz)ᵢ|)² ≤ 8 log(n+1) for any subnetwork B. We use the
positive shifted function 1 + n τ z and a scalar Young inequality.
-/

noncomputable section
namespace BatchMI.Smooth.Network
open Finset
open scoped Classical

theorem log_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2 ≤ (a+b)*((a-b)*(Real.log a - Real.log b)) := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ho : y ≤ x) :
      (x-y)^2 ≤ (x+y)*((x-y)*(Real.log x - Real.log y)) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hh
    have ht : (Real.log y - Real.log x + 1)*x ≤ y :=
      (le_div_iff₀ hx).mp (by linarith)
    have hn : 0 ≤ y*(Real.log x - Real.log y) :=
      mul_nonneg hy.le (sub_nonneg.mpr (Real.log_le_log hy ho))
    have he : x-y ≤ (x+y)*(Real.log x - Real.log y) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ho)]
  rcases le_total a b with h|h
  · nlinarith [aux b a hb ha h]
  exact aux a b ha hb h

theorem young_log {d a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a-b = γ*d) (p : ℝ) :
    γ*(2*p*|d|) ≤ p^2 * (a+b) + γ*(d*(Real.log a - Real.log b)) := by
  have he := log_product ha hb
  rw [h] at he
  apply le_of_mul_le_mul_left _ (show 0 < a+b from by linarith)
  have hs := sq_nonneg (p*(a+b)-γ*|d|)
  have hi : (p*(a+b)-γ*|d|)^2 =
      p^2*(a+b)^2 - 2*p*(a+b)*γ*|d|+(γ*d)^2 := by
    have hw : |d|^2 = d^2 := sq_abs _
    rw [sub_sq,mul_pow γ |d|,hw]
    ring
  rw [hi] at hs
  nlinarith

variable {α : Type*} [Fintype α] (A : Network α)

def variation (u : α → ℝ) := ∑ i, ∑ j, A.w i j * |u i - u j|

theorem row_le (B : Network α) (hw : ∀ i j, B.w i j ≤ A.w i j) (u : α → ℝ) :
    ∑ i, |B.lap u i| ≤ A.variation u := by
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (B.pos _ _)]
  exact mul_le_mul_of_nonneg_right (hw i j) (abs_nonneg _)

theorem degree_control (hdeg : ∀ i, A.degree i ≤ 1) (y : α → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∑ i, ∑ j, A.w i j * (y i + y j) ≤ 2 * ∑ i, y i := by
  have h : ∑ i, ∑ j, A.w i j * y i ≤ ∑ i, y i := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_of_le_one_left (hy i) (hdeg i)
  have h' : ∑ i, ∑ j, A.w i j * y j ≤ ∑ i, y i := by
    rw [sum_comm]
    simpa only [A.sym] using h
  simp only [mul_add,sum_add_distrib]
  linarith

theorem variation_energy (u y : α → ℝ) {γ : ℝ}
    (hy : ∀ i, 0 < y i) (hd : ∀ i j, y i-y j = γ*(u i-u j)) (p : ℝ) :
    γ*(2*p*A.variation u) ≤ p^2 * (∑ i, ∑ j, A.w i j * (y i + y j)) +
       γ*(2 * ∑ i, Real.log (y i) * A.lap u i) := by
  rw [← A.green_identity u (fun i => Real.log (y i))]
  simp only [variation,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith [mul_le_mul_of_nonneg_left
    (young_log (hy i) (hy j) (hd i j) p) (A.pos i j)]

theorem variation_scalar {n τ D s E : ℝ} (hn : 0 < n) (ht : 0 < τ)
    (hs : s ≤ 4*n) (h : ∀ p, (n*τ)*(2*p*D) ≤ p^2*s + n*τ*(2*E)) :
    τ*D^2 ≤ 8*E := by
  let p := τ*D/4
  apply le_of_mul_le_mul_left _ (show 0 < n*τ from mul_pos hn ht)
  have x := h p
  have y := mul_le_mul_of_nonneg_left hs (sq_nonneg p)
  unfold p at x y
  nlinarith

theorem column_flow (hdeg : ∀ j, A.degree j ≤ 1)
    {τ : ℝ} (ht : 0 < τ) {i : α} {u : α → ℝ} (h : A.Column τ i u) :
    τ*(A.variation u)^2 ≤ 8*Real.log (Fintype.card α + 1) := by
  let n : ℝ := Fintype.card α
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  let y := fun j => 1+n*τ*u j
  have htotal := A.column_total h
  have hp := A.column_nn ht h
  have hy1 : ∀ j, 1 ≤ y j := fun j => le_add_of_nonneg_right
    (mul_nonneg (mul_pos hn ht).le (hp j))
  have hy : ∀ j, 0 < y j := fun j => lt_of_lt_of_le zero_lt_one (hy1 j)
  have hd : ∀ j k, y j-y k=n*τ*(u j-u k) := by intros; unfold y; ring
  have hu : ∑ j, y j = 2*n := by
    simp only [y, sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum]
    rw [← mul_sum] at htotal
    change n+n*τ*(∑ j, u j) = 2*n
    rw [mul_assoc,htotal,mul_one]; ring
  have he : ∑ j, Real.log (y j) * A.lap u j ≤ Real.log (n+1) := by
    have hv := A.eval_column h (fun j => Real.log (y j))
    have hs : 0 ≤ ∑ j, Real.log (y j) * (τ*u j) := sum_nonneg
      (fun j _ => mul_nonneg (Real.log_nonneg (hy1 _)) (mul_nonneg ht.le (hp j)))
    have hi : τ*u i ≤ 1 := (single_le_sum (f:=fun j => τ*u j)
      (fun j _ => mul_nonneg ht.le (hp j)) (mem_univ i)).trans_eq htotal
    have hc : y i ≤ n+1 := by unfold y; nlinarith
    linarith [Real.log_le_log (hy i) hc]
  have hb := A.degree_control hdeg y (fun j => (hy j).le)
  rw [hu] at hb
  refine variation_scalar hn ht (hb.trans (by linarith)) ?_
  intro p
  exact (A.variation_energy u y hy hd p).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by norm_num)) (mul_pos hn ht).le))

theorem column_row (B : Network α) (hw : ∀ i j, B.w i j ≤ A.w i j)
    (hdeg : ∀ j, A.degree j ≤ 1)
    {τ : ℝ} (ht : 0 < τ) {i : α} {u : α → ℝ} (h : A.Column τ i u) :
    τ*(∑ j, |B.lap u j|)^2 ≤ 8*Real.log (Fintype.card α + 1) :=
  (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (A.row_le B hw u) 2)
    ht.le).trans (A.column_flow hdeg ht h)

end BatchMI.Smooth.Network

#print axioms BatchMI.Smooth.Network.column_entry
#print axioms BatchMI.Smooth.Network.column_row

