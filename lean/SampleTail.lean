import Resample
import Mathlib.Analysis.Complex.Exponential

/-! # A finite exponential tail bound for training data

The samples are independent and uniform on any nonempty finite type.
We use the quadratic bound on exp over [-1,1].
-/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]

theorem exp_average {X : Ω → ℝ} {r : ℝ} (h : avg X = 0)
    (hr : r ≤ 1) (hu : ∀ o, |X o| ≤ r) :
    avg (fun o => Real.exp (X o)) ≤ Real.exp (r^2) := by
  have hh (o) : Real.exp (X o) ≤ 1 + X o + r^2 := by
    have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((hu o).trans hr))).2
    have hs : (X o)^2 ≤ r^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu o) _
    linarith
  have hn := avg_mono hh
  rw [avg_add,avg_add,h,avg_const,avg_const] at hn
  linarith [Real.add_one_le_exp (r^2)]

def empirical (X : Ω → ℝ) (x : I → Ω) := avg fun i => X (x i)

variable [DecidableEq I]

theorem tail_plus (X : Ω → ℝ) (h : avg X = 0) (hu : ∀ o, |X o| ≤ 1) {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    pr (fun x : I → Ω => ε < empirical X x) ≤ Real.exp (-Fintype.card I * ε^2 / 4) := by
  let t := ε/2
  have ht : 0 ≤ t := by unfold t; linarith
  let Y := fun o => Real.exp (t * X o)
  have hy : avg Y ≤ Real.exp (t^2) := by
    apply exp_average
    · rw [avg_mul,h,mul_zero]
    · unfold t; linarith
    intro o
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (hu _)
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [show -↑(Fintype.card I)*ε^2/4 = (Fintype.card I:ℝ)*t^2 - t * (Fintype.card I*ε)
    by unfold t; ring,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ avg (fun x : I → Ω => ∏ i, Y (x i)) := by
      unfold pr; rw [← avg_mul']
      apply avg_mono
      intro x
      by_cases he'' : ε < empirical X x
      · rw [flag_yes he'',one_mul]
        unfold Y
        rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
        apply mul_le_mul_of_nonneg_left _ ht
        rw [mul_comm]
        exact ((lt_div_iff₀ hn).mp he'').le
      rw [flag_no he'',zero_mul]
      exact prod_nonneg fun _ _ => (Real.exp_pos _).le
    _ ≤ _ := by
      rw [avg_prod_pi (fun (_ : I) => Y),prod_const,card_univ,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (avg_nonneg fun _ => (Real.exp_pos _).le) hy _

theorem sample_tail (X : Ω → ℝ) (h : ∀ o, 0 ≤ X o ∧ X o ≤ 1) {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    pr (fun x : I → Ω => ε < |empirical X x - avg X|) ≤
      2*Real.exp (-Fintype.card I * ε^2 / 4) := by
  have hl := avg_nonneg (f:=X) fun o => (h o).1
  have hu := avg_le (f:=X) fun o => (h o).2
  have hx (o) : |X o-avg X| ≤ 1 := by
    obtain ⟨hl',hu'⟩ := h o
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := tail_plus (I:=I) (fun o => X o-avg X)
    (by rw [avg_sub,avg_const,sub_self]) hx he he'
  have hm := tail_plus (I:=I) (fun o => avg X-X o)
    (by rw [avg_sub,avg_const,sub_self]) (fun o => by rw [abs_sub_comm]; exact hx o) he he'
  rw [two_mul]
  apply le_trans _ (add_le_add hp hm)
  apply pr_split
  intro x hx'
  simp only [empirical,avg_sub,avg_const] at hx' ⊢
  rcases lt_abs.mp hx' with hh|hh
  · exact Or.inl hh
  exact Or.inr (by linarith)

theorem sample_all {J : Type*} [Fintype J] (X : J → Ω → ℝ)
    (h : ∀ j o, 0 ≤ X j o ∧ X j o ≤ 1) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) :
    pr (fun x : I → Ω => ¬ ∀ j, |empirical (X j) x - avg (X j)| ≤ ε) ≤
    Fintype.card J * (2 * Real.exp (-Fintype.card I * ε^2/4)) := by
  simp only [not_forall,not_le]
  exact pr_exists (fun j => sample_tail (X j) (h j) he he')

end BatchMI.Finite
#print axioms BatchMI.Finite.sample_tail
#print axioms BatchMI.Finite.sample_all

