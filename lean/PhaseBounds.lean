import Schedule

/-!
# Final accuracy and pass cost at any noise level

Divide the credit bound by the square of the noise scale. The initial
credit has the same factor, so the number of passes can be bounded
uniformly over all stages.
-/
noncomputable section
namespace BatchMI.Smooth.Schedule
open Finset Split Stage
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (P : Schedule) (w a : α → ℝ)
variable (i : ℕ) (m : Contest α) (hf : P.Fits (Fintype.card α))
variable (hm : Shared m) (hw : Cube w) (hi : i ≤ P.J) (ha : P.Close w m a i)
variable {N : ℕ}

include hf hm hw hi ha in
theorem next_close (x : Rows α P.T P.M N)
    (hv : (P.phase w a i).valid m P.k P.L P.ε x) :
    P.Close w m ((P.phase w a i).result m x) (i+1) := by
  let E := P.phase w a i
  let z := varianceBound (Fintype.card α) P.ε
  have hz : 0 ≤ z := by unfold z varianceBound; positivity
  have hh := (E.run_bounds m P.k P.L P.ε E.start E.a x hv).1
  have hu := P.warm w a i m hf hm hw hi ha
  have hp : E.pot m E.start ≤ 20*((P.J:ℝ)+1)*Fintype.card α := by
    apply hu.trans
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (scale_pos _).le (scale_small _))
  have hs : 0 ≤ (1-P.t/2)^P.T :=
    pow_nonneg (by linarith [P.t_small]) _
  have hfinal : E.pot m (E.run m E.start x) ≤ P.t^2/2*P.ρ^2 := by
    apply hh.trans
    apply le_trans _ hf.accuracy
    exact add_le_add (mul_le_mul_of_nonneg_left hp hs)
      (mul_le_of_le_one_left (div_nonneg (mul_nonneg (by norm_num) hz) (sq_nonneg P.t))
        (sub_le_self _ hs))
  intro j
  apply (abs_sub_le _ (E.target m j) _).trans
  apply (add_le_add (E.close_of_potential m _ hf.price hfinal j)
    (P.target_close w a i m ha j)).trans_eq
  unfold error
  push_cast
  ring

include hf hm hw hi ha in
theorem scaled_credit :
    let E := P.phase w a i
    let z := varianceBound (Fintype.card α) P.ε
    E.coeff * (E.credit m E.start E.a + P.T*(3*((2/P.t)*z))) ≤
      8192*((P.J:ℝ)+1)*P.h*(P.k:ℝ)^2 := by
  intro E z
  let n : ℝ := Fintype.card α
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd := scale_pos i
  have hu : E.pot m E.start ≤ 20*((P.J:ℝ)+1)*n*(scale i)^2 :=
    P.warm w a i m hf hm hw hi ha
  have he : P.T*(2/P.t)*P.ε^2 ≤ (scale i)^2 :=
    hf.work.trans (pow_le_pow_left₀ (scale_pos _).le (scale_le hi) _)
  have hc : E.credit m E.start E.a + P.T*(3*((2/P.t)*z)) ≤
      64*((P.J:ℝ)+1)*n*(scale i)^2 := by
    rw [E.credit_start]
    change 3*E.pot m E.start + P.T*(3*((2/P.t)*(n*P.ε^2))) ≤ _
    linarith only [hu,mul_le_mul_of_nonneg_left he hn,mul_nonneg hn (sq_nonneg (scale i)),
      mul_nonneg (Nat.cast_nonneg P.J) (mul_nonneg hn (sq_nonneg (scale i)))]
  apply (mul_le_mul_of_nonneg_left hc E.coeff_nn).trans
  have ham : n^2 ≤ (P.h:ℝ)*P.k^2 := by unfold n; exact_mod_cast hf.amortize
  calc
    _ = 8192*((P.J:ℝ)+1)*n^2 := by
      change 128*n/(scale i)^2 * _ = _
      field_simp
      ring
    _ ≤ _ := by rw [mul_assoc _ (P.h:ℝ)]; exact mul_le_mul_of_nonneg_left ham (by positivity)

include hf hm hw hi ha in
theorem phase_time (x : Rows α P.T P.M N)
    (hv : (P.phase w a i).valid m P.k P.L P.ε x) :
    (P.phase w a i).time m P.k x ≤ P.perStage (Fintype.card α) := by
  let E := P.phase w a i
  have hh := (E.run_bounds m P.k P.L P.ε E.start E.a x hv).2
  have hu := hh.trans (add_le_add le_rfl (P.scaled_credit w a i m hf hm hw hi ha))
  apply Nat.add_le_add_left
  have hk : 0 < (P.k:ℝ) := by exact_mod_cast hf.pass
  have ht : (E.effort m P.k E.start E.a x:ℝ) ≤
      P.T*(82+2*(P.L:ℝ)^2) + 8192*((P.J:ℝ)+1)*P.h := by
    apply le_of_mul_le_mul_left _ (pow_pos hk 2)
    apply hu.trans_eq
    unfold base
    ring
  exact_mod_cast ht

end BatchMI.Smooth.Schedule
#print axioms BatchMI.Smooth.Schedule.next_close
#print axioms BatchMI.Smooth.Schedule.phase_time
