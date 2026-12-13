import TailScores

/-!
# Stability of the rounding scores

When all nominal scores move by at most r, a label which disappears
must fail the test in which it alone is lowered by 2r. For the extreme
atoms we pay the probability that any score was changed.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores
open scoped Classical

theorem Bits.dist_event {S : Type*} [Fintype S] {P Q E : S → Prop}
    (h : ∀ o, ¬ E o → (P o ↔ Q o)) : Bits.dist P Q ≤ pr E := by
  apply avg_mono
  intro o
  by_cases he : E o
  · rw [flag_yes he]
    exact abs_sub_le_iff.mpr ⟨by linarith [flag_nonneg (Q o),flag_le (P o)],
      by linarith [flag_nonneg (P o),flag_le (Q o)]⟩
  simp [h o he,he]

variable {α : Type*} [Fintype α] [LinearOrder α] (M : Rank α) {r : ℝ}

theorem lost_if_removed {x y : α → ℝ} (h : ∀ i, |x i-y i| ≤ r)
    {i : α} (hi : i ∈ chosen M x) (hn : i ∉ chosen M y) :
    i ∈ lost M x (2*r) := by
  refine (lost_iff _ _ _ _).mpr ⟨hi,fun he => hn (mem_greedy.mpr ?_)⟩
  apply M.diminishing _ (mem_greedy.mp he)
  intro j hj
  have hji : j ≠ i := by intro hh; subst j; simp at hj
  rw [higher] at hj ⊢
  simp only [Scores.lower,mem_singleton,hji,flag_no,not_false_eq_true,
    flag_yes,mul_one,mul_zero,sub_zero]
  rcases hj with hj|⟨hj,hij⟩
  · exact Or.inl (by linarith [abs_le.mp (h j),abs_le.mp (h i)])
  rcases lt_or_eq_of_le (show x i - 2*r ≤ x j by linarith [abs_le.mp (h j),abs_le.mp (h i)])
    with ht|ht
  · exact Or.inl ht
  exact Or.inr ⟨ht.symm,hij⟩

namespace Logistic
variable {N L : ℕ} {δ : ℝ}

theorem movement_close (hd : 0 < δ) (hr : 0 ≤ r) {x y : α → ℝ}
    (h : ∀ i, |x i-y i| ≤ r) (N : ℕ) (i : α) :
    Bits.dist (event M (scores N δ x) i) (event M (scores N δ y) i) ≤
      4 * (r/δ) + 4*mesh N := by
  let E (u : α → ℝ) (o : α → Draw N) := i ∈ lost M (u + disturb N δ o) (2*r)
  have he (u) : pr (E u) ≤ 2*r/δ + 2*mesh N := by
    have hh := hazard_bound M u _ hd (mul_nonneg (by norm_num) (mesh_pos N).le)
      (grid_spread N hd) (2*r) (by positivity) i
    rw [Law.uniform_prob] at hh
    exact hh
  apply le_trans _ ((pr_or (E x) (E y)).trans ((add_le_add (he x) (he y)).trans_eq (by ring)))
  apply Bits.dist_event
  intro o ho
  have hh (j : α) : |(x+disturb N δ o) j - (y+disturb N δ o) j| ≤ r := by
    simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using h j
  constructor
  · intro hx
    by_contra hy
    exact ho (.inl (lost_if_removed M hh hx hy))
  intro hy
  by_contra hx
  exact ho (.inr (lost_if_removed M (x:=y+disturb N δ o) (y:=x+disturb N δ o)
    (fun j => by rw [abs_sub_comm]; exact hh j) hy hx))

theorem movement_tail (h : FineTail N L) (δ : ℝ) (c : α → ℝ) (i : α) :
    Bits.dist (event M (capped N L δ c) i) (event M (scores N δ c) i) ≤
      Fintype.card α * (4*Real.exp (-(L:ℝ))) := by
  let E (j : α) (o : α → Draw N) := (L:ℝ) < |noise (o j)|
  have he (j : α) : pr (E j) ≤ 4*Real.exp (-(L:ℝ)) := by
    rw [show E j = _ from rfl,pr_eval j (fun v : Draw N => (L:ℝ) < |noise v|)]
    exact tail_abs h
  apply le_trans _ (pr_exists (P:=E) he)
  apply Bits.dist_event
  intro o ho
  have hsame : independent_noise (capped N L δ c) o = independent_noise (scores N δ c) o := by
    ext j
    exact core_score c j (le_of_not_gt fun hn => ho ⟨j,hn⟩)
  rw [event,event,hsame]

theorem capped_movement (h : FineTail N L) (hd : 0 < δ) (hr : 0 ≤ r)
    (hn : Fintype.card α * r ≤ δ)
    (ht : (Fintype.card α:ℝ)*((Fintype.card α:ℝ)+1)*Real.exp (-(L:ℝ)) ≤ 1)
    {x c : α → ℝ} (hc : ∀ i, |c i-x i| ≤ r) :
    (Side.mk M (capped N L δ c)).movement (scores N δ x) ≤ 8 := by
  let n : ℝ := Fintype.card α
  have hh (i : α) : moved_cost M (scores N δ x) (capped N L δ c) i ≤
      n*(4*Real.exp (-(L:ℝ))) + (4*(r/δ)+4*mesh N) :=
    (Bits.triangle _ (event M (scores N δ c) i) _).trans
      (add_le_add (movement_tail M h δ c i) (movement_close M hd hr hc N i))
  apply (sum_le_sum (s:=univ) (fun i _ => hh i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hs : n*(r/δ) ≤ 1 := by rw [← mul_div_assoc,div_le_one hd]; exact hn
  have hm : mesh N ≤ Real.exp (-(L:ℝ)) := by
    unfold FineTail at h
    linarith [Real.exp_pos (-(L:ℝ))]
  dsimp [n] at *
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (Fintype.card α) : 0 ≤ (Fintype.card α:ℝ))]

end Logistic
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Logistic.capped_movement
