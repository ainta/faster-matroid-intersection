import Logistic

/-!
# Uniform first-order estimates for threshold events

A one-coordinate change in the greedy order gives a monotone event
(or its complement). The estimates are uniform in the background
scores and cover constant events, including loops and coloops.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset BatchMI.Finite Real
open scoped Classical

theorem segment {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (x y : ℝ) :
    ∃ z, |z-x| ≤ |y-x| ∧ f y - f x = g z * (y-x) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · obtain ⟨z,⟨hz,hz'⟩,he⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn
      (fun a _ => h a)
    refine ⟨z,?_,((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩
    rw [abs_of_pos (sub_pos.mpr hz),abs_of_pos (sub_pos.mpr hxy)]
    linarith
  · subst x; exact ⟨y,le_rfl,by ring⟩
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn
    (fun a _ => h a)
  have h' := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
  refine ⟨z,?_,by linarith⟩
  rw [abs_of_neg (sub_neg.mpr hz'),abs_of_neg (sub_neg.mpr hxy)]
  linarith

def varBit (p : ℝ) := p * (1-p)

theorem var_range {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ varBit p ∧ varBit p ≤ 1/4 :=
  ⟨mul_nonneg hp (sub_nonneg.mpr hp'),by unfold varBit; nlinarith [sq_nonneg (p-1/2)]⟩

theorem var_change {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |varBit p - varBit q| ≤ |p-q| := by
  rw [show varBit p - varBit q = (p-q)*(1-p-q) by unfold varBit; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem sigmoid_change (x y : ℝ) : |sigmoid x - sigmoid y| ≤ |x-y| := by
  obtain ⟨z,_,he⟩ := segment hasDerivAt_sigmoid y x
  rw [he,abs_mul]
  have hv := var_range (sigmoid_nonneg z) (sigmoid_le_one z)
  unfold varBit at hv
  rw [abs_of_nonneg hv.1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hv.2.trans (by norm_num))

theorem sigmoid_step (x y : ℝ) :
    |sigmoid y - sigmoid x - (y-x)*varBit (sigmoid x)| ≤ (y-x)^2 := by
  obtain ⟨z,hz,he⟩ := segment hasDerivAt_sigmoid x y
  have h := (var_change (sigmoid_nonneg z) (sigmoid_le_one z)
    (sigmoid_nonneg x) (sigmoid_le_one x)).trans ((sigmoid_change z x).trans hz)
  rw [he,show sigmoid z*(1-sigmoid z) = varBit (sigmoid z) from rfl,
    mul_comm (y-x),← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

theorem threshold {P : ℝ → Prop} (hp : Monotone P) (ht : ∃ x, P x)
    (hf : ∃ x, ¬P x) : ∃ a, (∀ x, P x → a ≤ x) ∧ ∀ x, a < x → P x := by
  obtain ⟨v,hv⟩ := hf
  let s := {x | P x}
  have hn : s.Nonempty := ht
  have hb : BddBelow s := ⟨v,fun x hx => le_of_not_gt fun h => hv (hp h.le hx)⟩
  refine ⟨sInf s,fun _ h => csInf_le hb h,?_⟩
  intro x h
  by_contra hx
  exact h.not_ge (le_csInf hn fun y hy => le_of_not_gt fun h' => hx (hp h'.le hy))

def freq (N : ℕ) (P : ℝ → Prop) (s : ℝ) := pr (fun t : Draw N => P (s + noise t))

theorem freq_close {P : ℝ → Prop} {a : ℝ} (hl : ∀ x, P x → a ≤ x)
    (hu : ∀ x, a < x → P x) (N : ℕ) (s : ℝ) :
    |freq N P s - sigmoid (s-a)| ≤ mesh N := by
  rw [freq,← pr_equiv (Fin.revPerm (n:=N+1))]
  apply cdf
  · intro t ht
    change P (s + noise t.rev)
    rw [rev_noise]
    exact hu _ (by linarith)
  intro t ht
  change P (s + noise t.rev) at ht
  rw [rev_noise] at ht
  linarith [hl _ ht]

def remBound (N : ℕ) (s : ℝ) := s^2 + (2 + |s|) * mesh N

theorem rem_nn (N : ℕ) (s : ℝ) : 0 ≤ remBound N s := by
  have := mesh_pos N
  unfold remBound
  positivity

theorem freq_step {P : ℝ → Prop} (hp : Monotone P) (N : ℕ) (s : ℝ) :
    |freq N P s - freq N P 0 - s*varBit (freq N P 0)| ≤ remBound N s := by
  by_cases ht : ∃ x, P x
  · by_cases hf : ∃ x, ¬P x
    · obtain ⟨a,hl,hu⟩ := threshold hp ht hf
      have h₁ := freq_close hl hu N s
      have h₂ := freq_close hl hu N 0
      have h₃ := sigmoid_step (0-a) (s-a)
      rw [show s-a-(0-a)=s by ring] at h₃
      have h₄ := (var_change (p:=freq N P 0) (pr_nonneg _) (pr_le _)
        (sigmoid_nonneg (0-a)) (sigmoid_le_one _)).trans h₂
      have h₅ : |s*(varBit (freq N P 0)-varBit (sigmoid (0-a)))| ≤ |s| * mesh N := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
      rw [abs_le] at h₁ h₂ h₃ h₅
      unfold remBound
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    push Not at hf
    simpa only [freq,pr,flag_yes (hf _),avg_const,varBit,sub_self,mul_zero,
      abs_zero] using rem_nn N s
  push Not at ht
  simpa only [freq,pr,flag_no (ht _),avg_const,varBit,sub_self,zero_mul,mul_zero,
    abs_zero] using rem_nn N s

theorem freq_step_rev {P : ℝ → Prop} (hp : Antitone P) (N : ℕ) (s : ℝ) :
    |freq N P s - freq N P 0 + s*varBit (freq N P 0)| ≤ remBound N s := by
  have h := freq_step (P:=fun z => ¬P z) (fun _ _ h => mt (hp h)) N s
  have e (u : ℝ) : freq N (fun z => ¬P z) u = 1 - freq N P u :=
    pr_not (fun t : Draw N => P (u + noise t))
  rw [e,e,← abs_neg] at h
  convert h using 2
  unfold varBit
  ring

theorem interval_mass (N : ℕ) (a b : ℝ) (hab : a ≤ b) :
    pr (fun i : Draw N => a ≤ noise i ∧ noise i ≤ b) ≤ b-a + 2*mesh N := by
  have hu := upper N b
  have hl := lower N a
  have h := (abs_le.mp (sigmoid_change b a)).2
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have he : pr (fun i : Draw N => a ≤ noise i ∧ noise i ≤ b) =
      pr (fun i : Draw N => noise i ≤ b) - pr (fun i : Draw N => noise i < a) := by
    rw [pr,pr,pr,← avg_sub]
    apply avg_congr
    intro i
    rcases lt_or_ge (noise i) a with hi|hi
    · simp [hi,hi.not_ge,hi.le.trans hab]
    by_cases hj : noise i ≤ b <;> simp [hi,hi.not_gt,hj]
  linarith

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.freq_step
#print axioms BatchMI.Smooth.Logistic.interval_mass
