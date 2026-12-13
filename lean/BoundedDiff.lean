import TailMovement

/-!
# A finite bounded differences inequality

Average out one coordinate at a time. The exponential moment of
each mean-zero increment costs at most exp((2λ)²). All spaces here
are products of finite uniform spaces.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Real Logistic
open scoped Classical

namespace Exposure

variable {α S : Type*} [Fintype α] [DecidableEq α] [Fintype S] [Nonempty S]

def SmoothOn (F : (α → S) → ℝ) (s : Finset α) : Prop :=
  ∀ i (x y : α → S), (∀ j, j ≠ i → x j = y j) →
    |F x - F y| ≤ 2 ∧ (i ∉ s → F x = F y)

omit [Fintype S] [Nonempty S] in
theorem SmoothOn.empty {F : (α → S) → ℝ} (h : SmoothOn F ∅) (x y : α → S) : F x = F y := by
  have hh (s : Finset α) : F (Product.patch s x y) = F x := by
    induction s using Finset.induction_on with
    | empty => rw [show Product.patch ∅ x y = x by ext; simp [Product.patch]]
    | @insert i s _ ih =>
      refine Eq.trans ?_ ih
      apply (h i _ _ ?_).2 (notMem_empty _)
      intro j hj
      simp [Product.patch,hj]
  simpa only [show Product.patch univ x y = y by ext; simp [Product.patch]] using (hh univ).symm

def blur (F : (α → S) → ℝ) (i : α) (x : α → S) :=
  avg fun a => F (Function.update x i a)

omit [Fintype α] in
theorem SmoothOn.erase {F : (α → S) → ℝ} {i : α} {s : Finset α}
    (h : SmoothOn F (insert i s)) : SmoothOn (blur F i) s := by
  intro j x y he
  have hz (a : S) (l : α) (hl : l ≠ j) :
      Function.update x i a l = Function.update y i a l := by
    by_cases hh : l=i
    · subst l; simp
    simp [hh,he l hl]
  have hh (a : S) := h j _ _ (hz a)
  constructor
  · rw [blur,blur,← avg_sub]
    exact avg_abs_bound fun a => (hh a).1
  intro hj
  apply avg_congr
  intro a
  by_cases hji : j = i
  · subst j
    congr 1
    ext l
    by_cases hl : l=i
    · subst l; simp
    simp [hl,he l hl]
  exact (hh a).2 (by simp [hji,hj])

theorem mgf (s : Finset α) (F : (α → S) → ℝ)
    (h : SmoothOn F s) {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) :
    avg (fun x => exp (t * (F x - avg F))) ≤ exp (s.card * (2*t)^2) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have hz (x) : F x = avg F := by
      have he : avg F = avg (fun _ : α → S => F x) := avg_congr fun y => h.empty y x
      simpa only [avg_const] using he.symm
    simp [hz]
  | @insert i s hi ih =>
    let G := blur F i
    have he : avg F = avg G := expose i F
    have hy (x : α → S) :
        avg (fun a => exp (t*(F (Function.update x i a)-avg F))) ≤
        exp ((2*t)^2) * exp (t*(G x-avg G)) := by
      let U (a : S) := F (Function.update x i a)
      have h₁ : avg (fun a => t*(U a-G x)) = 0 := by
        rw [avg_mul,avg_sub,avg_const,show avg U = G x from rfl,sub_self,mul_zero]
      have h₂ (a : S) : |t*(U a-G x)| ≤ 2*t := by
        rw [abs_mul,abs_of_nonneg ht,mul_comm]
        apply mul_le_mul_of_nonneg_right _ ht
        change |U a-avg U| ≤ 2
        rw [← avg_const (A:=S) (U a),← avg_sub]
        apply avg_abs_bound
        intro b
        exact (h i _ _ (fun j hj => by simp [hj])).1
      apply le_trans _ (mul_le_mul_of_nonneg_right (exp_average h₁ ht' h₂) (exp_pos _).le)
      rw [← avg_mul']
      apply avg_mono
      intro a
      rw [← exp_add,he,exp_le_exp]
      unfold U
      exact le_of_eq (by ring)
    have hf := avg_mono hy
    rw [← expose i (fun x => exp (t*(F x-avg F))),avg_mul] at hf
    rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm,exp_add]
    exact hf.trans (mul_le_mul_of_nonneg_left (ih G h.erase) (exp_pos _).le)

theorem tail (F : (α → S) → ℝ)
    (h : ∀ i (x y : α → S), (∀ j, j ≠ i → x j = y j) → |F x-F y| ≤ 2)
    {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α ≤ k^2) (L : ℕ) :
    pr (fun x => avg F + k*(L:ℝ) < F x) ≤ exp (1-(L:ℝ)/4) := by
  let t := 1/(4*(k:ℝ))
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hh : SmoothOn F univ := fun i x y he => ⟨h i x y he,fun hi => (hi (mem_univ i)).elim⟩
  have hn' : ((univ : Finset α).card:ℝ) ≤ (k:ℝ)^2 := by rw [card_univ]; exact_mod_cast hn
  have hu := mgf univ F hh ht.le ht'
  have hb : (k:ℝ)^2*(2*t)^2 ≤ 1 := by
    unfold t
    field_simp
    nlinarith
  rw [exp_sub,le_div_iff₀ (exp_pos _),pr,← avg_mul']
  apply le_trans _ (hu.trans (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hn' (sq_nonneg _)).trans hb)))
  apply avg_mono
  intro x
  by_cases he : avg F + k*(L:ℝ) < F x
  · rw [flag_yes he,one_mul,exp_le_exp]
    have heq : (L:ℝ)/4 = t*(k*(L:ℝ)) := by unfold t; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  rw [flag_no he,zero_mul]
  exact (exp_pos _).le

end Exposure
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Exposure.tail
