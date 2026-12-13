import Mean

/-! # Choosing a common threshold by finite interval subdivision

We use only finite sums. On every segment between breakpoints the cost
is bounded by the slope of a piecewise linear function. Subdividing
and choosing the cheaper subsegment gives the same bound globally.
-/
noncomputable section
namespace BatchMI.Smooth.Threshold
open Finset BatchMI.Finite
open scoped Classical

theorem secant (s : Finset ℝ) (G F : ℝ → ℝ)
    (local_bound : ∀ a b : ℝ, a < b →
      (∀ x ∈ s, x ≤ a ∨ b ≤ x) → (b-a)*G ((a+b)/2) ≤ F b - F a)
    {a b : ℝ} (h : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ s ∧ (b-a)*G t ≤ F b - F a := by
  suffices ∀ (u : Finset ℝ) (l r : ℝ), l < r →
      (∀ x ∈ s, x ∈ u ∨ x ≤ l ∨ r ≤ x) →
      ∃ t : ℝ, l < t ∧ t < r ∧ t ∉ s ∧ (r-l)*G t ≤ F r - F l from
    this s a b h (fun _ hx => Or.inl hx)
  intro u
  induction u using Finset.induction_on with
  | empty =>
      intro l r hl hu
      simp only [notMem_empty,false_or] at hu
      refine ⟨(l+r)/2,by linarith,by linarith,?_,local_bound _ _ hl hu⟩
      intro he
      rcases hu _ he with he|he <;> linarith
  | @insert x u _ ih =>
      intro l r hl hu
      simp only [mem_insert] at hu
      by_cases hi : x ≤ l ∨ r ≤ x
      · apply ih _ _ hl
        intro z hz
        rcases hu _ hz with (rfl|he)|he
        · exact .inr hi
        · exact .inl he
        exact .inr he
      push Not at hi
      obtain ⟨t,ht₁,ht₂,ht₃,ht₄⟩ := ih l x hi.1 (by
        intro z hz
        rcases hu _ hz with (rfl|he)|he
        · exact .inr (.inr le_rfl)
        · exact .inl he
        exact .inr (he.imp id (hi.2.le.trans ·)))
      obtain ⟨w,hw₁,hw₂,hw₃,hw₄⟩ := ih x r hi.2 (by
        intro z hz
        rcases hu _ hz with (rfl|he)|he
        · exact .inr (.inl le_rfl)
        · exact .inl he
        exact .inr (he.imp (·.trans hi.1.le) id))
      rcases le_total (G t) (G w) with hw|hw
      · refine ⟨t,ht₁,ht₂.trans hi.2,ht₃,?_⟩
        linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hi.2.le)]
      refine ⟨w,hi.1.trans hw₁,hw₂,hw₃,?_⟩
      linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hi.1.le)]

def clip (p q x : ℝ) : ℝ := max (min p q) (min (max p q) x)

theorem clip_height (p q a b : ℝ) :
    clip p q b - clip p q a ≤ |p - q| := by
  have hl : min p q ≤ clip p q a := le_max_left _ _
  have hu : clip p q b ≤ max p q :=
    max_le (min_le_max) (min_le_left _ _)
  rw [← max_sub_min_eq_abs,max_comm q p,min_comm q p]
  exact sub_le_sub hu hl

theorem clip_slope (p q a b : ℝ) (h : a < b)
    (hp : p ≤ a ∨ b ≤ p) (hq : q ≤ a ∨ b ≤ q) :
    (b-a) * |flag ((a+b)/2 < p) - flag ((a+b)/2 < q)| ≤ clip p q b - clip p q a := by
  have hm : clip p q a ≤ clip p q b :=
    max_le_max le_rfl (min_le_min le_rfl h.le)
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · rw [flag_no (by linarith),flag_no (by linarith),sub_self,abs_zero,mul_zero]
    exact sub_nonneg.mpr hm
  · rw [flag_no (by linarith),flag_yes (by linarith)]
    simp [clip,min_eq_left (show p ≤ q by linarith),max_eq_right (show p ≤ q by linarith),
      min_eq_right hq,min_eq_right (show a ≤ q by linarith),max_eq_right hp,
      max_eq_right (show p ≤ b by linarith)]
  · rw [flag_yes (by linarith),flag_no (by linarith)]
    simp [clip,min_eq_right (show q ≤ p by linarith),max_eq_left (show q ≤ p by linarith),
      min_eq_right hp,min_eq_right (show a ≤ p by linarith),max_eq_right hq,
      max_eq_right (show q ≤ b by linarith)]
  rw [flag_yes (by linarith),flag_yes (by linarith),sub_self,abs_zero,mul_zero]
  exact sub_nonneg.mpr hm


variable {α : Type*} [Fintype α]
theorem choose_point (p q : α → ℝ) :
    ∃ t : ℝ, 1/4 < t ∧ t < 3/4 ∧ (∀ i, t ≠ p i) ∧ (∀ i, t ≠ q i) ∧
     (∑ i, |flag (t < p i) - flag (t < q i)|) ≤ 2 * ∑ i, |p i - q i| := by
  let u := univ.image p ∪ univ.image q
  let G := fun (t : ℝ) => ∑ i, |flag (t < p i) - flag (t < q i)|
  let F := fun (t : ℝ) => ∑ i, clip (p i) (q i) t
  have hp (i) : p i ∈ u := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hq (i) : q i ∈ u := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hh (a b : ℝ) (h : a < b) (hs : ∀ x ∈ u, x ≤ a ∨ b ≤ x) :
      (b-a)*G ((a+b)/2) ≤ F b - F a := by
    unfold G F
    rw [mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i _ => clip_slope _ _ _ _ h (hs _ (hp i)) (hs _ (hq i))
  obtain ⟨t,ht₁,ht₂,hu,ht⟩ := secant u G F hh (show 1/4 < (3:ℝ)/4 by norm_num)
  refine ⟨t,ht₁,ht₂,fun i he => hu (he.symm ▸ hp i),fun i he => hu (he.symm ▸ hq i),?_⟩
  have hh' : F (3/4) - F (1/4) ≤ ∑ i, |p i - q i| := by
    unfold F
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => clip_height _ _ _ _
  change G t ≤ _
  linarith

end BatchMI.Smooth.Threshold
#print axioms BatchMI.Smooth.Threshold.choose_point

