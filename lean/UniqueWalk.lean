import Walk

/-! # Alternating paths of cost below one eighth are simple and unique -/
noncomputable section
namespace BatchMI.Smooth.Frame
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (E : Frame α)

theorem cheap_test {s : Bool} {i j : α} {l : List α}
    (h : E.cheap s i l j) {f : α → ℝ} (hj : f j = 0) {k : ℝ}
    (hk : 0 < k) (hn : ∑ x, f x ^ 2 = k) (hlen : (l.length:ℝ) ≤ k) :
    (E.project s i f-E.project s j f + offset s f l)^2 < (k+1)*(1/8*k) := by
  apply (E.walk_bound s i l j f hj).trans_lt
  rw [hn]
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h hk) (by positivity))
    (mul_le_mul_of_nonneg_right (add_le_add hlen le_rfl) (by positivity))

theorem no_cycle {s : Bool} {i : α} {l : List α}
    (hl : l.Nodup) (hi : i ∉ l) (h : E.cheap s i l i) : False := by
  by_cases hz : l.length = 0
  · have : l=[] := List.length_eq_zero_iff.mp hz
    norm_num [this,cheap,bill,fare] at h
  have hk : 1 ≤ (l.length : ℝ) := by exact_mod_cast (show 1 ≤ l.length by omega)
  have ht := E.cheap_test h (test_out s hi) (by linarith) (test_mass s hl) le_rfl
  rw [sub_self,zero_add,test_offset s hl] at ht
  nlinarith

theorem simple {s : Bool} {i j : α} {l : List α} (h : E.cheap s i l j) :
    l.Nodup ∧ i ∉ l ∧ j ∉ l ∧ i ≠ j := by
  induction l generalizing s i with
  | nil =>
    refine ⟨by simp,by simp,by simp,fun he => ?_⟩
    subst j
    exact E.no_cycle (by simp) (by simp) h
  | cons x l ih =>
    obtain ⟨hl,hx,hj,hn⟩ := ih (E.skip h)
    have hd : (x::l).Nodup := List.nodup_cons.mpr ⟨hx,hl⟩
    have hi : i ∉ x::l := by
      intro hin
      obtain ⟨p,q,he⟩ := List.mem_iff_append.mp hin
      rw [he] at hd h
      have hh := List.nodup_append.mp hd
      apply E.no_cycle hh.1 _ (E.take_prefix h)
      exact fun hm => hh.2.2 i hm i (by simp) rfl
    refine ⟨hd,hi,by simp [hj,hn.symm],fun he => ?_⟩
    subst j
    exact E.no_cycle hd hi h

theorem disjoint_case {s : Bool} {i j : α} {l r : List α}
    (hl : E.cheap s i l j) (hr : E.cheap s i r j)
    (hd : ∀ x ∈ r, x ∉ l) (hlen : r.length ≤ l.length) : l=[] := by
  by_contra h0
  obtain ⟨hn,_,hj,_⟩ := E.simple hl
  have hh : 1 ≤ (l.length:ℝ) := by
    have ht : 0 < l.length := List.length_pos_iff.mpr h0
    exact_mod_cast ht
  have hk : 0 < (l.length:ℝ) := by linarith
  have ha := E.cheap_test hl (test_out s hj) hk (test_mass s hn) le_rfl
  have hb := E.cheap_test hr (test_out s hj) hk (test_mass s hn) (by exact_mod_cast hlen)
  rw [test_offset s hn] at ha
  rw [offset_zero s _ r (fun x hx => test_out s (hd x hx)),add_zero] at hb
  nlinarith only [ha,hb,show (l.length:ℝ) ≤ (l.length:ℝ)^2 by nlinarith,
    sq_nonneg (2*(E.project s i (test s l)-E.project s j (test s l)) + (l.length:ℝ))]

omit [Fintype α] in
theorem front (p q : List α) (x j : α) :
    (p++x::q).headD j = p.headD x := by cases p <;> rfl

theorem first_unique {s : Bool} {i j : α} {l r : List α}
    (hl : E.cheap s i l j) (hr : E.cheap s i r j) :
    l.headD j = r.headD j := by
  by_cases hd : ∃ x ∈ r, x ∈ l
  · obtain ⟨x,hxr,hxl⟩ := hd
    obtain ⟨a,b,ha⟩ := List.mem_iff_append.mp hxl
    obtain ⟨u,v,hu⟩ := List.mem_iff_append.mp hxr
    have hs : a.length < l.length := by rw [ha]; simp
    have hl' : E.cheap s i (a++x::b) j := ha ▸ hl
    have hr' : E.cheap s i (u++x::v) j := hu ▸ hr
    have he := first_unique (E.take_prefix hl') (E.take_prefix hr')
    rw [ha,hu,front,front,he]
  push Not at hd
  rcases le_total r.length l.length with h|h
  · have he := E.disjoint_case hl hr hd h
    have he' : r=[] := by simpa [he] using h
    rw [he,he']
  have he := E.disjoint_case hr hl (fun x hx hy => hd x hy hx) h
  have he' : l=[] := by simpa [he] using h
  rw [he,he']
termination_by l.length

theorem unique {s : Bool} {i j : α} {l r : List α}
    (hl : E.cheap s i l j) (hr : E.cheap s i r j) : l=r := by
  induction l generalizing i s r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r =>
      have he : j = y := E.first_unique hl hr
      exact False.elim ((E.simple (E.skip hr)).2.2.2 he.symm)
  | cons x l ih =>
    cases r with
    | nil =>
      have he : x = j := E.first_unique hl hr
      exact False.elim ((E.simple (E.skip hl)).2.2.2 he)
    | cons y r =>
      have he : x = y := E.first_unique hl hr
      subst y
      rw [ih (E.skip hl) (E.skip hr)]

end BatchMI.Smooth.Frame
#print axioms BatchMI.Smooth.Frame.simple
#print axioms BatchMI.Smooth.Frame.unique

