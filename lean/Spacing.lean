import Dials

/-! A finite-grid bound on the number of successive small groups. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

theorem smooth_step {z x y : ℝ} (hz : 0 ≤ z) (hu : z ≤ 8/9)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 - 2 * affinity (z*y^2) (z*x^2) ≤ 37 * (y-x)^2 := by
  have hy' : 0 ≤ y := le_trans hx hxy
  have hzz : z ≤ 1 := by linarith
  have scale (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ 1) : z*w^2 ≤ 8/9 :=
    (mul_le_of_le_one_right hz (show w^2 ≤ 1 by nlinarith)).trans hu
  have h1 := scale y hy' hy
  have h2 := scale x hx (hxy.trans hy)
  have hdiff : z*y^2 - z*x^2 ≤ 2*(y-x) := by
    calc
      _ = z*(y+x)*(y-x) := by ring
      _ ≤ 2*(y-x) := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (by linarith) hzz).trans (by linarith)) (by linarith)
  let u := Real.sqrt (1-z*x^2)
  let v := Real.sqrt (1-z*y^2)
  have h3 : u^2 = 1-z*x^2 := Real.sq_sqrt (by linarith)
  have h4 : v^2 = 1-z*y^2 := Real.sq_sqrt (by linarith)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu' : 1/3 ≤ u := by
    have : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have hvu : v ≤ u := Real.sqrt_le_sqrt (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (by nlinarith) hz) 1)
  have hm : (u-v)*(u+v) ≤ 2*(y-x) := by linarith
  have hlim : u-v ≤ 6*(y-x) := by
    have := mul_le_mul_of_nonneg_left (show (1:ℝ)/3 ≤ u+v by linarith) (sub_nonneg.mpr hvu)
    linarith
  have hsmall : (v-u)^2 ≤ 36*(y-x)^2 := by
    nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hvu) hlim]
  rw [affinity_identity (by positivity) (by linarith) (by positivity) (by linarith),
    Real.sqrt_mul hz, Real.sqrt_mul hz, Real.sqrt_sq hx, Real.sqrt_sq hy']
  have hr : (Real.sqrt z * y - Real.sqrt z * x)^2 ≤ (y-x)^2 := by
    rw [← mul_sub,mul_pow,Real.sq_sqrt hz]
    exact mul_le_of_le_one_left (sq_nonneg _) hzz
  unfold u v at hsmall
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I] {q m : ℕ} [NeZero q] [NeZero m]

def arrives (j : ℕ) (V : Finset I) (r : Toss I q m) :=
  sample V (fun c => tick c ≤ j) r

def chance (q m : ℕ) [NeZero q] (E : Finset I → Prop) (V : Finset I) (j : ℕ) :=
  pr (fun r : Toss I q m => E (arrives j V r))

theorem chance_step {j : ℕ} (hj : j+1 ≤ 64*m) (G : Finset I) (hg : G.card ≤ m^2)
    (E : Finset I → Prop) : chance q m E G (j+1) ≤ chance q m E G j + 1/4 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := sample_change G (fun c : Coin q m => tick c ≤ j+1)
    (fun c => tick c ≤ j) E
  change (chance q m E G (j+1) - chance q m E G j)^2 ≤ _ at h
  rw [tick_dist hj,tick_dist (show j ≤ 64*m by omega)] at h
  have hcast : (↑(j+1 : ℕ) : ℝ) ≤ 64*m := by exact_mod_cast hj
  have hsize : (G.card : ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hg
  have den : (0:ℝ) < 64*m := by positivity
  obtain ⟨hl,hu⟩ := rate_bounds (q := q)
  have ht := smooth_step (z := rate q) (x := (j:ℝ)/(64*m)) (y := (↑(j+1 : ℕ):ℝ)/(64*m))
    (by linarith) hu (by positivity)
    (div_le_div_of_nonneg_right (by simp) den.le)
    ((div_le_iff₀ den).mpr (by simpa using hcast))
  have hh : (chance q m E G (j+1) - chance q m E G j)^2 ≤ 1/16 := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize
      (show (0:ℝ) ≤ 4 by norm_num)) (by positivity)).trans
    field_simp
    nlinarith
  nlinarith

theorem chance_separate (G V : Finset I)
    (E : Finset I → Prop) (j : ℕ) :
    pr (fun r : Toss I q m => ¬E (arrives j G r) ∧ E (arrives j (V \ G) r)) =
      (1-chance q m E G j) * chance q m E (V \ G) j := by
  unfold chance
  rw [← pr_not]
  apply pr_separated G
  · intro f g he
    have eq : arrives j G f = arrives j G g := by
      ext i
      by_cases hm : i ∈ G
      · simp [arrives,sample,hm,he i hm]
      · simp [arrives,sample,hm]
    rw [eq]
  · intro f g he
    have eq : arrives j (V \ G) f = arrives j (V \ G) g := by
      ext i
      by_cases hm : i ∈ G
      · simp [arrives,sample,hm]
      · simp [arrives,sample,hm,he i hm]
    rw [eq]



/-- Analytic properties needed of a group. They are required only on the
successful seeds. They need not be checked by extra oracle calls. -/
structure Captured (q m : ℕ) [NeZero q] (E : Finset I → Prop) (V G : Finset I) : Prop where
  sub : G ⊆ V
  often : 1/2 ≤ chance q m E V (64*m)
  early : ∀ j ≤ 64*m, pr (fun r : Toss I q m =>
    ¬ E (arrives j G r) ∧ E (arrives j (V \ G) r)) ≤ 1/16

def threshold (q m : ℕ) [NeZero q] (E : Finset I → Prop) (V : Finset I) (j : ℕ) :=
  64*m < j ∨ 1/2 ≤ chance q m E V j

def level (q m : ℕ) [NeZero q] (E : Finset I → Prop) (V : Finset I) :=
  Nat.find (show ∃ j, threshold q m E V j from ⟨_, Or.inl (Nat.lt_succ_self _)⟩)

def fuel (q m : ℕ) [NeZero q] (E : Finset I → Prop) (V : Finset I) :=
  V.card / m^2 + (64*m + 1 - level q m E V)

variable {E : Finset I → Prop} {V G : Finset I}

omit [NeZero m] in
theorem level_spec : threshold q m E V (level q m E V) := Nat.find_spec _

omit [NeZero m] in
theorem level_le {j : ℕ} (ht : threshold q m E V j) : level q m E V ≤ j :=
  Nat.find_min' _ ht

omit [NeZero m] in
theorem chance_subset (hE : Monotone E) {S : Finset I} (hS : S ⊆ V) (j : ℕ) :
    chance q m E S j ≤ chance q m E V j := by
  apply pr_mono
  intro r h
  apply hE _ h
  intro i hi
  simp only [arrives,sample,mem_filter] at hi ⊢
  exact ⟨hS hi.1,hi.2⟩

omit [NeZero m] in
theorem level_anti (hE : Monotone E) {S : Finset I} (hS : S ⊆ V) :
    level q m E V ≤ level q m E S := by
  apply level_le
  exact (level_spec (q := q) (m := m) (E := E) (V := S)).imp_right
    (fun h => h.trans (chance_subset hE hS _))

theorem level_pos (h0 : ¬ E ∅) : 0 < level q m E V := by
  by_contra! h
  have hz : level q m E V = 0 := Nat.eq_zero_of_le_zero h
  have hh := level_spec (q := q) (m := m) (V := V) (E := E)
  rw [hz] at hh
  have emp (r : Toss I q m) : arrives 0 V r = ∅ := by
    ext i
    simp [arrives,sample,(tick_pos (r i)).ne']
  rcases hh with hl|hr
  · omega
  · simp [chance,emp,h0,pr,flag] at hr
    norm_num at hr

theorem level_step (h0 : ¬ E ∅) (hE : Monotone E)
    (hc : Captured q m E V G) (hs : G.card ≤ m^2) :
    level q m E V < level q m E (V \ G) := by
  let j := level q m E V
  have hj : j ≤ 64*m := level_le (.inr hc.often)
  have hj0 : 0 < j := level_pos h0
  have before : chance q m E V (j-1) < 1/2 := by
    by_contra! h
    have hn : j ≤ j-1 := level_le (.inr h)
    omega
  have step := chance_step (q := q) (j := j-1) (by omega) G hs E
  rw [Nat.sub_add_cancel hj0] at step
  have ub := chance_subset (q := q) (m := m) hE hc.sub (j-1)
  have early := hc.early j hj
  rw [chance_separate] at early
  by_contra! h
  have heq : level q m E (V \ G) = j := le_antisymm h (level_anti hE sdiff_subset)
  have hh := level_spec (q := q) (m := m) (V := V \ G) (E := E)
  rw [heq] at hh
  have low := hh.resolve_left (not_lt.mpr hj)
  have high : 1/4 ≤ 1 - chance q m E G j := by linarith
  have hprod := mul_le_mul high low (by norm_num) (by linarith)
  linarith

theorem fuel_step (h0 : ¬ E ∅) (hE : Monotone E)
    (hc : Captured q m E V G) :
    fuel q m E (V \ G) < fuel q m E V := by
  have hl := level_anti (q := q) (m := m) (V := V) hE (sdiff_subset (t := G))
  have top : level q m E V ≤ 64*m := level_le (.inr hc.often)
  have hcard := card_sdiff_add_card_eq_card hc.sub
  unfold fuel
  by_cases hg : G.card ≤ m^2
  · have hf := level_step h0 hE hc hg
    have hd := Nat.div_le_div_right (c := m^2) (card_le_card (sdiff_subset (s := V) (t := G)))
    omega
  · have ha : (V \ G).card + m^2 ≤ V.card := by omega
    have hd := Nat.div_le_div_right (c := m^2) ha
    rw [Nat.add_div_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _)] at hd
    omega

theorem fuel_le (hV : V.card ≤ m^3) : fuel q m E V ≤ 65*m+1 := by
  have h : V.card / m^2 ≤ m := by
    apply (Nat.div_le_div_right (c := m^2) hV).trans
    rw [show m^3=m*m^2 by ring,Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _)]
  unfold fuel
  omega

end BatchMI.Finite
