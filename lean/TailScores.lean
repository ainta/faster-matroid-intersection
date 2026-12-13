import LogisticTails

/-!
# Scores with two extreme atoms

Outside the central interval the score is sent above or below every
nominal score. This ensures that even a large nominal deficit admits
both a low winning realization and a high losing realization. Only
the rounding samples use this change.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Real BatchMI.Finite Scores
open scoped Classical

variable {α : Type*} [Fintype α] {N L : ℕ} {δ : ℝ}

def reach (δ : ℝ) (c : α → ℝ) := (∑ k, |c k|) + 2*δ + 1
def capped (N L : ℕ) (δ : ℝ) (c : α → ℝ) (i : α) (t : Draw N) :=
  if noise t < -(L:ℝ) then -reach δ c
  else if (L:ℝ) < noise t then reach δ c else c i + δ*noise t

def deficit (L : ℕ) (δ a b : ℝ) := min (L:ℝ) (max 0 ((b-a)/δ))

def frequency (L : ℕ) : ℝ := 1 / (16384*((L:ℝ)+1))

theorem frequency_range (L : ℕ) : 0 < frequency L ∧ frequency L ≤ 1 := by
  unfold frequency
  constructor
  · positivity
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg L : 0 ≤ (L:ℝ))]

theorem deficit_range (L : ℕ) (δ a b : ℝ) :
    0 ≤ deficit L δ a b ∧ deficit L δ a b ≤ L :=
  ⟨le_min (Nat.cast_nonneg _) (le_max_left _ _),min_le_left _ _⟩

theorem deficit_lower {a b : ℝ} (hd : 0 < δ) (h : a ≤ b) (L : ℕ) :
    δ*deficit L δ a b ≤ b-a := by
  unfold deficit
  rw [max_eq_right (div_nonneg (sub_nonneg.mpr h) hd.le)]
  exact (le_div_iff₀' hd).mp (min_le_right _ _)

theorem deficit_upper {a b : ℝ} (hd : 0 < δ) (h : deficit L δ a b < L) :
    b-a ≤ δ*deficit L δ a b := by
  apply (div_le_iff₀' hd).mp
  unfold deficit at *
  rw [min_eq_right (le_of_not_gt fun hc => h.ne (min_eq_left hc.le))]
  exact le_max_right _ _

theorem core_score (c : α → ℝ) (i : α) {u : Draw N} (h : |noise u| ≤ L) :
    capped N L δ c i u = c i + δ*noise u := by
  rw [capped,if_neg (not_lt.mpr (abs_le.mp h).1),if_neg (not_lt.mpr (abs_le.mp h).2)]

theorem reach_up (δ : ℝ) (c : α → ℝ) (i : α) :
    c i + 2*δ < reach δ c := by
  have h := single_le_sum (f:=fun k => |c k|) (fun _ _ => abs_nonneg _) (mem_univ i)
  unfold reach
  linarith [le_abs_self (c i)]

theorem reach_down (δ : ℝ) (c : α → ℝ) (i : α) :
    -reach δ c < c i - 2*δ := by
  have h := single_le_sum (f:=fun k => |c k|) (fun _ _ => abs_nonneg _) (mem_univ i)
  unfold reach
  linarith [neg_abs_le (c i)]

variable (c : α → ℝ) {i j : α}

theorem low_event (hL : 2 ≤ L) (hd : 0 < δ) {u v : Draw N} (hu : middleLo u)
    (hv : noise v < -(deficit L δ (c i) (c j) + 2)) :
    capped N L δ c j v < capped N L δ c i u ∧ capped N L δ c i u ≤ c i := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hn := (deficit_range L δ (c i) (c j)).1
  rw [core_score c i (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)]
  have h₁ := mul_le_mul_of_nonneg_left hu.1 hd.le
  refine ⟨?_,by linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hu.2]⟩
  by_cases hl : noise v < -(L:ℝ)
  · rw [capped,if_pos hl]
    linarith only [reach_down δ c i,h₁]
  have hh := deficit_upper (a:=c i) (b:=c j) (L:=L) hd (by linarith)
  rw [core_score c j (abs_le.mpr ⟨le_of_not_gt hl,by linarith⟩)]
  linarith only [hh,mul_lt_mul_of_pos_left hv hd,h₁]

theorem high_event (hL : 2 ≤ L) (hd : 0 < δ) {u v : Draw N} (hv : middleHi v)
    (hu : deficit L δ (c i) (c j) + 2 < noise u) :
    capped N L δ c j v < capped N L δ c i u ∧ c j ≤ capped N L δ c j v := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hn := (deficit_range L δ (c i) (c j)).1
  rw [core_score c j (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)]
  have h₂ := mul_le_mul_of_nonneg_left hv.2 hd.le
  refine ⟨?_,le_add_of_nonneg_right (mul_nonneg hd.le hv.1)⟩
  by_cases hl : (L:ℝ) < noise u
  · rw [capped,if_neg (by linarith),if_pos hl]
    linarith only [reach_up δ c j,h₂]
  have hh := deficit_upper (a:=c i) (b:=c j) (L:=L) hd (by linarith)
  rw [core_score c i (abs_le.mpr ⟨by linarith,le_of_not_gt hl⟩)]
  linarith only [hh,mul_lt_mul_of_pos_left hu hd,h₂]

variable [LinearOrder α]

theorem winner_upper (h : FineTail N L) (hd : 0 < δ) (hne : i ≠ j) :
    pr (beats (capped N L δ c) i j) ≤
      32*((L:ℝ)+1)*exp (-deficit L δ (c i) (c j)) := by
  let d := deficit L δ (c i) (c j)
  have hd' := (deficit_range L δ (c i) (c j)).2
  by_cases hle : c i ≤ c j
  · let T (k : α) (o : α → Draw N) := (L:ℝ) < |noise (o k)|
    have ht (k : α) : pr (T k) ≤ 4*exp (-(L:ℝ)) := by
      unfold T
      rw [pr_eval k (fun v : Draw N => (L:ℝ) < |noise v|)]
      exact tail_abs h
    let U (o : α → Draw N) := -(L:ℝ) ≤ noise (o j) ∧ d+noise (o j) ≤ noise (o i)
    have hb : pr (beats (capped N L δ c) i j) ≤
        pr (fun o => T i o ∨ T j o) + pr U := by
      apply pr_split
      intro o ho
      by_cases ht : T i o ∨ T j o
      · exact Or.inl ht
      have hi := le_of_not_gt (not_or.mp ht).1
      have hj := le_of_not_gt (not_or.mp ht).2
      have hs : capped N L δ c j (o j) ≤ capped N L δ c i (o i) :=
        (higher.mp ho).elim (fun h => h.le) (fun h => h.1.ge)
      rw [core_score c i hi,core_score c j hj] at hs
      right
      refine ⟨(abs_le.mp hj).1,le_of_mul_le_mul_left ?_ hd⟩
      unfold d
      linarith only [hs,deficit_lower hd hle L]
    have hx : pr U ≤ (2 + L*10:ℝ)*exp (-d) := upset h hd' hne
    have he : exp (-(L:ℝ)) ≤ exp (-d) := exp_le_exp.mpr (neg_le_neg hd')
    change _ ≤ 32*((L:ℝ)+1)*exp (-d)
    linarith only [hb,pr_or (T i) (T j),ht i,ht j,hx,he,exp_pos (-d),
      mul_nonneg (Nat.cast_nonneg L : 0 ≤ (L:ℝ)) (exp_pos (-d)).le]
  have hz : deficit L δ (c i) (c j) = 0 := by
    rw [deficit,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
      min_eq_right (Nat.cast_nonneg _)]
  rw [hz,neg_zero,exp_zero,mul_one]
  exact (pr_le _).trans (by linarith [(Nat.cast_nonneg L : 0 ≤ (L:ℝ))])

theorem winner_threshold (h : FineTail N L) (hd : 0 < δ) (hne : i ≠ j) :
    frequency L * pr (beats (capped N L δ c) i j) ≤
       exp (-deficit L δ (c i) (c j)) / 512 := by
  apply (mul_le_mul_of_nonneg_left (winner_upper c h hd hne) (frequency_range L).1.le).trans_eq
  unfold frequency
  field_simp
  ring

theorem capped_threshold (hL : 2 ≤ L) (h : FineTail N L) (hd : 0 < δ) :
    Rule.threshold_prob (capped N L δ c) c (frequency L) := by
  intro i j hij
  have hl (i j : α) := deep_left h (deficit_range L δ (c i) (c j)).1
    (deficit_range L δ (c i) (c j)).2
  have hr (i j : α) := deep_right h (deficit_range L δ (c i) (c j)).1
    (deficit_range L δ (c i) (c j)).2
  constructor
  · apply (winner_threshold c h hd hij).trans
    let P (v : Draw N) := noise v < -(deficit L δ (c i) (c j)+2)
    apply le_trans _ (pr_mono (P:=fun o => middleLo (o i) ∧ P (o j)) ?_)
    · rw [two_draws hij (@middleLo N) P]
      apply le_trans _ (mul_le_mul (central_lo h) (hl i j) (by positivity) (pr_nonneg _))
      exact le_of_eq (by ring)
    intro o ho
    have hs := low_event c (i:=i) (j:=j) hL hd ho.1 ho.2
    exact ⟨higher.mpr (.inl hs.1),hs.2⟩
  apply (winner_threshold c h hd hij.symm).trans
  let P (u : Draw N) := deficit L δ (c j) (c i)+2 < noise u
  apply le_trans _ (pr_mono (P:=fun o => middleHi (o i) ∧ P (o j)) ?_)
  · rw [two_draws hij (@middleHi N) P]
    apply le_trans _ (mul_le_mul (central_hi h) (hr j i) (by positivity) (pr_nonneg _))
    exact le_of_eq (by ring)
  intro o ho
  have hs := high_event c (i:=j) (j:=i) hL hd ho.1 ho.2
  exact ⟨higher.mpr (.inl hs.1),hs.2⟩

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.capped_threshold
