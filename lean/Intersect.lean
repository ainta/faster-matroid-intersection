import Joint

/-! # Intersecting the two rounded bases

Here r is the common full rank. The output guarantee is for every
choice of the bases in the two restrictions. A single estimate of
each marginal, with no oracle access to either ideal price, suffices.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores
open scoped Classical

variable {α S : Type*} [Fintype α] [LinearOrder α] [Fintype S] [Nonempty S]

theorem loss_split {M N : Rank α} {T U B C : Finset α}
    (hb : Residual M ∅ T B) (hc : Residual N ∅ U C) :
    M.Indep (B ∩ C) ∧ N.Indep (B ∩ C) ∧
      (M.r univ:ℝ) - (B ∩ C).card ≤
        (M.r univ:ℝ) - M.r T + (T \ U).card + ((U.card:ℝ)-N.r U) := by
  refine ⟨(show M.Indep B by simpa using hb.ind).subset inter_subset_left,
    (show N.Indep C by simpa using hc.ind).subset inter_subset_right,?_⟩
  have h : B \ C ⊆ (T \ U) ∪ (U \ C) := by
    intro i hi
    obtain ⟨hi,hc'⟩ := mem_sdiff.mp hi
    by_cases hu : i ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hc'⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hb.sub hi,hu⟩)
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  have h₂ := card_sdiff_add_card_eq_card hc.sub
  have h₃ := card_sdiff_add_card_inter B C
  have h₄ : B.card = M.r T := by simpa using hb.size (disjoint_empty_left _)
  have h₅ : C.card = N.r U := by simpa using hc.size (disjoint_empty_left _)
  have h₆ : (M.r T:ℝ) + N.r U ≤ (B ∩ C).card + ((T \ U).card:ℝ) + U.card := by
    exact_mod_cast (show M.r T + N.r U ≤ (B ∩ C).card + (T \ U).card + U.card by omega)
  linarith

namespace Rule

variable {R Q : Rule α} {M N : Rank α} {T U : Finset α}
variable {p q c d : α → ℝ} {z y : α → S → ℝ} {a ε : ℝ}

def accepted (R : Rule α) (p : α → ℝ) (T : Finset α) :=
  R.respects T ∧ ∀ i ∈ T, 1/4 < p i

def admissible (R Q : Rule α) (p q : α → ℝ) (T U : Finset α) :=
  R.accepted p T ∧ Q.accepted q U ∧ ((T \ U).card:ℝ) ≤ 2 * ∑ i, |p i-q i|

omit [Nonempty S] in
theorem popular (he : ε ≤ 1/8) (ha : R.accurate z p ε) (ht : R.accepted p T) :
    R.frequent z T (1/8) := by
  intro i hi
  linarith [(abs_le.mp (ha i)).2,ht.2 i hi]

theorem joint_choices (hR : R.profile p) (hQ : Q.profile q) :
    ∃ T U, admissible R Q p q T U := by
  obtain ⟨f,hf,hg⟩ := R.pair.two_color Q.pair
  obtain ⟨t,hl,hu,hp,hq,ht⟩ := Threshold.gap f p q
  have hh (v : α → ℝ) (i) (hi : i ∈ Threshold.picks f t v) : 1/4 < v i :=
    (Threshold.window (f i) hl hu).1.trans (Threshold.picks_iff.mp hi)
  refine ⟨_,_,⟨by_rule hR hf hl hu hp,hh p⟩,⟨by_rule hQ hg hl hu hq,hh q⟩,le_trans ?_ ht⟩
  rw [← sum_flag]
  apply sum_le_sum
  intro i _
  simp only [mem_sdiff,Threshold.picks_iff]
  by_cases ha' : Threshold.orient (f i) t < p i <;>
    by_cases hb' : Threshold.orient (f i) t < q i <;> simp [ha',hb']

omit [LinearOrder α] [Fintype α] [Nonempty S] in
theorem pr_diff {Ω : Type*} [Fintype Ω] (X Y : Ω → Prop) :
    |pr X - pr Y| ≤ Bits.dist X Y := by
  unfold pr Bits.dist
  rw [← avg_sub]
  apply abs_le.mpr
  constructor
  · have h := avg_mono (fun o => neg_le_abs (flag (X o) - flag (Y o)))
    have he (f : Ω → ℝ) : avg (fun o => -f o) = -avg f := by
      simp [avg,neg_div]
    rw [he (fun o => flag (X o)-flag (Y o))] at h
    exact neg_le.mp h
  exact avg_mono fun _ => le_abs_self _

omit [Nonempty S] in
theorem close_each (M : Rank α) (z : α → S → ℝ)
    (h : R.accurate y p ε) (i : α) :
    |p i-pr (event M z i)| ≤ ε + R.error_at M y i + moved_cost M z y i := by
  have he := (abs_sub_le (p i) (pr (R.decision y i)) (pr (event M z i)))
  apply he.trans
  have ht := (pr_diff (event M z i) (R.decision y i)).trans
    (Bits.triangle _ (event M y i) _)
  rw [abs_sub_comm,Bits.dist_comm (event M z i) (event M y i)] at ht
  unfold error_at moved_cost
  linarith only [ht,h i]

omit [Nonempty S] in
theorem close_total (M : Rank α) (z : α → S → ℝ)
    (h : R.accurate y p ε) :
    (∑ i, |p i-pr (event M z i)|) ≤
      Fintype.card α * ε + R.error M y + ∑ i, moved_cost M z y i := by
  have hu := sum_le_sum (s:=univ) (fun i _ => close_each M z h i)
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,error] using hu

omit [Nonempty S] in
theorem close_both (M N : Rank α) (z w : α → S → ℝ) {v : α → S → ℝ}
    (h : R.accurate y p ε) (k : Q.accurate v q ε) :
    (∑ i, |p i-q i|) ≤ 2*Fintype.card α * ε + R.error M y + Q.error N v +
      (∑ i, moved_cost M z y i) + (∑ i, moved_cost N w v i) +
      (∑ i, |pr (event M z i)-pr (event N w i)|) := by
  have hu (i) : |p i-q i| ≤ |p i-pr (event M z i)| + |q i-pr (event N w i)| +
      |pr (event M z i)-pr (event N w i)| := by
    have hv := abs_sub_le (pr (event M z i)) (pr (event N w i)) (q i)
    rw [abs_sub_comm (pr (event N w i))] at hv
    linarith only [hv,abs_sub_le (p i) (pr (event M z i)) (q i)]
  have hh := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_add_distrib,sum_add_distrib] at hh
  linarith only [hh,close_total M z h,close_total N w k]

theorem scaled_loss (M : Rank α) (ha : 0 < a) (hu : a ≤ 1)
    (ht : threshold_prob z c a) (hr : R.respects T) (hf : R.frequent z T (1/8)) :
    (M.r univ:ℝ)-M.r T ≤ (16/a^2)*R.error M z := by
  have hh := rank_gap M ha.le hu (by norm_num) (by norm_num) ht hr hf
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha _)]
  linarith

theorem intersection (he : ε ≤ 1/8) (ha : 0 < a) (hu : a ≤ 1)
    (hz : threshold_prob z c a) (hy : threshold_prob y d a)
    (had : admissible R Q p q T U)
    (hp : R.accurate z p ε) (hq : Q.accurate y q ε)
    (hr : M.r univ = N.r univ) :
    ∀ B C, Residual M ∅ T B → Residual N ∅ U C →
      M.Indep (B ∩ C) ∧ N.Indep (B ∩ C) ∧
      (M.r univ:ℝ) - (B ∩ C).card ≤ (16/a^2+1)*(R.error M z + Q.error N y) +
        2 * ∑ i, |p i-q i| := by
  obtain ⟨ht,hv,hd⟩ := had
  have hf := popular he hp ht
  have hg := popular he hq hv
  intro B C hb hc
  obtain ⟨hx,hy',hs⟩ := loss_split hb hc
  have hn : 0 ≤ R.error M z := sum_nonneg (fun _ _ => Bits.dist_nn _ _)
  have hh := scaled_loss N ha hu hy hv.1 hg
  rw [← hr] at hh
  have hs' := Q.size_cost N y hv.1
  rw [← hr] at hs'
  exact ⟨hx,hy',by linarith only [hs,hn,hd,hh,hs',scaled_loss M ha hu hz ht.1 hf]⟩

end Rule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Rule.joint_choices
#print axioms BatchMI.Smooth.Rule.close_both
#print axioms BatchMI.Smooth.Rule.intersection

