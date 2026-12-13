import Separate

/-! # Rank loss under correlated rounding with pair frequency bounds

Only the probability of a sufficiently low winner and a sufficiently
high loser in each two-label contest is assumed. The two scans and all
conditional event probabilities are derived here for product scores.
-/
noncomputable section
namespace BatchMI.Smooth.Rule
open Finset BatchMI.Finite Scores
open scoped Classical
variable {α S : Type*} [LinearOrder α] [Fintype α] [Fintype S] [Nonempty S]

variable (R : Rule α) (z : α → S → ℝ) (c : α → ℝ) (T : Finset α)

/-- Every selected label has probability at least b of being predicted. -/
def frequent (b : ℝ) := ∀ i ∈ T, b ≤ pr (R.decision z i)

/-- Bounds over the two coordinates only. -/
def threshold_prob (a : ℝ) :=
  ∀ i j, i ≠ j →
   (a * pr (beats z i j) ≤ pr (fun o => beats z i j o ∧ z i (o i) ≤ c i)) ∧
   (a * pr (beats z j i) ≤ pr (fun o => beats z j i o ∧ c i ≤ z i (o i)))

def record (o : α → S) : Outcome α where
  order := order (independent_noise z o)
  pred := R.pred z o
  high := (R.others T \ R.pred z o).filter (fun i => c i ≤ z i (o i))
  low := univ.filter (fun i => z i (o i) ≤ c i)

omit [Fintype S] [Nonempty S] in
theorem high_order (o : α → S) (i : α) (hi : i ∈ (R.record z c T o).low)
    (j : α) (hj : j ∈ (R.record z c T o).high)
    (h : i ∈ before (R.record z c T o).order j) : i ∈ before (order c) j := by
  have hl : z i (o i) ≤ c i := (mem_filter.mp hi).2
  have hu : c j ≤ z j (o j) := (mem_filter.mp hj).2
  change i ∈ before (order (independent_noise z o)) j at h
  rw [higher] at h ⊢
  simp only [independent_noise] at h
  rcases h with h|⟨he,hij⟩
  · exact .inl (by linarith)
  rcases lt_or_eq_of_le (show c j ≤ c i by linarith) with h|h
  · exact .inl h
  exact .inr ⟨h.symm,hij⟩

variable {R z c T}
omit [Fintype S] [Nonempty S] in
theorem high_same {i : α} (hT : R.respects T) (hx : i ∈ R.others T)
    {o u : α → S} (hc : ∀ k, k ∉ ({i,R.pair.mate i} : Finset α) → o k = u k)
    (ho : i ∈ R.pred z o) (hu : i ∈ R.pred z u) :
    (R.record z c T o).high = (R.record z c T u).high := by
  have he := isolate z R hc ho hu
  change (R.others T \ R.pred z o).filter _ = (R.others T \ R.pred z u).filter _
  apply Eq.trans (congrArg (fun D => (R.others T \ D).filter (fun i => c i ≤ z i (o i))) he)
  apply filter_congr
  intro k hk
  rw [isolate_high z R hT hx hc ho (he.symm ▸ hk : k ∈ R.others T \ R.pred z o)]

variable {a b : ℝ}
omit [Nonempty S] in
theorem high_frequency (ha : 0 ≤ a) (ht : threshold_prob z c a) (hT : R.respects T)
    (hf : R.frequent z T b) {i : α} (hi : i ∈ R.others T) :
    a*b ≤ pr (fun o => i ∈ (R.record z c T o).high) := by
  have hd := (mem_others.mp hi).1
  have h := hf (R.pair.mate i) (mate_in hT hi)
  rw [decision,if_neg (different hd),R.pair.inv] at h
  apply (mul_le_mul_of_nonneg_left h ha).trans
  apply (ht i (R.pair.mate i) hd.symm).2.trans
  apply pr_mono
  intro o hh
  rw [beats_rev z hd.symm] at hh
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,?_⟩,hh.2⟩
  rw [mem_pred,decision,if_neg hd]
  exact hh.1

theorem low_frequency (M : Rank α) (ht : threshold_prob z c a) (hT : R.respects T)
    (i : α) :
    let H := fun o => dropped M (order c) (R.others T)
      (R.record z c T o).pred (R.record z c T o).high
    a*pr (fun o => i ∈ H o) ≤ pr (fun o => i ∈ H o ∩ (R.record z c T o).low) := by
  intro H
  have hd (o : α → S) (ho : i ∈ H o) : i ∈ R.pred z o ∧ i ∈ R.others T :=
    mem_inter.mp (dropped_sub M _ _ _ _ ho)
  by_cases hi : i ∈ R.others T
  · have hm := (mem_others.mp hi).1
    let J : Finset α := {i,R.pair.mate i}
    have hv : Product.localTo J (R.decision z i) :=
      fun _ _ he => depends z (he _ (by simp [J])) (he _ (by simp [J]))
    have hl : Product.localTo J (fun o : α → S => z i (o i) ≤ c i) := by
      intro x y he; simp only [he i (by simp [J])]
    have hcap : a*pr (R.decision z i) ≤
        pr (fun o => R.decision z i o ∧ z i (o i) ≤ c i) := by
      rw [decision,if_neg hm]
      exact (ht i (R.pair.mate i) hm.symm).1
    have hc : ∀ x y : α → S, (∀ k, k ∉ J → x k = y k) →
        R.decision z i x → i ∈ H y → i ∈ H x := by
      intro x y he hx hy
      have hp := mem_pred.mpr hx
      have hq := (hd y hy).1
      have hh := high_same (c:=c) hT hi he hp hq
      have heq : H x = H y := by
        unfold H
        rw [hh,show (R.record z c T x).pred = (R.record z c T y).pred from isolate z R he hp hq]
      exact heq.symm ▸ hy
    simpa only [mem_inter,record,mem_filter,mem_univ,true_and] using
      Product.conditional J _ _ (fun o => i ∈ H o) hv hl
        (fun o ho => mem_pred.mp (hd o ho).1) hc hcap
  have he : pr (fun o => i ∈ H o) = 0 := by
    have hh (o) : i ∉ H o := fun hm => hi (hd o hm).2
    simp [pr,hh]
  rw [he,mul_zero]
  exact pr_nonneg _

theorem rank_gap (M : Rank α)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : threshold_prob z c a) (hT : R.respects T) (hf : R.frequent z T b) :
    a^2*b*((M.r univ : ℝ)-M.r T) ≤ 2*R.error M z := by
  have hh := repair_rank M (order c) T (R.others T) (Law.uniform _) (R.record z c T)
    (fun o => covers hT (R.consistent z o)) (fun o => filter_subset _ _)
    (R.high_order z c T) ha ha' (mul_nonneg ha hb)
    ((mul_le_mul ha' hb' hb zero_le_one).trans_eq (one_mul _))
    (fun i hi => by rw [Law.uniform_prob]; exact high_frequency ha ht hT hf hi)
    (fun i => by rw [Law.uniform_prob,Law.uniform_prob]; exact low_frequency M ht hT i)
  rw [error_count,pow_two,mul_assoc a a b]
  simpa only [errors,Law.count,Law.uniform_mean,record,chosen] using hh

end BatchMI.Smooth.Rule
#print axioms BatchMI.Smooth.Rule.high_frequency
#print axioms BatchMI.Smooth.Rule.low_frequency
#print axioms BatchMI.Smooth.Rule.rank_gap
