import WorkTrial
import SampleTail

/-! Finite amplification, parallel composition and auxiliary size bounds. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α β A : Type*} {n d p q : ℕ} {K : Rank α → Prop}
  {R : Rank α → β → Prop} {ε η : ℝ}

def gap (q : ℕ) := 1/(2:ℝ)^q

theorem gap_pos (q : ℕ) : 0 < gap q := by unfold gap; positivity

theorem exp_gap {x : ℝ} (h : x ≤ -(q:ℝ)) : Real.exp x ≤ gap q := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg,gap,one_div]
  apply inv_anti₀ (by positivity)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num) he q

theorem miss_gap [Fintype A] [Nonempty A] (E : A → Prop) (h : (q:ℝ) ≤ n * pr E) :
    pr (fun r : Fin n → A => ∀ i, ¬E (r i)) ≤ gap q := by
  have he : 1-pr E ≤ Real.exp (-pr E) := by linarith [Real.add_one_le_exp (-pr E)]
  rw [pr_miss]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (pr_le E)) he n).trans
  rw [← Real.exp_nat_mul]
  exact exp_gap (by linarith)

theorem miss_many [Fintype A] [Nonempty A] {c : ℕ} (E : A → Prop) (hc : 0 < c)
    (h : 1/(c:ℝ) ≤ pr E) (q : ℕ) :
    pr (fun r : Fin (c*q) → A => ∀ i, ¬E (r i)) ≤ gap q := by
  apply miss_gap
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  have hp : (0:ℝ) < c := by positivity
  field_simp
  simp

theorem majority_tail [Fintype A] [Nonempty A] [Fintype α] [NeZero q]
    (E : α → A → Prop) :
    pr (fun z : Fin (512*q) → A =>
      ¬∀ x, |empirical (fun a => flag (E x a)) z - pr (E x)| ≤ 1/8) ≤
      Fintype.card α * (2*gap q) := by
  have h := sample_all (I := Fin (512*q)) (fun x a => flag (E x a))
    (fun _ _ => ⟨flag_nonneg _,flag_le _⟩) (ε := 1/8) (by norm_num) (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_gap ?_) (by norm_num)) (Nat.cast_nonneg _))
  rw [Fintype.card_fin,Nat.cast_mul]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) q]

theorem dyadic (hn : 0 < n) (h : n ≤ 2^q) :
    ∃ j ≤ q, n ≤ 2^j ∧ 2^j ≤ 2*n := by
  induction q with
  | zero => exact ⟨0,le_rfl,h,by omega⟩
  | succ q ih =>
    by_cases h' : n ≤ 2^q
    · obtain ⟨j,hj,h1,h2⟩ := ih h'
      exact ⟨j,by omega,h1,h2⟩
    · exact ⟨q+1,le_rfl,h,by rw [pow_succ]; omega⟩

theorem Trial.all {ι : Type*} [Fintype ι] [Nonempty β] {S : ι → Rank α → β → Prop}
    (h : ∀ i, Trial K (S i) d p ε) :
    Trial K (fun M (y : ι → β) => ∀ i, S i M (y i)) d
      (Fintype.card ι * p) (Fintype.card ι * ε) := by
  unfold Trial at h
  choose m hm G hg ht using h
  let _ (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  refine .ofSeeds (fun (z : ∀ i, Fin (m i)) M => ∀ i, G i (z i) M) ?_ ?_
  · intro M hM
    simp only [not_forall]
    apply pr_exists
    intro i
    exact (marginal hm i (fun j => ¬G i j M)).le.trans (hg i M hM)
  · intro z
    have hu := Solves.all (K := fun M => K M ∧ ∀ i, G i (z i) M)
      (d := fun _ => d) (P := fun _ _ => p) (R := S)
      (fun i => (ht i (z i)).restrict fun _ hx => ⟨hx.1,hx.2 i⟩)
    simpa using hu

theorem Trial.sample [Fintype A] [Nonempty A] (G : A → Rank α → Prop)
    (hg : ∀ M, K M → pr (fun z => ¬G z M) ≤ ε)
    (g : ∀ z, Trial (fun M => K M ∧ G z M) R d p η) (hη : 0 ≤ η) :
    Trial K R d p (ε+η) := by
  have h : Trial K (fun M z => G z M) 0 0 ε :=
    .ofSeeds G hg fun z => .pure z (fun _ hx => hx.2)
  simpa using h.bind g hη

end BatchMI.Efficient
