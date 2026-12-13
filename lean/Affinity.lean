import Resample

/-! Hellinger distance controls how fast a fixed event changes when each
element enters independently with a smoothly increasing probability. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical

variable {A I : Type*} [Fintype A] [Fintype I]

def affinity (p q : ℝ) :=
  Real.sqrt p * Real.sqrt q + Real.sqrt (1-p) * Real.sqrt (1-q)

theorem affinity_nonneg (p q : ℝ) : 0 ≤ affinity p q := by unfold affinity; positivity

theorem affinity_self {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : affinity p p = 1 := by
  unfold affinity
  rw [← pow_two,← pow_two,Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

theorem affinity_identity {p q : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) :
    2 - 2*affinity p q =
    (Real.sqrt p - Real.sqrt q)^2 + (Real.sqrt (1-p) - Real.sqrt (1-q))^2 := by
  unfold affinity
  linarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sq_sqrt (sub_nonneg.mpr hu),
    Real.sq_sqrt (sub_nonneg.mpr hv)]

theorem hellinger {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (sf : ∑ i, f i = 1) (sg : ∑ i, g i = 1) (E : I → Prop) :
    ((∑ i, flag (E i)*f i) - ∑ i, flag (E i)*g i)^2 ≤
      (2 - 2*(∑ i, Real.sqrt (f i) * Real.sqrt (g i))) * 4 := by
  let u (i : I) := Real.sqrt (f i) - Real.sqrt (g i)
  let v (i : I) := flag (E i) * (Real.sqrt (f i) + Real.sqrt (g i))
  have eq : (∑ i, flag (E i)*f i) - ∑ i, flag (E i)*g i = ∑ i, u i * v i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold u v
    rw [show ∀ a b r : ℝ, (a-b)*(r*(a+b)) = r*a^2-r*b^2 by intros; ring,
        Real.sq_sqrt (hf i),Real.sq_sqrt (hg i)]
  have su : ∑ i, u i ^ 2 = 2 - 2*(∑ i, Real.sqrt (f i) * Real.sqrt (g i)) := by
    have id : ∀ i, u i ^ 2 = f i + g i - 2*(Real.sqrt (f i)*Real.sqrt (g i)) := by
      intro i
      unfold u
      linarith only [Real.sq_sqrt (hf i),Real.sq_sqrt (hg i)]
    simp only [id,sum_sub_distrib,sum_add_distrib,sf,sg,← mul_sum]
    ring
  have sv : ∑ i, v i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, 2 * (f i + g i) := by
        apply sum_le_sum
        intro i _
        unfold v
        by_cases h : E i
        · rw [flag_yes h,one_mul]
          linarith only [Real.sq_sqrt (hf i),Real.sq_sqrt (hg i),
            sq_nonneg (Real.sqrt (f i)-Real.sqrt (g i))]
        · rw [flag_no h,zero_mul,zero_pow (by decide : 2 ≠ 0)]
          linarith only [hf i,hg i]
      _ = 4 := by rw [← mul_sum,sum_add_distrib,sf,sg]; norm_num
  rw [eq,← su]
  exact (sum_mul_sq_le_sq_mul_sq univ u v).trans
    (mul_le_mul_of_nonneg_left sv (sum_nonneg (fun _ _ => sq_nonneg _)))

variable [DecidableEq I]

def law (f : I → A → Bool) (x : I → Bool) := ∏ i, pr (fun a => f i a = x i)

omit [DecidableEq I] in
theorem law_nonneg (f : I → A → Bool) (x : I → Bool) : 0 ≤ law f x :=
  prod_nonneg fun _ _ => pr_nonneg _

theorem law_sum [Nonempty A] (f : I → A → Bool) : ∑ x, law f x = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun i (b : Bool) => pr (fun a => f i a = b))]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  have h : pr (fun a => f i a = false) = 1 - pr (fun a => f i a = true) :=
    pr_complement (fun a => by simp)
  rw [h]
  ring

theorem law_affinity [Nonempty A] (f g : I → A → Bool) :
    ∑ x, Real.sqrt (law f x) * Real.sqrt (law g x) =
      ∏ i, affinity (pr (fun a => f i a = true)) (pr (fun a => g i a = true)) := by
  let w (i : I) (b : Bool) :=
    Real.sqrt (pr (fun a => f i a = b)) * Real.sqrt (pr (fun a => g i a = b))
  have e : (∑ x, Real.sqrt (law f x) * Real.sqrt (law g x)) = ∏ i, ∑ b, w i b := by
    rw [Fintype.prod_sum w]
    apply sum_congr rfl
    intro x _
    unfold w law
    rw [Real.sqrt_prod _ (fun _ _ => pr_nonneg _),Real.sqrt_prod _ (fun _ _ => pr_nonneg _),
      prod_mul_distrib]
  rw [e]
  apply prod_congr rfl
  intro i _
  have cf : pr (fun a => f i a = false) = 1 - pr (fun a => f i a = true) :=
    pr_complement (fun a => by simp)
  have cg : pr (fun a => g i a = false) = 1 - pr (fun a => g i a = true) :=
    pr_complement (fun a => by simp)
  rw [Fintype.sum_bool]
  unfold w affinity
  rw [cf,cg]

def sample (G : Finset I) (P : A → Prop) (r : I → A) := G.filter (fun i => P (r i))

theorem sample_change [Nonempty A] (G : Finset I) (P Q : A → Prop) (E : Finset I → Prop) :
    (pr (fun r => E (sample G P r)) - pr (fun r => E (sample G Q r)))^2 ≤
      4 * G.card * (2 - 2*affinity (pr P) (pr Q)) := by
  let F (Y : A → Prop) (i : I) (a : A) := decide (i ∈ G ∧ Y a)
  let T (x : I → Bool) := E (univ.filter (fun i => x i = true))
  have eq (Y : A → Prop) : pr (fun r => E (sample G Y r)) =
      ∑ x, flag (T x) * law (F Y) x := by
    refine Eq.trans ?_ (pr_pi_outcome (F Y) T)
    apply pr_congr
    intro r
    unfold T
    apply iff_of_eq
    apply congrArg E
    ext i
    simp [sample,F]
  have ea : ∑ x, Real.sqrt (law (F P) x) * Real.sqrt (law (F Q) x) =
      affinity (pr P) (pr Q) ^ G.card := by
    rw [law_affinity]
    have hc : ∀ i, affinity (pr (fun a => F P i a = true)) (pr (fun a => F Q i a = true))
        = if i ∈ G then affinity (pr P) (pr Q) else 1 := by
      intro i
      by_cases h : i ∈ G
      · simp [F,h]
      · simp [F,h]
        exact affinity_self (pr_nonneg _) (pr_le _)
    simp only [hc]
    rw [prod_ite_mem _ _ (fun _ => affinity (pr P) (pr Q))]
    simp
  rw [eq P,eq Q]
  have hl := hellinger (law_nonneg (F P)) (law_nonneg (F Q)) (law_sum (F P)) (law_sum (F Q)) T
  rw [ea] at hl
  have hb := one_add_mul_le_pow
    (show -2 ≤ affinity (pr P) (pr Q) - 1 by linarith [affinity_nonneg (pr P) (pr Q)]) G.card
  rw [add_sub_cancel] at hb
  linarith only [hl,hb]

end BatchMI.Finite

