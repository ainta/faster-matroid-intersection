import Momentum

/-! # The decrease and discrepancy bound across noise scales

The functions can be arbitrary convex functions with the stated supporting
linear forms. The initial stage uses a common basis as a lower bound.
Later stages only need the pointwise bound on the change of smoothing.
-/
noncomputable section
namespace BatchMI.Smooth.Stages
open Momentum Finset
variable {ι : Type*} [Fintype ι]

def Supports (f : (ι → ℝ) → ℝ) (p b : ι → ℝ) : Prop :=
  ∀ q, f p - f q ≤ ip b (q-p)

theorem ip_bound (u v : ι → ℝ) : 2*ip u v ≤ Momentum.sq u + Momentum.sq v := by
  unfold ip Momentum.sq
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [sq_nonneg (u i-v i)]

theorem ip_rev (u v q : ι → ℝ) : ip u (q-v) = -ip u (v-q) := by
  unfold ip
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem first_decrease {μ : ℝ} {f : (ι → ℝ) → ℝ} {a p b : ι → ℝ}
    (hm : 0 < μ) (hb : ∀ j, b j = μ*(p j-a j)) (hf : Supports f p b) :
    Momentum.sq b ≤ μ*(f a-f p) := by
  have h : μ*ip b (p-a) = Momentum.sq b := by
    unfold ip Momentum.sq
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [hb,Pi.sub_apply]
    ring
  have hi := hf a
  rw [ip_rev] at hi
  rw [← h]
  exact mul_le_mul_of_nonneg_left (by linarith) hm.le

theorem next_decrease {N δ μ τ : ℝ} {f g : (ι → ℝ) → ℝ} {a p b c : ι → ℝ}
    (hm : 0 < μ) (ht : μ*δ=τ) (hb : ∀ j, b j = μ*(p j-a j))
    (hg : Supports g a c) (h : ∀ q, |f q-g q| ≤ 2*N*δ) :
    μ*(f a-f p) ≤ ip c b + 4*N*τ := by
  have h1 : μ*ip c (p-a) = ip c b := by
    unfold ip
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [hb,Pi.sub_apply]
    ring
  have h2 : f a - f p ≤ ip c (p-a) + 4*N*δ := by
    linarith [(abs_le.mp (h a)).2,(abs_le.mp (h p)).1,hg p]
  apply (mul_le_mul_of_nonneg_left h2 hm.le).trans_eq
  rw [mul_add,h1,← ht]
  ring

theorem growth {T : ℕ} {M : ℝ} (b : ℕ → ι → ℝ) (d : ℕ → ℝ)
    (hb : b 0 = 0)
    (hl : ∀ i ≤ T, Momentum.sq (b (i+1)) ≤ d i)
    (hu : ∀ i ≤ T, d i ≤ ip (b i) (b (i+1)) + 4*M) :
    Momentum.sq (b (T+1)) ≤ d T ∧ d T ≤ 8*((T:ℝ)+1)*M := by
  have hi (i : ℕ) (hit : i ≤ T) : d i ≤ Momentum.sq (b i) + 8*M := by
    linarith [ip_bound (b i) (b (i+1)),hl i hit,hu i hit]
  have hq (i : ℕ) (hit : i ≤ T+1) : Momentum.sq (b i) ≤ 8*i*M := by
    induction i with
    | zero => simp [hb,Momentum.sq]
    | succ i ih =>
      have hx : i ≤ T := by omega
      rw [Nat.cast_succ]
      linarith [ih (by omega),hl i hx,hi i hx]
  exact ⟨hl T le_rfl, by linarith [hi T le_rfl,hq T (by omega)]⟩

theorem ip_zero (v : ι → ℝ) : ip 0 v = 0 := by simp [ip]

theorem path {T : ℕ} {N τ : ℝ} (hN : 0 ≤ N) (ht : 0 < τ)
    (p b : ℕ → ι → ℝ) (f : ℕ → (ι → ℝ) → ℝ) (μ δ : ℕ → ℝ)
    (hμ : ∀ i ≤ T, 0 < μ i) (hτ : ∀ i ≤ T, μ i*δ i = τ)
    (hδ : δ 0 = 1)
    (hb : b 0 = 0)
    (he : ∀ i ≤ T, ∀ j, b (i+1) j = μ i*(p (i+1) j-p i j))
    (hf : ∀ i ≤ T, Supports (f i) (p (i+1)) (b (i+1)))
    (h0 : f 0 (p 0) - f 0 (p 1) ≤ 3*N)
    (hstep : ∀ i, i+1 ≤ T → ∀ q, |f (i+1) q-f i q| ≤ 2*N*δ (i+1)) :
    Momentum.sq (b (T+1)) ≤ 8*((T:ℝ)+1)*N*τ ∧
    f T (p T)-f T (p (T+1)) ≤ 8*((T:ℝ)+1)*N*δ T := by
  let d := fun i => μ i*(f i (p i)-f i (p (i+1)))
  have hl (i) (hi : i ≤ T) : Momentum.sq (b (i+1)) ≤ d i :=
    first_decrease (hμ i hi) (he i hi) (hf i hi)
  have hu (i) (hi : i ≤ T) : d i ≤ ip (b i) (b (i+1)) + 4*(N*τ) := by
    cases i with
    | zero =>
      have h : μ 0 = τ := by simpa [hδ] using hτ 0 hi
      unfold d
      rw [hb,ip_zero,h]
      nlinarith [mul_nonneg ht.le hN]
    | succ i =>
      rw [← mul_assoc]
      exact next_decrease (hμ _ hi) (hτ _ hi) (he _ hi) (hf i (by omega)) (hstep i hi)
  have h := growth (M := N*τ) b d hb hl hu
  constructor
  · exact (h.1.trans h.2).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ (hμ T le_rfl)
  apply h.2.trans_eq
  rw [← hτ T le_rfl]; ring

end BatchMI.Smooth.Stages

#print axioms BatchMI.Smooth.Stages.path

