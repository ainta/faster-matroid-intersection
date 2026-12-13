import Weaken

/-! # Movement of a coupled pair of noisy greedy bases
Use a finite law on the additive noise vector. The bound allows a
small additive error in the probability of losing an element under a
single-coordinate perturbation, as needed for discretized distributions.
-/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite
open scoped Classical
variable {α Ω : Type*} [LinearOrder α] [Fintype α] [Fintype Ω]
variable (M : Rank α) (P : Law Ω) (z : Ω → α → ℝ)

def basis (x : α → ℝ) (o : Ω) := chosen M (x+z o)

def value (x : α → ℝ) := P.mean (fun o => score (x+z o) (basis M z x o))

def inclusion (x : α → ℝ) (i : α) := P.prob (fun o => i ∈ basis M z x o)

def loss (x y : α → ℝ) :=
  value M P z y - value M P z x - ∑ i, (y i-x i)*inclusion M P z x i

def changes (x y : α → ℝ) :=
  P.count (fun o => basis M z x o \ basis M z y o)

theorem weight_sum (f : α → ℝ) (A : Finset α) :
    ∑ i, f i*flag (i∈A) = score f A := by
  simp [flag,score]

theorem average (x y : α → ℝ) :
    P.mean (fun o => score (y+z o) (basis M z x o)) =
      value M P z x + ∑ i, (y i-x i)*inclusion M P z x i := by
  have he (o : Ω) : score (y+z o) (basis M z x o) =
      score (x+z o) (basis M z x o) +
      ∑ i, (y i - x i)*flag (i ∈ basis M z x o) := by
    rw [weight_sum (fun i => y i-x i)]
    unfold score
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)
  simp only [he,P.add,P.commute,P.times,value,inclusion,Law.prob]

theorem loss_eq (x y : α → ℝ) :
    loss M P z x y = P.mean (fun o =>
      score (y+z o) (basis M z y o) - score (y+z o) (basis M z x o)) := by
  rw [P.minus,average M P z x y]
  unfold loss value
  ring

theorem monotone (x y : α → ℝ) : 0 ≤ loss M P z x y := by
  rw [loss_eq,← P.const 0]
  apply P.mono
  intro o
  exact sub_nonneg.mpr (optimum M (y+z o) (greedy_indep M _) (greedy_size M _))

theorem changes_nn (x y : α → ℝ) : 0 ≤ changes M P z x y := P.count_nn _

theorem changes_symm (x y : α → ℝ) :
    changes M P z x y = changes M P z y x := by
  have he (o : Ω) : (basis M z x o \ basis M z y o).card =
      (basis M z y o \ basis M z x o).card :=
    distance_symm (by simp [basis,chosen,greedy_size])
  simp only [changes,Law.count,he]

theorem changes_triangle (x y u : α → ℝ) :
    changes M P z x y ≤ changes M P z x u + changes M P z u y := by
  unfold changes Law.count
  rw [← P.add]
  apply P.mono
  intro o
  have hs (A B C : Finset α) : A \ B ⊆ (A \ C) ∪ (C \ B) := by
    intro i
    simp
    tauto
  have h := (card_le_card (hs (basis M z x o) (basis M z y o) (basis M z u o))).trans
    (card_union_le _ _)
  exact_mod_cast h

def hazard (y : α → ℝ) (δ e : ℝ) :=
  ∀ b : ℝ, 0 ≤ b → ∀ i, P.prob (fun o => i ∈ lost M (y+z o) b) ≤ b/δ+e

theorem scaled (x y : α → ℝ) {δ e : ℝ} (h : hazard M P z y δ e)
    {b : ℝ} (hb : 0 ≤ b) :
    b*changes M P z x y ≤ loss M P z x y + b*Fintype.card α*(b/δ+e) := by
  rw [loss_eq]
  exact movement M P (fun o => y+z o) (basis M z x)
    (fun _ => greedy_indep M _) (fun _ => greedy_size M _) hb (h b hb)

theorem quadratic_bound {k D n δ e : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (h : ∀ b : ℝ, 0 ≤ b → b*k ≤ D+b*n*(b/δ+e)) :
    δ*(k-n*e)^2 ≤ 4*n*D ∨ k ≤ n*e := by
  rcases le_or_gt k (n*e) with ht|ht
  · exact Or.inr ht
  left
  have hu := h (δ*(k-n*e)/(2*n)) (by have := sub_pos.mpr ht; positivity)
  field_simp at hu
  nlinarith only [hu]

theorem mean_square [Nonempty α] (x y : α → ℝ) {δ e : ℝ}
    (hd : 0 < δ) (h : hazard M P z y δ e) :
    δ*(changes M P z x y)^2 ≤
      8*Fintype.card α*loss M P z x y + 2*δ*(Fintype.card α*e)^2 := by
  let k := changes M P z x y
  let n := (Fintype.card α:ℝ)
  let D := loss M P z x y
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hk : 0 ≤ k := changes_nn M P z x y
  have hf : 0 ≤ D := monotone M P z x y
  change δ*k^2 ≤ 8*n*D+2*δ*(n*e)^2
  rcases quadratic_bound (D:=D) (e:=e) (k:=k) hn hd
    (fun _ hb => scaled M P z x y h hb) with hs|hs
  · nlinarith only [hs,mul_nonneg hd.le (sq_nonneg (k-2*n*e))]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hs 2) hd.le
  nlinarith only [hh,mul_nonneg hn.le hf,mul_nonneg hd.le (sq_nonneg (n*e))]

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.loss_eq
#print axioms BatchMI.Smooth.Scores.mean_square

