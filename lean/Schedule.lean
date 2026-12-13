import StageTree
import RoundingTree

/-!
# A schedule for all dyadic stages

Only the largest stage count, noise cutoff, batch size and pass size
enter the numerical conditions. Price tolerance ρ is added once at
each stage. The sample tolerance ε is for each marginal separately.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Logistic Split BatchMI.Finite
open scoped Classical

structure Schedule where
  J : ℕ
  T : ℕ
  M : ℕ
  L : ℕ
  k : ℕ
  ε : ℝ
  ρ : ℝ

namespace Schedule
variable (P : Schedule)

def h := 2^P.J
def t := scale P.J/2
def error (i : ℕ) := (i:ℝ)*P.ρ

theorem t_pos : 0 < P.t := half_pos (scale_pos _)
theorem t_small : P.t ≤ 1/2 := div_le_div_of_nonneg_right (scale_small _) (by norm_num)
theorem h_pos : 0 < P.h := by unfold h; positivity

def perStage (n : ℕ) :=
  passes P.k n + (P.T*(82+2*P.L^2) + 8192*(P.J+1)*P.h)
def duration (n : ℕ) :=
  (P.J+1)*P.perStage n + (passes P.k n + passes P.k n)
def calls := 2*((P.T+1)*P.M)
def width (n l : ℕ) := batchWidth n P.calls l

def trainFailure (n : ℕ) :=
  (n:ℝ)*(n+2:ℝ)*8 * Real.exp (-(P.M:ℝ)*P.ε^2/4)

structure Fits (n : ℕ) : Prop where
  pass : 1 ≤ P.k
  rows : 1 ≤ P.M
  cutoff : 2 ≤ P.L
  concentration : n ≤ P.k^2
  amortize : n^2 ≤ P.h*P.k^2
  tolerance : 0 < P.ε
  small : P.ε ≤ 1/8
  labels : n*P.ε ≤ 1
  price : 0 ≤ P.ρ
  scale : P.error (P.J+1) ≤ Split.scale P.J
  final : n*P.error (P.J+1) ≤ Split.scale P.J
  work : P.T*(2/P.t)*P.ε^2 ≤ (Split.scale P.J)^2
  accuracy :
    (1-P.t/2)^P.T * (20*((P.J:ℝ)+1)*n) + 4*Stage.varianceBound n P.ε/P.t^2 ≤
      P.t^2/2*P.ρ^2
  rare : (n:ℝ)*(n+1:ℝ)*Real.exp (-(P.L:ℝ)) ≤ 1
  trials : ((P.J:ℝ)+1) * Stage.runFailure n P.T P.M P.L P.ε ≤ 1/8
  train : P.trainFailure n ≤ 1/8

variable {α : Type*} (w a : α → ℝ) (i : ℕ)

def phase : Stage α :=
  ⟨w,a,Split.scale i,P.t,scale_pos i,scale_small i,P.t_pos,P.t_small⟩

variable [Fintype α] [LinearOrder α] (m : Contest α)

def Close (a : α → ℝ) (i : ℕ) := ∀ j, |a j - center m P.t w i j| ≤ P.error i

theorem target_close (ha : P.Close w m a i) (j : α) :
    |(P.phase w a i).target m j - center m P.t w (i+1) j| ≤ P.error i :=
  price_center m w (center m P.t w i) (scale_pos i) P.t_pos P.t_small a ha j

theorem start_bound :
    let E := P.phase w a i
    E.pot m E.start ≤ Split.scale i / 2 *
      (G m (Split.scale i) w a - G m (Split.scale i) w (E.target m)) := by
  intro E
  have hh : E.objective m (E.target m) + Momentum.radius P.t a (E.target m) ≤ E.objective m a :=
    min_radius m w a (scale_pos i) P.t_pos P.t_small _
  have hh' : E.pot m E.start ≤ 2*(E.objective m a-E.objective m (E.target m)) := by
    change E.objective m a - E.objective m (E.target m) +
        Momentum.radius P.t a (E.target m) ≤ _
    linarith only [hh]
  apply hh'.trans
  have hr : Momentum.radius P.t a a = 0 := by simp [Momentum.radius]
  change 2*(F m (Split.scale i) P.t w a a-F m (Split.scale i) P.t w a (E.target m)) ≤ _
  rw [F,F,hr]
  linarith only [Momentum.radius_nn P.t (E.target m) a]

theorem warm (hf : P.Fits (Fintype.card α)) (hm : Shared m) (hw : Cube w)
    (hi : i ≤ P.J) (ha : P.Close w m a i) :
    let E := P.phase w a i
    E.pot m E.start ≤ 20*((P.J:ℝ)+1)*Fintype.card α*(Split.scale i)^2 := by
  intro E
  let n : ℝ := Fintype.card α
  have hr : P.error i ≤ Split.scale i := by
    apply le_trans _ (hf.scale.trans (scale_le hi))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hi) hf.price
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh (p q : α → ℝ) (h : ∀ j, |p j-q j| ≤ P.error i) :
      |G m (Split.scale i) w p-G m (Split.scale i) w q| ≤ 2*n*Split.scale i := by
    apply (G_lip m w _ p q).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [n,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) fun j _ => (h j).trans hr
  have h₁ := (abs_le.mp (hh a _ ha)).2
  have h₂ := (abs_le.mp (hh (E.target m) _ (P.target_close w a i m ha))).1
  have h₃ := (exact_path m w P.t_pos P.t_small hm hw i).2
  have hb : G m (Split.scale i) w a - G m (Split.scale i) w (E.target m) ≤
      40*((P.J:ℝ)+1)*n*Split.scale i := by
    have hi' : (i:ℝ) ≤ P.J := by exact_mod_cast hi
    have hc := mul_le_mul_of_nonneg_right hi' (mul_nonneg hn (scale_pos i).le)
    unfold n at *
    linarith only [hc,h₁,h₂,h₃,
      mul_nonneg hn (scale_pos i).le,mul_nonneg (Nat.cast_nonneg P.J) (mul_nonneg hn (scale_pos i).le)]
  apply (P.start_bound w a i m).trans
  exact (mul_le_mul_of_nonneg_left hb (half_pos (scale_pos i)).le).trans_eq (by unfold n; ring)

end Schedule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Schedule.warm
