import Stage

/-!
# Gradient estimates from one unused row of the sample array

The same draws may be used on the two sides. Each side has the
correct marginal law. The error estimate is simultaneous over both
sides and every label.
-/
noncomputable section
namespace BatchMI.Smooth.Stage
open Finset Filter Topology Logistic BatchMI.Finite Scores
open scoped Classical

abbrev Row (α : Type*) (M N : ℕ) := Fin M → α → Draw N
abbrev Seen (α : Type*) (M : ℕ) := Bool × Fin M → Finset α

variable {α : Type*} [Fintype α] [LinearOrder α] (E : Stage α) (m : Contest α)
variable {M N : ℕ} (q : State α)

def readRow (x : Row α M N) : Seen α M :=
  fun j => chosen (m j.1) (E.mark (E.mix q) j.1 + disturb N E.δ (x j.2))

def incl (z : Seen α M) (s : Bool) (i : α) :=
  avg (fun j => flag (i ∈ z (s,j)))

def gradient (z : Seen α M) (i : α) :=
  (4*E.t^2*(E.mix q i - E.a i) - E.δ*(incl z false i-incl z true i))/4

def advance (z : Seen α M) := E.step q (E.gradient q z)

def accurate (z : Seen α M) (ε : ℝ) :=
  Momentum.sq (E.gradient q z-E.exactGrad m (E.mix q)) ≤ Fintype.card α * ε^2

def test (N : ℕ) (j : Bool × α) (o : α → Draw N) :=
  bits (m j.1) (scores N E.δ (E.mark (E.mix q) j.1)) o j.2

theorem mean_test (N : ℕ) (j : Bool × α) :
    avg (E.test m q N j) = Logistic.mass (m j.1) N E.δ (E.mark (E.mix q) j.1) j.2 := rfl

theorem incl_eq (x : Row α M N) (s : Bool) (i : α) :
    incl (E.readRow m q x) s i = empirical (E.test m q N (s,i)) x := rfl

theorem near_gradient {ε : ℝ} (z : Seen α M)
    (h : ∀ s i, |incl z s i - prob (m s) E.δ (E.mark (E.mix q) s) i| ≤ 2*ε) :
    E.accurate m q z ε := by
  unfold accurate Momentum.sq
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  let u (s) := incl z s i - prob (m s) E.δ (E.mark (E.mix q) s) i
  have he : (E.gradient q z-E.exactGrad m (E.mix q)) i =
      E.δ * (u true - u false) / 4 := by
    simp only [u,Pi.sub_apply,gradient,exactGrad,Split.grad,Split.residual,Split.gap,mark,
      Bool.false_eq_true,if_false,if_true]
    ring
  have hh : |u true-u false| ≤ 4*ε :=
    (abs_sub _ _).trans ((add_le_add (h true i) (h false i)).trans_eq (by ring))
  rw [he,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div,abs_mul,abs_of_pos E.hd,abs_of_pos (by norm_num : (0:ℝ)<4),
    div_le_iff₀ (by norm_num)]
  linarith only [hh,mul_le_of_le_one_left (abs_nonneg (u true-u false)) E.hu]

def sampleFailure (n M : ℕ) (ε : ℝ) :=
  4*(n:ℝ)*Real.exp (-(M:ℝ)*ε^2/4)

theorem gradient_tail (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ N in fine, pr (fun x : Row α M N => ¬ E.accurate m q (E.readRow m q x) ε) ≤
      sampleFailure (Fintype.card α) M ε := by
  have hh (j : Bool × α) : ∀ᶠ N in fine,
      |avg (E.test m q N j) - prob (m j.1) E.δ (E.mark (E.mix q) j.1) j.2| ≤ ε := by
    simp only [mean_test,← Real.dist_eq]
    exact (tendsto_iff_dist_tendsto_zero.mp (to_prob _ _ _ _)).eventually_le_const he
  filter_upwards [eventually_all.mpr hh] with N hN
  have hn (j : Bool × α) (o) : 0 ≤ E.test m q N j o ∧ E.test m q N j o ≤ 1 :=
    ⟨flag_nonneg _,flag_le _⟩
  apply le_trans _ ((sample_all (I:=Fin M) (E.test m q N) hn he.le hu).trans_eq ?_)
  · apply pr_mono
    intro x hx hgood
    apply hx
    apply E.near_gradient m q
    intro s i
    rw [incl_eq,two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (hgood (s,i)) (hN (s,i)))
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,sampleFailure]
  ring

end BatchMI.Smooth.Stage
#print axioms BatchMI.Smooth.Stage.gradient_tail
