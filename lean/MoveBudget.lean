import BatchGradient

/-!
# Charging an update of the whole remaining sample array

The number of extra passes is charged to the largest basis change
over either matroid and all rows still needed. A union bound is enough
and in particular permits sharing each draw between the two matroids.
-/
noncomputable section
namespace BatchMI.Smooth.Stage
open Finset Filter Logistic BatchMI.Finite Scores
open scoped Classical

abbrev Rows (α : Type*) (T M N : ℕ) := Fin T → Row α M N
abbrev Index (T M : ℕ) := Bool × Fin T × Fin M

def base (k L : ℕ) := (k:ℝ)^2 * (82+2*(L:ℝ)^2)

theorem base_nn (k L : ℕ) : 0 ≤ base k L := by unfold base; positivity

theorem passes_square (k b : ℕ) :
    (k:ℝ)^2*passes k b ≤ 2*(k:ℝ)^2+(b:ℝ)^2 := by
  have hs : (k:ℝ) * passes k b ≤ (b:ℝ) + k := by exact_mod_cast passes_le k b
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k),
    sq_nonneg ((b:ℝ)-k),sq_nonneg (k:ℝ),sq_nonneg (b:ℝ)]

variable {α : Type*} [Fintype α] [LinearOrder α]
variable (E : Stage α) (m : Contest α) (q : State α) (old : α → ℝ)
variable {T M N k : ℕ} (L : ℕ)

def delta (rows : Rows α T M N) (j : Index T M) :=
  jump (m j.1) N E.δ (E.mark (E.mix q) j.1) (E.mark old j.1) (rows j.2.1 j.2.2)

def largest (rows : Rows α T M N) := univ.sup (E.delta m q old rows)

def coeff := 128*(Fintype.card α:ℝ)/E.δ^2

omit [LinearOrder α] in
theorem coeff_nn : 0 ≤ E.coeff := by unfold coeff; positivity

def affordable (k L : ℕ) (rows : Rows α T M N) :=
  (k:ℝ)^2 * passes k (E.largest m q old rows) ≤
    base k L + E.coeff * E.cost m q old

def moveFailure (T M L : ℕ) := 2*(T:ℝ)*M * Real.exp (1-(L:ℝ)/4)

theorem moveFailure_nn (T M L : ℕ) : 0 ≤ moveFailure T M L := by
  unfold moveFailure; positivity

theorem delta_tail (T M N : ℕ) (j : Index T M) (hk : 1 ≤ k) (hn : Fintype.card α ≤ k^2) :
    pr (fun rows : Rows α T M N =>
      travel (m j.1) N E.δ (E.mark (E.mix q) j.1) (E.mark old j.1) + k*(L:ℝ) <
        E.delta m q old rows j) ≤ Real.exp (1-(L:ℝ)/4) := by
  let P (o : α → Draw N) :=
    travel (m j.1) N E.δ (E.mark (E.mix q) j.1) (E.mark old j.1) + k*(L:ℝ) <
      jump (m j.1) N E.δ (E.mark (E.mix q) j.1) (E.mark old j.1) o
  change pr (fun rows : Rows α T M N => P (rows j.2.1 j.2.2)) ≤ _
  rw [pr_eval j.2.1 (fun row : Row α M N => P (row j.2.2)),pr_eval j.2.2 P]
  exact jump_tail _ _ _ _ _ hk hn _

theorem affordable_tail (T M : ℕ) [NeZero T] [NeZero M] (hk : 1 ≤ k)
    (hn : Fintype.card α ≤ k^2) :
    ∀ᶠ N in fine, pr (fun rows : Rows α T M N => ¬ E.affordable m q old k L rows) ≤
      moveFailure T M L := by
  filter_upwards [eventually_all.mpr (E.mean_move m q old)] with N hN
  let μ (s : Bool) := travel (m s) N E.δ (E.mark (E.mix q) s) (E.mark old s)
  let P (j : Index T M) (rows : Rows α T M N) := μ j.1 + k*(L:ℝ) < E.delta m q old rows j
  have hu := pr_exists (P:=P) (fun j => E.delta_tail m q old L T M N j hk hn)
  apply le_trans _ (hu.trans_eq ?_)
  · apply pr_mono
    intro rows hr
    by_contra h
    obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup univ_nonempty (E.delta m q old rows)
    have he : (E.largest m q old rows:ℝ) ≤ μ j.1+k*(L:ℝ) := by
      rw [largest,hj]; exact le_of_not_gt fun hh => h ⟨j,hh⟩
    have hs : (E.largest m q old rows:ℝ)^2 ≤ (μ j.1+k*(L:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) he _
    have hb : (μ j.1)^2 ≤ 64*Fintype.card α * (E.cost m q old / E.δ^2) +
        40*Fintype.card α := hN j.1
    have hn' : (Fintype.card α:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hn
    apply hr
    unfold affordable
    apply (passes_square _ _).trans
    unfold base coeff
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hs,hb,hn',sq_nonneg (μ j.1-k*(L:ℝ))]
  simp only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,moveFailure,mul_assoc]

end BatchMI.Smooth.Stage
#print axioms BatchMI.Smooth.Stage.affordable_tail
