import TailMovement

/-!
# Rounding on the actual batch machine

Fit the two rules to simultaneous samples. On a branch after these
queries the same fitted proposal is valid for every compatible input.
The last two requests compute restriction bases. Their intersection
is the output, so no learner needs to inspect an unknown rank function.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Scores Logistic
open scoped Classical

variable {α β : Type*} [LinearOrder α] {k l p d e g : ℕ}
variable {K : World α → Prop} {c : World α → ℕ} {f : World α → β}

theorem Can.thenSolve (h : Can k l p K f c) (hd : ∀ x, K x → c x ≤ d)
    {T : World α → Finset α → Prop}
    (ht : ∀ y, (basisAccess α k).Solves p T ((l+1)*e) (fun x => K x ∧ f x = y)) :
    (basisAccess α k).Solves p T ((l+1)*(d+e)) K := by
  apply h _ _ _ (fun _ h => h) (fun x hx => (hd x hx).trans (Nat.le_add_right d e))
  intro y r
  by_cases hr : e ≤ r
  · exact (ht y).mono (fun _ hx => ⟨hx.1,hx.2.1⟩) le_rfl (Nat.mul_le_mul_left _ hr)
  apply Access.done ∅
  rintro x ⟨hx,_,hs⟩
  have := hd x hx
  omega

variable [Fintype α] {S I : Type*} [Fintype I] [Nonempty I]

theorem round_tree (u v : α → S → ℝ) (seed : Side.seed α S I)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (2 * Fintype.card I) l ≤ p)
    (hs : ∀ x, K x → (Side.mk (input x false) u).succeeds (Side.mk (input x true) v) seed g) :
    (basisAccess α k).Solves p (Near g)
      ((l+1)*(passes k (Fintype.card α) + passes k (Fintype.card α))) K := by
  let W : Bool × I → α → ℤ := fun a => if a.1 then
    order (independent_noise v (seed.2 a.2)) else order (independent_noise u (seed.1 a.2))
  have hw : batchWidth (Fintype.card α) (Fintype.card (Bool × I)) l ≤ p := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using hp
  apply (can_initial (K:=K) Prod.fst W hk hn hw).thenSolve (fun _ _ => le_rfl)
  intro y
  by_cases he : ∃ x, K x ∧ batch Prod.fst W x = y
  · obtain ⟨a,_,ha⟩ := he
    let P := Side.mk (input a false) u
    let Q := Side.mk (input a true) v
    obtain ⟨R,L,T,U,hprop⟩ := P.feasible Q seed
    let Z : Bool → α → ℤ := fun b => if b then first U else first T
    have hp' : batchWidth (Fintype.card α) (Fintype.card Bool) l ≤ p := by
      rw [Fintype.card_bool]
      apply le_trans _ hp
      unfold batchWidth
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ Fintype.card_pos))
    apply (can_initial (K:=fun x => K x ∧ batch Prod.fst W x = y) id Z hk hn hp').run
      (fun _ _ => le_rfl) (fun _ h => h) (fun z => (z false ∩ T) ∩ (z true ∩ U))
    rintro x ⟨hx,hx'⟩
    have ht := hx'.trans ha.symm
    have hl : (Side.mk (input x false) u).observes seed.1 = P.observes seed.1 :=
      funext fun i => congrFun ht (false,i)
    have hr : (Side.mk (input x true) v).observes seed.2 = Q.observes seed.2 :=
      funext fun i => congrFun ht (true,i)
    have hh := (P.proposal_exact Q seed _ _ u v hl hr R L T U).mpr hprop
    obtain ⟨h₁,h₂,h₃⟩ := hs x hx R L T U hh _ _ (first_basis _ _) (first_basis _ _)
    refine ⟨h₁,h₂,fun J hJ _ => ?_⟩
    have hj : J.card ≤ (input x false).r univ := hJ ▸ (input x false).mono (subset_univ J)
    apply hj.trans
    exact_mod_cast (sub_le_iff_le_add'.mp h₃)
  exact Access.done ∅ (fun x hx => (he ⟨x,hx⟩).elim)

namespace Split

def roundCap (α : Type*) [Fintype α] (t b : ℝ) (i L : ℕ) :=
  Side.allowance (fitCost α (b+1) (gapCap α t i)) (gapCap α t i) 16 1 (frequency L)

def panel (m : Contest α) (N L i : ℕ) (w p : α → ℝ) (s : Bool) :=
  Side.mk (m s) (capped N L (scale i) (if s then p else w-p))

def trained (m : Contest α) {N : ℕ} (L i : ℕ) (w p : α → ℝ) (seed : Side.seed α (Draw N) I)
    (ε : ℝ) := (panel m N L i w p false).trained (panel m N L i w p true) seed ε

omit [Nonempty I] in
theorem round_correct {m : Contest α} {t b r ε : ℝ} {N L i : ℕ} {w p : α → ℝ}
    {seed : Side.seed α (Draw N) I}
    (hm : Shared m) (hL : 2 ≤ L) (h : FineTail N L) (hr : 0 ≤ r)
    (hn : Fintype.card α*r ≤ scale i)
    (ht : (Fintype.card α:ℝ)*((Fintype.card α:ℝ)+1)*Real.exp (-(L:ℝ)) ≤ 1)
    (he : ε ≤ 1/8) (he' : Fintype.card α*ε ≤ 1)
    (hb : Ready m (ideal m t i w N false) (ideal m t i w N true) (b+1) (gapCap α t i))
    (hp : ∀ j, |p j-center m t w (i+1) j| ≤ r)
    (hs : trained m L i w p seed ε) :
    (panel m N L i w p false).succeeds (panel m N L i w p true) seed (roundCap α t b i L) := by
  have hl (j) : |(w-p) j - (w-center m t w (i+1)) j| ≤ r := by
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hp j
  have hg := add_le_add (capped_movement (m false) h (scale_pos i) hr hn ht hl)
    (capped_movement (m true) h (scale_pos i) hr hn ht hp)
  have hh := hb.apply hm (x:=seed) he (frequency_range L).1 (frequency_range L).2
    (capped_threshold (w-p) hL h (scale_pos i)) (capped_threshold p hL h (scale_pos i)) hg hs
  exact hh.mono (allowance_mono le_rfl le_rfl (by norm_num : (8:ℝ)+8 ≤ 16) he')

theorem train_failure [DecidableEq I] (m : Contest α) (N L i : ℕ) (w p : α → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1) :
    pr (fun seed : Side.seed α (Draw N) I => ¬ trained m L i w p seed ε) ≤
      Fintype.card α * (Fintype.card α+2:ℝ) * 8 * Real.exp (-Fintype.card I * ε^2/4) :=
  (panel m N L i w p false).failure (panel m N L i w p true) he hu

end Split
end BatchMI.Smooth
#print axioms BatchMI.Smooth.round_tree
#print axioms BatchMI.Smooth.Split.round_correct
