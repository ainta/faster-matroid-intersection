import Dials

/-!
# Excluding many elements without losing all short witnesses

This finite version uses q independent exclusion masks. If an event has
probability at least 1/P, then for at least one row at least half the masks
preserve a conditional probability of at least 1/(2qP). Otherwise the
probability of being good in every row would be less than 1/(2P).
-/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical
variable {I : Type*} {q m : ℕ}

def row (j : Fin q) (r : Toss I q m) : Mask I q := fun x => (r x).1 j

def fixRow (j : Fin q) (D : Mask I q) (r : Toss I q m) : Toss I q m :=
  fun x => (Function.update (r x).1 j (D x), (r x).2)

def exchangeRow (j : Fin q) (p : Mask I q × Toss I q m) :=
  (row j p.2,fixRow j p.1 p.2)

theorem exchangeRow_inv (j : Fin q) :
    Function.Involutive (exchangeRow (I := I) (m := m) j) := by
  rintro ⟨D,r⟩
  ext x <;> simp [exchangeRow,row,fixRow,Function.update_idem]

def asRows (I : Type*) (q m : ℕ) :
    Toss I q m ≃ (Fin q → Mask I q) × (I → Slot m × Slot m) where
  toFun r := (fun j => row j r,fun x => (r x).2)
  invFun p := fun x => (fun j => p.1 j x,p.2 x)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I] [NeZero q] [NeZero m]

omit [NeZero m] in
theorem replace_row (j : Fin q) (E : Mask I q → Prop) (F : Toss I q m → Prop) :
    pr (fun r => E (row j r) ∧ F r) =
    pr (fun z : Mask I q × Toss I q m => E z.1 ∧ F (fixRow j z.1 z.2)) := by
  let e := Function.Involutive.toPerm _ (exchangeRow_inv (I := I) (m := m) j)
  let P : Mask I q × Toss I q m → Prop := fun z => E (row j z.2) ∧ F z.2
  rw [← pr_snd (A := Mask I q) (fun r => E (row j r) ∧ F r),← pr_equiv e P]
  apply pr_congr
  intro z
  have he : row j (fixRow j z.1 z.2) = z.1 := by ext x; simp [row,fixRow]
  exact and_congr_left' (iff_of_eq (congrArg E he))

omit [NeZero q] in
theorem all_rows (E : Fin q → Mask I q → Prop) :
    pr (fun r : Toss I q m => ∀ j, E j (row j r)) = ∏ j, pr (E j) := by
  let P : ((Fin q → Mask I q) × (I → Slot m × Slot m)) → Prop := fun z => ∀ j, E j (z.1 j)
  exact (pr_equiv (asRows I q m) P).trans
    ((pr_fst (B := I → Slot m × Slot m) (fun z : Fin q → Mask I q => ∀ j, E j (z j))).trans (pr_all E))

def density (F : Toss I q m → Prop) (j : Fin q) (D : Mask I q) :=
  pr (fun r => F (fixRow j D r))

theorem good_row (F : Toss I q m → Prop) {P : ℝ}
    (hp : 0 < P) (hf : 1/P ≤ pr F) (hq : 2*P < (2:ℝ)^q) :
    ∃ j : Fin q, 1/2 ≤ pr (fun D => 1/(2*q*P) ≤ density F j D) := by
  have hn : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let c := 1/(2*q*P)
  let good (j : Fin q) (D : Mask I q) := c ≤ density F j D
  have one (j : Fin q) :
      pr (fun r => ¬good j (row j r) ∧ F r) ≤ c := by
    rw [replace_row j (fun D => ¬good j D) F]
    apply pr_bad_joint (fun D => ¬good j D) (fun z : Mask I q × Toss I q m => F (fixRow j z.1 z.2)) (c := c) (by unfold c; positivity)
    exact fun D h => (lt_of_not_ge h).le
  have many := pr_exists (P := fun j r => ¬good j (row j r) ∧ F r) one
  rw [Fintype.card_fin] at many
  have both : pr F ≤ pr (fun r : Toss I q m => ∀ j, good j (row j r)) +
      pr (fun r => ∃ j, ¬good j (row j r) ∧ F r) := by
    apply pr_split
    intro r hr
    by_cases h : ∀ j, good j (row j r)
    · exact .inl h
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact .inr ⟨j,hj,hr⟩
  rw [all_rows] at both
  have eq : (q:ℝ)*c = 1/(2*P) := by unfold c; field_simp
  have delta : 1/P = 1/(2*P)+1/(2*P) := by field_simp; ring
  by_contra! h
  have low : (∏ j, pr (good j)) ≤ ∏ _ : Fin q, (1/2:ℝ) :=
    prod_le_prod (fun _ _ => pr_nonneg _) (fun i _ => (h i).le)
  rw [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow] at low
  have small : 1/(2:ℝ)^q < 1/(2*P) := one_div_lt_one_div_of_lt (by positivity) hq
  linarith only [many,both,eq,delta,low,small,hf]

/-- Marking x for exclusion is independent of any property of the other
coordinates of the mask. -/
def Ignores (F : Toss I q m → Prop) (x : I) : Prop :=
  ∀ r r', (∀ y, y ≠ x → r y = r' y) → (F r ↔ F r')

omit [NeZero q] [NeZero m] in
theorem density_ignore {F : Toss I q m → Prop} {x : I} (hi : Ignores F x)
    (j : Fin q) (D : Mask I q) (u : Color q) :
    density F j (Function.update D x u) = density F j D := by
  apply pr_congr
  intro r
  exact hi _ _ (fun y hy => by simp [fixRow,Function.update_of_ne hy])

end BatchMI.Finite

