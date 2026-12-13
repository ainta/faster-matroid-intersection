import OracleCount
import Carry

/-! Iterating extractions on disjoint groups. R is the denominator in
the failure bound. Each step spends at most 4/R of that budget. -/
noncomputable section
namespace BatchMI.Finite
open Finset
open scoped Classical
variable {α β γ : Type*} [LinearOrder α] [Fintype α]
    {K : World α → Prop} {T : World α → β → Prop} {S : World α → γ → Prop}
    {q m R d e : ℕ}

def Run (q m R d : ℕ) (T : World α → β → Prop) (K : World α → Prop) :=
  (independenceAccess α).Trial R ((seeds α q m R)^d) (4*d)
    (queryWidth (Fintype.card α) m R) d T K

theorem Run.done (y : β) (h : ∀ x, K x → T x y) :
    Run q m R d T K := Access.Trial.done y h

theorem Run.bind [Nonempty β] (h : Run q m R d T K)
    (f : ∀ y, Run q m R e S (fun x => K x ∧ T x y)) :
    Run q m R (e+d) S K := by
  unfold Run at *
  rw [pow_add,mul_comm ((seeds α q m R)^e),mul_add,add_comm (4*e)]
  exact h.bind f

theorem Run.map (h : Run q m R d T K) (f : β → γ)
    (hf : ∀ x, K x → ∀ y, T x y → S x (f y)) :
    Run q m R d S K := Access.Trial.map h f hf

def len (m : ℕ) := 65*m+2
variable [NeZero q] [NeZero m]

theorem phase_aux (b : Budget α q R) (i : Bool) (C V : Finset α)
    (u k : ℕ) (hc : ∀ x, K x → (x i).M.Indep C)
    (hf : ∀ x, K x → fuel q m (bad (x i).M C) V < k) :
    Run q m R k (fun x => Phase q u (x i).M C V) K := by
  induction k generalizing K V with
  | zero =>
    exact Run.done (.inl ∅) (fun x hx => (Nat.not_lt_zero _ (hf x hx)).elim)
  | succ k ih =>
    by_cases hs : 2*V.card ≤ u
    · apply Run.done (.inr ∅)
      intro x _
      simp [Phase,Safe,hs]
    have one : Run q m R 1 (fun x => StepOK q m (x i).M C V) K := by
      unfold Run
      rw [pow_one,mul_one]
      exact extraction b i C V hc
    apply one.bind
    rintro (I|⟨G,D⟩)
    · apply Run.done (.inl I)
      intro x hx
      have hI := hx.2.2.2
      exact ⟨hx.2.1,hx.2.2.1,by omega⟩
    · let L (x : World α) := K x ∧ StepOK q m (x i).M C V (.inr (G,D))
      have hlt (x : World α) (hx : L x) : fuel q m (bad (x i).M C) (V \ G) < k :=
        lt_of_lt_of_le hx.2.2.2.2.2 (Nat.lt_succ_iff.mp (hf x hx.1))
      have run := ih (K := L) (V \ G) (fun x hx => hc x hx.1) hlt
      apply run.map (carry D)
      intro x hx y hy
      exact carry_phase hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 y hy

theorem phase (b : Budget α q R) (i : Bool) (C U : Finset α)
    (hc : ∀ x, K x → (x i).M.Indep C)
    (hu : ∀ x, K x → U.card ≤ m^3) :
    Run q m R (len m) (fun x => Phase q U.card (x i).M C U) K :=
  phase_aux b i C U U.card (len m) hc (fun x hx => Nat.lt_succ_of_le (fuel_le (hu x hx)))

end BatchMI.Finite
#print axioms BatchMI.Finite.phase

