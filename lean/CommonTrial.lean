import RankAccess
import OracleCount

/-!
# Transferring a trial on two matroids with a common basis

The successful seeds of the reduction depend on ranks alone. Rank
oracles can honor every basis request exactly. For independence
oracles the seeds for the basis routine are independent of the outer
trial, with an additive error bound from adaptive substitution.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

abbrev Contest (α : Type*) := Bool → Rank α

def Shared {α : Type*} [Fintype α] (m : Contest α) :=
  ∃ A : Finset α, ∀ i, (m i).Indep A ∧ A.card = (m i).r univ

variable {α : Type*} [LinearOrder α] [Fintype α]
variable {s k p d g D u v t : ℕ}

def input (x : World α) : Contest α := fun i => (x i).M

omit [Fintype α] in
theorem near_same {x y : World α} {A : Finset α} (h : sameInputs x y) :
    Near g x A ↔ Near g y A := by
  unfold Near
  rw [h false,h true]

/-- One common-basis trial, with constant success probability.
The guard need never be computed. -/
def Promise (α : Type*) [LinearOrder α] [Fintype α] (k p d g : ℕ) :=
  ∃ s : ℕ, 0 < s ∧ ∃ G : Fin s → Contest α → Prop,
    (∀ m, Shared m → pr (fun z => ¬G z m) ≤ 1/2) ∧
    ∀ z, (basisAccess α k).Solves p (Near g) d
      (fun x => Shared (input x) ∧ G z (input x))

theorem promise_of_seed {S : Type*} [Fintype S] [Nonempty S] (G : S → Contest α → Prop)
    (hg : ∀ m, Shared m → pr (fun z => ¬G z m) ≤ 1/2)
    (ht : ∀ z, (basisAccess α k).Solves p (Near g) d
      (fun x => Shared (input x) ∧ G z (input x))) : Promise α k p d g := by
  let e := (Fintype.equivFin S).symm
  refine ⟨_,Fintype.card_pos (α:=S),fun z => G (e z),?_,fun z => ht (e z)⟩
  intro m hm
  exact (pr_equiv e (fun z => ¬G z m)).le.trans (hg m hm)

theorem Promise.weaken (h : Promise α k p d g) (hp : p ≤ u) (hd : d ≤ v) (hg : g ≤ t) :
    Promise α k u v t := by
  obtain ⟨s,hs,G,hq,hf⟩ := h
  refine ⟨s,hs,G,hq,fun z => ?_⟩
  apply ((hf z).mono (fun _ hx => hx) hp hd).map id
  exact fun _ _ _ hy => ⟨hy.1,hy.2.1,fun J a b =>
    (hy.2.2 J a b).trans (Nat.add_le_add_left hg _)⟩

/-- Partial solver for the actual oracle. The domain may also depend
on the seeds spent implementing the small basis queries. -/
def Approx {A : Type*} (O : Access (World α) (IQuery α) A) (p d g : ℕ) :=
  ∃ s : ℕ, 0 < s ∧ ∃ G : Fin s → World α → Prop,
    (∀ x, Shared (input x) → pr (fun z => ¬G z x) ≤ 3/4) ∧
    ∀ z, O.Solves p (Near g) d (fun x => G z x)

theorem approx_of_seed {A S : Type*} [Fintype S] [Nonempty S]
    {O : Access (World α) (IQuery α) A} (G : S → World α → Prop)
    (hg : ∀ x, Shared (input x) → pr (fun z => ¬G z x) ≤ 3/4)
    (ht : ∀ z, O.Solves p (Near g) d (fun x => G z x)) :
    Approx O p d g := by
  let e := (Fintype.equivFin S).symm
  refine ⟨_,Fintype.card_pos (α:=S),fun z => G (e z),?_,fun z => ht (e z)⟩
  intro x hx
  exact (pr_equiv e (fun z => ¬G z x)).le.trans (hg x hx)

theorem Promise.rank (h : Promise α k p d g) :
    Approx (rankAccess α) (p * (Fintype.card α * 2)) d g := by
  obtain ⟨s,hs,G,hg,ht⟩ := h
  refine ⟨s,hs,fun z x => Shared (input x) ∧ G z (input x),?_,fun z => ?_⟩
  · intro x hx
    simp only [hx,true_and]
    linarith only [hg _ hx]
  exact (rank_simulation (ht z)).map id (fun _ _ _ hy => hy)

theorem penalty_quarter {a : ℕ} (hD : 0 < D) (ht : 0 < t) (h : 4*a ≤ D)
    (G : Fin t → Prop) (hg : ∑ z, penalty D (G z) ≤ a*t) :
    pr (fun z => ¬G z) ≤ 1/4 := by
  rw [pr_def,Fintype.card_fin,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have eq (z) : penalty D (G z) = if ¬G z then D else 0 := by
    by_cases he : G z <;> simp [penalty,he]
  simp only [eq,← sum_filter,sum_const,smul_eq_mul] at hg
  let b := (univ.filter fun z => ¬G z).card
  have h' : b*4 ≤ t := by
    apply le_of_mul_le_mul_left _ hD
    calc
      D*(b*4) = 4*(b*D) := by ring
      _ ≤ 4*(a*t) := Nat.mul_le_mul_left 4 hg
      _ = 4*a*t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  norm_cast
  unfold b at h'
  convert h' using 4

theorem Promise.independence (h : Promise α k p d g)
    (hD : 0 < D) (ht : 0 < t) (he : 4*(p*d) ≤ D)
    (routine : BasisRoutine α k D t u v) :
    Approx (independenceAccess α) (p*u) (v*d) g := by
  obtain ⟨s,hs,G,hg,hf⟩ := h
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero t := ⟨ht.ne'⟩
  let K := fun z x => Shared (input x) ∧ G z (input x)
  have hist (z) : History (K z) ∅ := by
    refine ⟨by simp,?_⟩
    intro x hx y hy _
    have hxy : input x = input y := funext hy
    unfold K at hx ⊢
    rwa [← hxy]
  have proj (z) : projected (K z) = K z := by
    ext x
    constructor
    · rintro ⟨y,hy,hs⟩
      exact (hist z).free y hy x hs (by simp)
    exact fun hx => ⟨x,hx,sameInputs.refl _⟩
  have trial (z) : (independenceAccess α).Trial D (t^d) (p*d) (p*u) (v*d)
      (Near g) (K z) := by
    rw [← proj z]
    exact simulate_tree routine (hist z) (fun _ _ he _ => (near_same he).mp) (hf z)
  unfold Access.Trial at trial
  choose H hh hr using trial
  apply approx_of_seed (fun z : Fin s × Fin (t^d) => fun x => K z.1 x ∧ H z.1 z.2 x)
  · intro x hx
    have h₁ : pr (fun z : Fin s × Fin (t^d) => ¬K z.1 x) ≤ 1/2 := by
      rw [pr_fst (fun z => ¬K z x)]
      simpa only [K,hx,true_and] using hg _ hx
    have h₂ : pr (fun z : Fin s × Fin (t^d) => K z.1 x ∧ ¬H z.1 z.2 x) ≤ 1/4 := by
      apply pr_bad_joint (fun z => K z x) (fun z => ¬H z.1 z.2 x) (by norm_num)
      intro z hz
      exact penalty_quarter hD (pow_pos ht _) he _ (hh z x hz)
    apply le_trans _ ((add_le_add h₁ h₂).trans (by norm_num))
    apply pr_split
    intro z hz
    by_cases h : K z.1 x
    · exact .inr ⟨h,fun he' => hz ⟨h,he'⟩⟩
    exact .inl h
  exact fun z => hr z.1 z.2

end BatchMI.Smooth
#print axioms BatchMI.Smooth.Promise.independence
#print axioms BatchMI.Smooth.Promise.rank
