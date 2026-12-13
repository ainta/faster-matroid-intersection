import Slices

/-!
# Adaptive batches with an input-dependent number of passes

A charge bounds the time spent on each input. We do not assume that
the charge is known before the batch, or even that it can be observed
afterwards. The continuation receives only a common answer and the
remaining budget. One unit pays for a merge tree of height l.
-/
namespace BatchMI.Smooth
open Finset

variable {α β γ : Type*} [LinearOrder α] {k l p : ℕ}
variable {K K' : World α → Prop} {c c' : World α → ℕ} {f : World α → β}

def Can (k l p : ℕ) (K : World α → Prop) (f : World α → β)
    (c : World α → ℕ) : Prop :=
  ∀ (J : World α → Prop) (d : ℕ) (T : World α → Finset α → Prop),
    (∀ x, J x → K x) → (∀ x, J x → c x ≤ d) →
    (∀ y r, (basisAccess α k).Solves p T ((l+1)*r)
      (fun x => J x ∧ f x = y ∧ d ≤ c x + r)) →
    (basisAccess α k).Solves p T ((l+1)*d) J

theorem Can.map {g : World α → γ} (h : Can k l p K f c)
    (hk : ∀ x, K' x → K x) (hc : ∀ x, K' x → c x ≤ c' x)
    (u : β → γ) (hu : ∀ x, K' x → u (f x) = g x) :
    Can k l p K' g c' := by
  intro J d T hj hd ht
  apply h J d T (fun x hx => hk x (hj x hx))
    (fun x hx => (hc x (hj x hx)).trans (hd x hx))
  intro y r
  apply (ht (u y) r).restrict
  rintro x ⟨hx,he,hr⟩
  exact ⟨hx,(hu x (hj x hx)).symm.trans (congrArg u he),
    hr.trans (Nat.add_le_add_right (hc x (hj x hx)) _)⟩

theorem Can.weaken (h : Can k l p K f c) (hk : ∀ x, K' x → K x)
    (hc : ∀ x, K' x → c x ≤ c' x) : Can k l p K' f c' :=
  h.map hk hc id (fun _ _ => rfl)

theorem Can.bind (h : Can k l p K f c) (g : β → World α → γ) (e : β → World α → ℕ)
    (hg : ∀ y, Can k l p (fun x => K x ∧ f x = y) (g y) (e y)) :
    Can k l p K (fun x => g (f x) x) (fun x => c x + e (f x) x) := by
  intro J d T hj hd ht
  apply h J d T hj (fun x hx => (Nat.le_add_right _ _).trans (hd x hx))
  intro y r
  apply hg y _ r T
  · exact fun x hx => ⟨hj x hx.1,hx.2.1⟩
  · rintro x ⟨hx,rfl,hr⟩
    have : c x + e (f x) x ≤ d := hd x hx
    omega
  intro z s
  apply (ht z s).restrict
  rintro x ⟨⟨hx,rfl,hr⟩,he,hs⟩
  exact ⟨hx,he,by dsimp only; omega⟩

theorem Can.pure (b : β) (h : ∀ x, K x → f x = b) : Can k l p K f c := by
  intro J d T hj _ ht
  exact (ht b d).restrict fun x hx => ⟨hx,h x (hj x hx),Nat.le_add_left _ _⟩

theorem Can.run {d : ℕ} {T : World α → Finset α → Prop} (h : Can k l p K f c)
    (hd : ∀ x, K' x → c x ≤ d) (hj : ∀ x, K' x → K x) (u : β → Finset α)
    (hu : ∀ x, K' x → T x (u (f x))) :
    (basisAccess α k).Solves p T ((l+1)*d) K' := by
  apply h K' d T hj hd
  intro y _
  apply Access.done (u y)
  rintro x ⟨hx,rfl,_⟩
  exact hu x hx

variable {ι : Type*} [Fintype α] [Fintype ι]

/-- Process rank requests in parallel. If any request returns k more
independent elements, we can afford one more pass on this branch. -/
theorem can_ranks (i : ι → Bool) (Q C : ι → Finset α)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : Fintype.card ι * 2^l ≤ p)
    (hs : ∀ j, C j ⊆ Q j)
    (hc : ∀ x, K x → ∀ j, (x (i j)).M.Indep (C j))
    (hpos : ∀ x, K x → 0 < c x)
    (hr : ∀ x, K x → ∀ j, (x (i j)).M.r (Q j) < (C j).card + c x * k) :
    Can k l p K (fun x j => (x (i j)).M.r (Q j)) c := by
  intro J d T hj hd ht
  induction d generalizing J K C c with
  | zero =>
    apply Access.done ∅
    intro x hx
    exact (not_lt_of_ge (hd x hx) (hpos x (hj x hx))).elim
  | succ d ih =>
    have first := Access.parallel (T := fun j x => Extend (x (i j)).M (Q j) (C j) k)
      (K:=J) (fun j => extend_tree hk hn (hs j) (fun x hx => hc x (hj x hx) j))
    rw [Nat.mul_succ]
    apply (first.mono (fun _ h => h) hp le_rfl).bind
    intro A
    let L := fun x => J x ∧ ∀ j, Extend (x (i j)).M (Q j) (C j) k (A j)
    by_cases done : ∀ j, (A j).card < (C j).card + k
    · apply (ht (fun j => (A j).card) d).restrict
      intro x hx
      exact ⟨hx.1,funext fun j => (hx.2 j).2.2.1 (done j),by
        have := hpos x (hj x hx.1)
        omega⟩
    by_cases ex : ∃ x, L x
    · obtain ⟨a,_,ha⟩ := ex
      obtain ⟨z,hz⟩ := not_forall.mp done
      have hlarge (x) (hx : L x) : 1 < c x := by
        have he := (hx.2 z).2.1
        have hm := (x (i z)).M.mono (hx.2 z).1
        rw [he] at hm
        have hb := hr x (hj x hx.1) z
        by_contra! hl
        have hu := Nat.mul_le_mul_right k hl
        rw [one_mul] at hu
        omega
      apply ih (K:=L) (C:=A) (c:=fun x => c x-1)
        (fun j => (ha j).1) (fun _ hx j => (hx.2 j).2.1)
        (fun x hx => Nat.sub_pos_of_lt (hlarge x hx)) ?_ L (fun _ h => h)
        (fun x hx => Nat.sub_le_iff_le_add.mpr (hd x hx.1))
      · intro y r
        apply (ht y r).restrict
        rintro x ⟨hx,he,hs'⟩
        have := hlarge x hx
        exact ⟨hx.1,he,by omega⟩
      · intro x hx j
        have h₁ := hr x (hj x hx.1) j
        have h₂ := hlarge x hx
        have h₃ := (hx.2 j).2.2.1
        by_cases hh : (A j).card < (C j).card + k
        · rw [h₃ hh]
          exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hk)
        have h₄ : c x * k = (c x-1)*k + k := by
          rw [← Nat.succ_mul, show (c x - 1).succ = c x by omega]
        omega
    exact Access.done ∅ fun x hx => (ex ⟨x,hx⟩).elim

end BatchMI.Smooth
#print axioms BatchMI.Smooth.Can.bind
#print axioms BatchMI.Smooth.can_ranks
