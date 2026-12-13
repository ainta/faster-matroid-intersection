import Trials

/-!
# Substituting randomized basis routines for all small oracle calls

A state about basis selectors is projected to a state about the matroids.
Only replies already observed need to be cached. A valid unobserved reply
can always be installed in the selector. The random coins for each layer
are fresh, even though simultaneous calls within one layer may share coins.
-/
namespace BatchMI
open Finset

variable {α : Type*} [LinearOrder α]
variable {k D s w d p l : ℕ}
variable {K : World α → Prop}

def sameInputs (x z : World α) := ∀ i, (x i).M = (z i).M

theorem sameInputs.refl (x : World α) : sameInputs x x := fun _ => rfl
theorem sameInputs.trans {x y z : World α} (a : sameInputs x y) (b : sameInputs y z) :
    sameInputs x z := fun i => (a i).trans (b i)

def projected (K : World α → Prop) (x : World α) : Prop := ∃ z, K z ∧ sameInputs z x

abbrev readPick (x : World α) (q : BasisQuery α) : Finset α := (x q.1).pick q.2.1 q.2.2

def validPick (x : World α) (q : BasisQuery α) (B : Finset α) :=
  Residual (x q.1).M q.2.1 q.2.2 B

/-- The cached answers are fixed and the unqueried selectors are arbitrary. -/
structure History (K : World α → Prop) (C : Finset (BasisQuery α)) : Prop where
  fixed : ∀ x, K x → ∀ z, K z → ∀ q ∈ C, readPick x q = readPick z q
  free : ∀ x, K x → ∀ z, sameInputs x z →
    (∀ q ∈ C, readPick z q = readPick x q) → K z

variable {C F : Finset (BasisQuery α)}

def restrictReplies (K : World α → Prop) (F : Finset (BasisQuery α))
    (y : ↥F → Finset α) (x : World α) : Prop := K x ∧ ∀ q : ↥F, readPick x q = y q

theorem History.next (h : History K C) (F : Finset (BasisQuery α)) (y : ↥F → Finset α) :
    History (restrictReplies K F y) (C ∪ F) := by
  constructor
  · intro x hx z hz q hq
    rcases mem_union.mp hq with hc|hf
    · exact h.fixed x hx.1 z hz.1 q hc
    · exact (hx.2 ⟨q,hf⟩).trans (hz.2 ⟨q,hf⟩).symm
  · intro x hx z hs he
    exact ⟨h.free x hx.1 z hs (fun q hq => he q (mem_union_left _ hq)),
      fun q => (he _ (mem_union_right _ q.2)).trans (hx.2 q)⟩

theorem install {x : World α} {y : ↥F → Finset α} (h : History K C)
    (hx : projected K x) (hv : ∀ q : ↥F, validPick x q (y q))
    (hc : ∀ z, K z → ∀ q : ↥F, q.val ∈ C → y q = readPick z q) :
    projected (restrictReplies K F y) x := by
  classical
  obtain ⟨z,hz,hs⟩ := hx
  let P (i : Bool) (S T : Finset α) :=
    if he : (i,S,T) ∈ F then y ⟨(i,S,T),he⟩ else (z i).pick S T
  have spec : ∀ i S T, (z i).M.Indep S → Disjoint S T → Residual (z i).M S T (P i S T) := by
    intro i S T hi hd
    unfold P
    split
    next he =>
      rw [hs i]
      exact hv ⟨(i,S,T),he⟩
    next => exact (z i).spec S T hi hd
  let z' : World α := fun i => ⟨(z i).M,P i,spec i⟩
  have hv' : ∀ q : ↥F, readPick z' q = y q := by
    rintro ⟨⟨i,S,T⟩,he⟩
    change P i S T = _
    simp [P,he]
  have hz' : K z' := by
    apply h.free z hz z' (fun _ => rfl)
    rintro ⟨i,S,T⟩ he
    by_cases hf : (i,S,T) ∈ F
    · exact (hv' ⟨(i,S,T),hf⟩).trans (hc z hz _ he)
    · change P i S T = (z i).pick S T
      simp [P,hf]
  exact ⟨z',⟨hz',hv'⟩,hs⟩

/-- Black-box premise on an arbitrary randomized basis primitive. For each
valid query its outputs are computable with the stated independence depth
and width. At most a 1/D fraction of seeds give invalid outputs per input. -/
def BasisRoutine (α : Type*) [LinearOrder α] (k D s w d : ℕ) : Prop :=
  ∀ q : BasisQuery α, ∃ out : Fin s → World α → Finset α,
    (∀ i, (independenceAccess α).Solves w (fun x y => y = out i x) d
      (fun x => (basisAccess α k).legal x q)) ∧
    (∀ x, (basisAccess α k).legal x q →
      ∑ i, penalty D (validPick x q (out i x)) ≤ s)

/-- Simulate one parallel layer. The same seed for all calls suffices,
because the layer only needs a union bound. -/
theorem batch_routine (R : BasisRoutine α k D s w d)
    (h : History K C) (hw : F.card ≤ p)
    (hl : ∀ x, K x → ∀ q ∈ F, (basisAccess α k).legal x q) :
    ∃ (G : Fin s → World α → Prop) (out : Fin s → World α → (↥F → Finset α)),
      (∀ x, projected K x → ∑ i, penalty D (G i x) ≤ p*s) ∧
      (∀ i, (independenceAccess α).Solves (p*w) (fun x y => y = out i x) d
        (fun x => projected K x ∧ G i x)) ∧
      (∀ i x, projected K x → G i x → projected (restrictReplies K F (out i x)) x) := by
  classical
  choose f hf hv using R
  have legal : ∀ x, projected K x → ∀ q : ↥F, (basisAccess α k).legal x q := by
    rintro x ⟨z,hz,hs⟩ q
    obtain ⟨hi,hd,hu⟩ := hl z hz q q.2
    exact ⟨by rw [← hs]; exact hi,hd,hu⟩
  have cache : ∀ q : ↥F, ∃ B, ∀ z, K z → q.val ∈ C → B = readPick z q := by
    intro q
    by_cases he : ∃ z, K z
    · obtain ⟨z,hz⟩ := he
      exact ⟨readPick z q,fun a ha hq => h.fixed z hz a ha q hq⟩
    · exact ⟨∅,fun z hz _ => (he ⟨z,hz⟩).elim⟩
  choose c hc using cache
  let update (a : ↥F → Finset α) (q : ↥F) := if q.val ∈ C then c q else a q
  let G (i : Fin s) (x : World α) := ∀ q : ↥F, validPick x q (f q i x)
  let out (i : Fin s) (x : World α) := update (fun q => f q i x)
  refine ⟨G,out,?_,?_,?_⟩
  · intro x hx
    have u := union_count (D := D) (s := s)
      (G := fun (q : ↥F) i => validPick x q (f q i x))
      (fun q => hv q x (legal x hx q))
    rw [Fintype.card_coe] at u
    exact u.trans (Nat.mul_le_mul_right _ hw)
  · intro i
    have sol := Access.parallel
      (T := fun (q : ↥F) x y => y = f q i x)
      (K := fun x => projected K x ∧ G i x)
      (fun q => (hf q i).restrict (fun x hx => legal x hx.1 q))
    rw [Fintype.card_coe] at sol
    apply (sol.mono (fun _ hx => hx) (Nat.mul_le_mul_right _ hw) le_rfl).map update
    exact fun _ _ _ he => congrArg update (funext he)
  · intro i x hx hg
    apply install h hx
    · intro q
      by_cases hq : q.val ∈ C
      · obtain ⟨z,hz,hs⟩ := hx
        have hc' : out i x q = readPick z q := by simp [out,update,hq,hc q z hz hq]
        rw [hc']
        obtain ⟨hi,hd,_⟩ := hl z hz q q.2
        unfold validPick
        rw [← hs]
        exact (z q.val.1).spec _ _ hi hd
      · simpa [out,update,hq] using hg q
    · intro z hz q hq
      simp [out,update,hq,hc q z hz hq]

/-- The adaptive substitution theorem for a bounded-width basis tree.
The probability of missing its depth budget is at most p*l/D. -/
theorem simulate_tree {β : Type*} [Nonempty β] {T : World α → β → Prop}
    (R : BasisRoutine α k D s w d) (h : History K C)
    (same : ∀ x z, sameInputs x z → ∀ b, T x b → T z b)
    (tree : (basisAccess α k).Solves p T l K) :
    (independenceAccess α).Trial D (s^l) (p*l) (p*w) (d*l) T (projected K) := by
  classical
  induction l generalizing C K with
  | zero =>
    obtain ⟨y,hy⟩ := tree
    simp only [pow_zero,mul_zero]
    refine ⟨fun _ _ => True,by simp,fun _ => ?_⟩
    refine ⟨y,?_⟩
    rintro x ⟨⟨z,hz,hs⟩,_⟩
    exact same z x hs y (hy z hz)
  | succ l ih =>
    obtain ⟨F,hw,hl,ht⟩ := tree
    obtain ⟨G,out,hg,ho,hn⟩ := batch_routine R h hw hl
    rw [pow_succ',Nat.mul_succ,Nat.mul_succ,Nat.add_comm (p*l)]
    apply Access.trial_chain G out (fun y => projected (restrictReplies K F y)) hg ho hn
    intro y
    apply ih (h.next F y)
    by_cases ex : ∃ z, restrictReplies K F y z
    · obtain ⟨z,hz⟩ := ex
      apply (ht z hz.1).restrict
      intro x hx
      exact ⟨hx.1,fun q hq => (hx.2 ⟨q,hq⟩).trans (hz.2 ⟨q,hq⟩).symm⟩
    · exact Access.done (Classical.arbitrary β) (fun z hz => (ex ⟨z,hz⟩).elim)

end BatchMI
#print axioms BatchMI.batch_routine
#print axioms BatchMI.simulate_tree
