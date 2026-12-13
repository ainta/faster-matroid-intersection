import CommonTrial

/-!
# Unknown optimum and exact completion

Every guessed rank uses ordinary truncation, on both sides. All guesses
are made in parallel. Only a trial for the correct guess must succeed.
A trial outside its domain may give any answer, so we certify each
candidate against the original input before accepting it.
-/
noncomputable section
namespace BatchMI
open Finset
open scoped Classical

theorem Access.Solves.imitate {Ω Ω' Q A A' β : Type*} {O : Access Ω Q A}
    {O' : Access Ω' Q A'} {p d : ℕ} {R : Ω → β → Prop} {K : Ω → Prop}
    {J : Ω' → Prop} (h : O.Solves p R d K) (f : Ω' → Ω)
    (hl : ∀ x q, O'.legal x q)
    (he : ∀ x y q, O'.reply x q = O'.reply y q → O.reply (f x) q = O.reply (f y) q)
    (hk : ∀ x, J x → K (f x)) :
    O'.Solves p (fun x => R (f x)) d J := by
  induction d generalizing J K with
  | zero =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun x hx => hb _ (hk x hx)⟩
  | succ d ih =>
    obtain ⟨F,hf,_,ht⟩ := h
    refine ⟨F,hf,fun x _ => fun q _ => hl x q,?_⟩
    intro a ha
    apply ih (ht (f a) (hk a ha))
    exact fun x hx => ⟨hk x hx.1,fun q hq => he x a q (hx.2 q hq)⟩

def Rank.truncate {α : Type*} (M : Rank α) (r : ℕ) : Rank α where
  r S := min (M.r S) r
  zero := by simp [M.zero]
  mono _ _ h := min_le_min_right r (M.mono h)
  unit S e := by have := M.unit S e; omega
  diminishing := by
    intro _ U V e hu h
    have hm := M.mono hu
    have hd := M.diminishing (e:=e) hu (by omega)
    omega

namespace Smooth
open BatchMI.Finite
variable {α : Type*} [LinearOrder α] [Fintype α] {A : Type*}
variable {O : Access (World α) (IQuery α) A} {p d g q : ℕ}

def cap (r : ℕ) (x : World α) : World α :=
  fun i => standard ((x i).M.truncate r)

omit [Fintype α] in
theorem truncate_iff (M : Rank α) (r : ℕ) (S : Finset α) :
    (M.truncate r).Indep S ↔ M.Indep S ∧ S.card ≤ r := by
  have := rank_le_card M S
  change min (M.r S) r = S.card ↔ M.r S = S.card ∧ S.card ≤ r
  omega

def Guess (x : World α) (r : ℕ) :=
  Shared (input (cap r x)) ∧
    ∀ S, (x false).M.Indep S → (x true).M.Indep S → S.card ≤ r

theorem correct_guess (x : World α) : ∃ r : Fin (Fintype.card α + 1), Guess x r := by
  let V := univ.filter fun S => (x false).M.Indep S ∧ (x true).M.Indep S
  have hV : (∅ : Finset α) ∈ V := mem_filter.mpr ⟨mem_univ _,by simp [Rank.Indep,Rank.zero]⟩
  obtain ⟨S,hS,hmax⟩ := V.exists_max_image card ⟨_,hV⟩
  refine ⟨⟨S.card,Nat.lt_succ_of_le (card_le_univ _)⟩,⟨S,?_⟩,
    fun T ha hb => hmax T (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)⟩
  intro i
  have hi : (x i).M.Indep S := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp hS).2
    cases i
    · exact ha
    exact hb
  exact ⟨(truncate_iff _ _ _).mpr ⟨hi,le_rfl⟩,
    (min_eq_right (hi.ge.trans ((x i).M.mono (subset_univ _)))).symm⟩

theorem uncap {x : World α} {r : ℕ} {S : Finset α}
    (hr : Guess x r) (h : Near g (cap r x) S) : Near g x S := by
  refine ⟨((truncate_iff (x false).M r S).mp h.1).1,
    ((truncate_iff (x true).M r S).mp h.2.1).1,?_⟩
  intro J ha hb
  have hj := hr.2 J ha hb
  exact h.2.2 J ((truncate_iff _ _ _).mpr ⟨ha,hj⟩) ((truncate_iff _ _ _).mpr ⟨hb,hj⟩)

/-- The answer determines independence, and truncating an input only
postprocesses its answers. Both properties hold for either oracle. -/
structure Ordinary (O : Access (World α) (IQuery α) A) : Prop where
  legal : ∀ x q, O.legal x q
  indep : ∀ x y q, O.reply x q = O.reply y q →
    (independenceAccess α).reply x q = (independenceAccess α).reply y q
  trunc : ∀ r x y q, O.reply x q = O.reply y q → O.reply (cap r x) q = O.reply (cap r y) q

theorem ordinary_indep : Ordinary (independenceAccess α) := by
  refine ⟨fun _ _ => trivial,fun _ _ _ h => h,?_⟩
  intro r x y q h
  change ((x q.1).M.truncate r).Indep q.2 = ((y q.1).M.truncate r).Indep q.2
  rw [truncate_iff,truncate_iff]
  exact congrArg (fun b => b ∧ q.2.card ≤ r) h

theorem ordinary_rank : Ordinary (rankAccess α) :=
  ⟨fun _ _ => trivial,fun _ _ q h => congrArg (fun a => a = q.2.card) h,
    fun r _ _ _ h => congrArg (fun a => min a r) h⟩

theorem Ordinary.lift (o : Ordinary O) {β : Type*} {K : World α → Prop}
    {T : World α → β → Prop} (h : (independenceAccess α).Solves p T d K) :
    O.Solves p T d K :=
  h.imitate id o.legal o.indep (fun _ h => h)

theorem Ordinary.finish (o : Ordinary O)
    (hw : 2*((Fintype.card α+1)*Fintype.card α)+2 ≤ q)
    {r : ℕ} {G : World α → Prop} (hp : p ≤ q)
    (h : O.Solves p (Near g) d G) :
    O.Solves q (checked (fun x => Guess x r ∧ G (cap r x))) (1+((g+1)+d))
      (fun _ => True) := by
  let K := fun x => Guess x r ∧ G (cap r x)
  have near : O.Solves q (Near g) d K := by
    have ht := h.imitate (J:=K) (cap r) o.legal (o.trunc r) (fun _ hx => hx.2)
    exact (ht.mono (fun _ h => h) hp le_rfl).map id (fun _ hx _ hs => uncap hx.1 hs)
  have opt : O.Solves q (Near 0) ((g+1)+d) K := by
    apply near.bind
    intro S
    exact o.lift ((finish_tree (S:=S) (K:=fun x => K x ∧ Near g x S)
      (fun _ h => h.2)).mono (fun _ h => h) (by omega) le_rfl)
  apply (opt.extend o.legal).bind
  intro S
  apply o.lift
  refine ⟨inspect S,(inspect_card S).trans hw,fun _ _ _ _ => trivial,?_⟩
  intro a _
  let J := (independenceAccess α).after (fun x => True ∧ (K x → Near 0 x S)) (inspect S) a
  by_cases ex : ∃ x, J x ∧ Near 0 x S
  · obtain ⟨x,hx,hv⟩ := ex
    refine ⟨some S,?_⟩
    intro z hz
    exact inspect_valid hv (fun q hq => (hz.2 q hq).trans (hx.2 q hq).symm)
  exact ⟨none,fun x hx hg => ex ⟨x,hx,hx.1.2 hg⟩⟩

end Smooth
end BatchMI
#print axioms BatchMI.Smooth.correct_guess
#print axioms BatchMI.Smooth.Ordinary.finish
