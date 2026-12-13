import Trials

/-! Sequential composition when intermediate outputs need not be unique.
First select one continuation for each possible vector of oracle answers. -/
namespace BatchMI.Access
open Finset
universe u v w z z'
variable {Ω : Type u} {Q : Type v} {A : Type w} {β : Type z} {γ : Type z'}
variable {O : Access Ω Q A} {D a b s t p d e : ℕ} {K : Ω → Prop}
    {S : Ω → γ → Prop} {R : Ω → β → Prop}

theorem Solves.functional [Nonempty β] (h : O.Solves p R d K) :
    ∃ f : Ω → β, (∀ x, K x → R x (f x)) ∧ O.Solves p (fun x y => y = f x) d K := by
  classical
  induction d generalizing K with
  | zero =>
    obtain ⟨y,hy⟩ := h
    exact ⟨fun _ => y,hy,y,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨F,hF,hl,ht⟩ := h
    let obs (x : Ω) (q : ↥F) := O.reply x q.val
    let domain (y : ↥F → A) (x : Ω) := K x ∧ obs x = y
    have sub (y : ↥F → A) : O.Solves p R d (domain y) := by
      by_cases hy : ∃ a, domain y a
      · obtain ⟨a,ha⟩ := hy
        apply (ht a ha.1).restrict
        intro x hx
        exact ⟨hx.1, fun q hq => congrFun (hx.2.trans ha.2.symm) ⟨q,hq⟩⟩
      · exact done (Classical.arbitrary β) (fun x hx => (hy ⟨x,hx⟩).elim)
    choose f hf hsol using fun y => ih (sub y)
    refine ⟨fun x => f (obs x) x,fun x hx => hf _ x ⟨hx,rfl⟩,F,hF,hl,?_⟩
    intro a _
    have eq (x : Ω) (hx : O.after K F a x) : obs x = obs a :=
      funext fun q => hx.2 q.val q.property
    have sol := (hsol (obs a)).restrict (K' := O.after K F a)
      (fun x hx => ⟨hx.1,eq x hx⟩)
    exact sol.map id (fun x hx y hy => by simpa only [eq x hx,id] using hy)

theorem Trial.bind [Nonempty β] (h : O.Trial D s a p d R K)
    (g : ∀ y, O.Trial D t b p e S (fun x => K x ∧ R x y)) :
    O.Trial D (s*t) (a+b) p (e+d) S K := by
  classical
  obtain ⟨G,hg,ht⟩ := h
  choose f hf hs using fun i => (ht i).functional
  exact trial_chain G f _ hg hs (fun i x hx hi => ⟨hx,hf i x ⟨hx,hi⟩⟩) g

theorem Trial.map (h : O.Trial D s a p d R K) (f : β → γ)
    (hf : ∀ x, K x → ∀ y, R x y → S x (f y)) :
    O.Trial D s a p d S K := by
  obtain ⟨G,hg,ht⟩ := h
  exact ⟨G,hg,fun i => (ht i).map f (fun x hx => hf x hx.1)⟩

theorem Trial.done (y : β) (h : ∀ x, K x → R x y) : O.Trial D s a p d R K :=
  ⟨fun _ _ => True,by simp,fun _ => Access.done y (fun x hx => h x hx.1)⟩

end BatchMI.Access
#print axioms BatchMI.Access.Trial.bind

