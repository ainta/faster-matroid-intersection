import Batch

/-!
# A semantic model for bounded-width parallel oracle algorithms

A knowledge state K is the class of still possible inputs. A batch Q must be
the same and legal on the whole class. After a batch, the next state consists
of ALL inputs in the class with the observed answers. Leaves require one
common output. This models decision trees, with no restrictions on local
computation. Empty query layers allow padding.
-/

namespace BatchMI
open Finset
universe u v w z z'

structure Access (Ω : Type u) (Query : Type v) (Answer : Type w) where
  legal : Ω → Query → Prop
  reply : Ω → Query → Answer

namespace Access
variable {Ω : Type u} {Q : Type v} {A : Type w} {β : Type z} {γ : Type z'}
variable (O : Access Ω Q A)

def after (K : Ω → Prop) (F : Finset Q) (a x : Ω) : Prop :=
  K x ∧ ∀ q ∈ F, O.reply x q = O.reply a q

/-- The order of the quantifiers is critical. Each family of calls must be
chosen BEFORE a representative of the observed answers is supplied. -/
def Solves (p : ℕ) (R : Ω → β → Prop) : ℕ → (Ω → Prop) → Prop
  | 0, K => ∃ y, ∀ x, K x → R x y
  | d+1, K => ∃ F : Finset Q, F.card ≤ p ∧
      (∀ x, K x → ∀ q ∈ F, O.legal x q) ∧
      ∀ a, K a → Solves p R d (O.after K F a)

variable {O} {p p' d d' : ℕ} {K K' : Ω → Prop} {R : Ω → β → Prop} {S : Ω → γ → Prop}

theorem done (y : β) (h : ∀ x, K x → R x y) : O.Solves p R d K := by
  induction d generalizing K with
  | zero => exact ⟨y,h⟩
  | succ d ih =>
    refine ⟨∅,by simp,by simp,?_⟩
    exact fun _ _ => ih (fun x hx => h x hx.1)

theorem Solves.mono (h : O.Solves p R d K) (hs : ∀ x, K' x → K x)
    (hp : p ≤ p') (hd : d ≤ d') : O.Solves p' R d' K' := by
  induction d generalizing K K' d' with
  | zero =>
    obtain ⟨y,hy⟩ := h
    exact done y (fun x hx => hy x (hs x hx))
  | succ d ih =>
    cases d' with
    | zero => omega
    | succ d' =>
      obtain ⟨F,hf,hl,hc⟩ := h
      refine ⟨F,hf.trans hp,fun x hx => hl x (hs x hx),?_⟩
      intro a ha
      exact ih (hc a (hs a ha)) (fun x hx => ⟨hs x hx.1, hx.2⟩) (by omega)

theorem Solves.restrict (h : O.Solves p R d K) (hs : ∀ x, K' x → K x) :
    O.Solves p R d K' := h.mono hs le_rfl le_rfl

theorem Solves.bind (h : O.Solves p R d K)
    (k : ∀ y, O.Solves p S d' (fun x => K x ∧ R x y)) :
    O.Solves p S (d'+d) K := by
  induction d generalizing K with
  | zero =>
    obtain ⟨y,hy⟩ := h
    exact (k y).restrict (fun x hx => ⟨hx,hy x hx⟩)
  | succ d ih =>
    obtain ⟨F,hf,hl,hc⟩ := h
    refine ⟨F,hf,hl,?_⟩
    intro a ha
    apply ih (hc a ha)
    exact fun y => (k y).restrict (fun x hx => ⟨hx.1.1,hx.2⟩)

theorem Solves.map (h : O.Solves p R d K)
    (f : β → γ) (hf : ∀ x, K x → ∀ y, R x y → S x (f y)) : O.Solves p S d K := by
  have hb := h.bind (d' := 0) (S := S)
    (fun y => done (f y) (fun x hx => hf x hx.1 y hx.2))
  simpa using hb

/-- Independent decision trees can run at the same time. -/
theorem parallel {ι : Type*} [Fintype ι] {T : ι → Ω → β → Prop}
    (h : ∀ i, O.Solves p (T i) d K) :
    O.Solves (Fintype.card ι * p) (fun x (y : ι → β) => ∀ i, T i x (y i)) d K := by
  classical
  induction d generalizing K with
  | zero =>
    simp only [Solves] at h
    choose y hy using h
    exact ⟨y,fun x hx i => hy i x hx⟩
  | succ d ih =>
    simp only [Solves] at h
    choose F hf hl hc using h
    refine ⟨univ.biUnion F,?_,?_,?_⟩
    · simpa only [card_univ] using card_biUnion_le_card_mul univ F p (fun i _ => hf i)
    · intro x hx q hq
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      exact hl i x hx q hi
    · intro a ha
      apply ih
      intro i
      apply (hc i a ha).restrict
      exact fun x hx => ⟨hx.1,fun q hq => hx.2 q (mem_biUnion.mpr ⟨i,mem_univ _,hq⟩)⟩

theorem Solves.pair (h : O.Solves p R d K) (g : O.Solves p S d K) :
    O.Solves (p+p) (fun x (y : β × γ) => R x y.1 ∧ S x y.2) d K := by
  classical
  induction d generalizing K with
  | zero =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨c,hc⟩ := g
    exact ⟨(b,c),fun x hx => ⟨hb x hx,hc x hx⟩⟩
  | succ d ih =>
    obtain ⟨F,hf,hl,hc⟩ := h
    obtain ⟨G,hg,hm,hn⟩ := g
    refine ⟨F ∪ G,(card_union_le F G).trans (Nat.add_le_add hf hg),?_,?_⟩
    · intro x hx q hq
      exact (mem_union.mp hq).elim (hl x hx q) (hm x hx q)
    · intro a ha
      exact ih ((hc a ha).restrict (fun x hx => ⟨hx.1,fun q hq =>
        hx.2 q (mem_union_left _ hq)⟩))
        ((hn a ha).restrict (fun x hx => ⟨hx.1,fun q hq =>
        hx.2 q (mem_union_right _ hq)⟩))

end Access
end BatchMI
#print axioms BatchMI.Access.parallel
#print axioms BatchMI.Access.Solves.bind
