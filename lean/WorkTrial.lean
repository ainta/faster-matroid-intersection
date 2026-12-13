import WorkCost
import Resample

/-!
# Finite randomized composition with depth and total work

A success event can depend on the input and seed. It need not be detectable.
For adaptive composition, assign a fresh uniform seed to each possible reply,
with a possibly different seed space at each reply.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Efficient.Tree BatchMI.Finite
open scoped Classical

variable {α β γ δ : Type*}

def Trial (K : Rank α → Prop) (R : Rank α → β → Prop) (d p : ℕ) (ε : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ G : Fin n → Rank α → Prop,
    (∀ M, K M → pr (fun i => ¬G i M) ≤ ε) ∧
    ∀ i, Solves (fun M => K M ∧ G i M) R (fun _ => d) (fun _ => p)

variable {K K' : Rank α → Prop} {R : Rank α → β → Prop} {S : Rank α → γ → Prop}
  {U : Rank α → δ → Prop} {d e p q : ℕ} {ε η : ℝ}

theorem Trial.ofSeeds {A : Type*} [Fintype A] [Nonempty A] (G : A → Rank α → Prop)
    (h : ∀ M, K M → pr (fun i => ¬G i M) ≤ ε)
    (ht : ∀ i, Solves (fun M => K M ∧ G i M) R (fun _ => d) (fun _ => p)) :
    Trial K R d p ε := by
  let E := (Fintype.equivFin A).symm
  exact ⟨_,Fintype.card_pos,G ∘ E,
    fun M hM => (pr_equiv E (fun i => ¬G i M)).le.trans (h M hM),fun i => ht (E i)⟩

theorem Solves.trial (h : Solves K R (fun _ => d) (fun _ => p)) (hε : 0 ≤ ε) :
    Trial K R d p ε :=
  Trial.ofSeeds (fun (_ : Unit) _ => True) (by simpa [pr,flag] using fun _ _ => hε)
    (fun _ => h.restrict (fun _ hx => hx.1))

theorem Trial.pure (y : β) (h : ∀ M, K M → R M y) (hε : 0 ≤ ε) : Trial K R d p ε :=
  (Solves.pure y h).trial hε

theorem Trial.change (h : Trial K R d p ε) (g : β → γ)
    (hk : ∀ M, K' M → K M) (hs : ∀ M, K' M → ∀ y, R M y → S M (g y))
    (hd : d ≤ e) (hp : p ≤ q) (he : ε ≤ η) : Trial K' S e q η := by
  obtain ⟨n,hn,G,hg,ht⟩ := h
  exact ⟨n,hn,G,fun M hM => (hg M (hk M hM)).trans he,fun i =>
    (ht i).change g (fun M hx => ⟨hk M hx.1,hx.2⟩) (fun M hx => hs M hx.1)
      (fun _ _ => hd) (fun _ _ => hp)⟩

theorem Trial.map (h : Trial K R d p ε) (g : β → γ)
    (hs : ∀ M, K M → ∀ y, R M y → S M (g y)) : Trial K S d p ε :=
  h.change g (fun _ hx => hx) hs le_rfl le_rfl le_rfl

theorem Trial.bound (h : Trial K R d p ε) (hd : d ≤ e) (hp : p ≤ q) (he : ε ≤ η) :
    Trial K R e q η :=
  h.change id (fun _ hx => hx) (fun _ _ _ hy => hy) hd hp he

theorem Trial.restrict (h : Trial K R d p ε) (hk : ∀ M, K' M → K M) : Trial K' R d p ε :=
  h.change id hk (fun _ _ _ hy => hy) le_rfl le_rfl le_rfl

theorem Trial.zip (h : Trial K R d p ε) (k : Trial K S e q η) (f : β → γ → δ)
    (hu : ∀ M, K M → ∀ y z, R M y → S M z → U M (f y z)) :
    Trial K U (max d e) (p+q) (ε+η) := by
  obtain ⟨n,hn,G,hg,ht⟩ := h
  obtain ⟨m,hm,F,hf,hs⟩ := k
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  refine .ofSeeds (fun i : Fin n × Fin m => fun M => G i.1 M ∧ F i.2 M) ?_ ?_
  · intro M hM
    refine (pr_split (P := fun i : Fin n × Fin m => ¬G i.1 M)
      (Q := fun i => ¬F i.2 M) (fun i hi => not_and_or.mp hi)).trans ?_
    rw [pr_fst (fun i => ¬G i M),pr_snd (fun i => ¬F i M)]
    exact add_le_add (hg M hM) (hf M hM)
  · intro i
    exact ((ht i.1).restrict (fun _ hx => ⟨hx.1,hx.2.1⟩)).zip
      ((hs i.2).restrict (fun _ hx => ⟨hx.1,hx.2.2⟩)) f (fun M hx => hu M hx.1)

theorem marginal [Fintype β] {m : β → ℕ} (hm : ∀ y, 0 < m y) (y : β)
    (E : Fin (m y) → Prop) : pr (fun z : ∀ b, Fin (m b) => E (z y)) = pr E := by
  let _ (b : β) : NeZero (m b) := ⟨(hm b).ne'⟩
  let e := Equiv.piSplitAt y (fun b => Fin (m b))
  exact (pr_equiv e (fun z => E z.1)).trans (pr_fst E)

theorem Trial.bind [Fintype β] (h : Trial K R d p ε)
    (g : ∀ y, Trial (fun M => K M ∧ R M y) S e q η) (hη : 0 ≤ η) :
    Trial K S (d+e) (p+q) (ε+η) := by
  obtain ⟨n,hn,G,hg,ht⟩ := h
  unfold Trial at g
  choose m hm F hf hs using g
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ (b : β) : NeZero (m b) := ⟨(hm b).ne'⟩
  choose t hrun using ht
  let out (i : Fin n) (M : Rank α) := (run (bits M) (t i)).out
  let A := ∀ b, Fin (m b)
  let event (z : Fin n × A) (M : Rank α) :=
    G z.1 M ∧ F (out z.1 M) (z.2 (out z.1 M)) M
  apply Trial.ofSeeds event
  · intro M hM
    let B (z : Fin n × A) := ¬F (out z.1 M) (z.2 (out z.1 M)) M
    refine (pr_split (P := fun z : Fin n × A => ¬G z.1 M)
      (Q := fun z => G z.1 M ∧ B z) ?_).trans ?_
    · intro z hz
      by_cases hi : G z.1 M
      · exact Or.inr ⟨hi,fun he => hz ⟨hi,he⟩⟩
      · exact Or.inl hi
    rw [pr_fst (fun i => ¬G i M)]
    refine add_le_add (hg M hM) (pr_bad_joint (fun i => G i M) B hη ?_)
    intro i hi
    exact (marginal hm (out i M) (fun j => ¬F (out i M) j M)).le.trans
      (hf _ M ⟨hM,(hrun i M ⟨hM,hi⟩).1⟩)
  · rintro ⟨i,z⟩
    have start : Learns (fun M => K M ∧ event (i,z) M) (out i) (fun _ => d) (fun _ => p) :=
      ⟨t i,fun M hM => ⟨rfl,(hrun i M ⟨hM.1,hM.2.1⟩).2⟩⟩
    refine start.bind (e := fun _ => e) (q := fun _ => q) ?_
    intro y
    apply (hs y (z y)).restrict
    rintro M ⟨⟨hM,hi,hf'⟩,rfl⟩
    exact ⟨⟨hM,(hrun i M ⟨hM,hi⟩).1⟩,hf'⟩

end BatchMI.Efficient
