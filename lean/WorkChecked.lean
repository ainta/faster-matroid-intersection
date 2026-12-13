import WorkTrial

/-!
# Subroutines with detectable failure

Success is now signalled by an actual output rather than a hidden event.
On the entire promised domain the tree stays in budget and cannot give
an incorrect answer. This form supports a final sequential fallback.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite BatchMI.Efficient.Tree
open scoped Classical

variable {α β γ δ : Type*}

def Checked (K : Rank α → Prop) (R : Rank α → β → Prop) (d p : ℕ) (ε : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : Fin n → Rank α → Option β,
    (∀ i, Learns K (f i) (fun _ => d) (fun _ => p)) ∧
    ∀ M, K M → (∀ i y, f i M = some y → R M y) ∧ pr (fun i => f i M = none) ≤ ε

variable {K K' : Rank α → Prop} {R : Rank α → β → Prop} {S : Rank α → γ → Prop}
  {U : Rank α → δ → Prop} {d e p w : ℕ} {ε η : ℝ}

theorem Checked.ofSeeds {A : Type*} [Fintype A] [Nonempty A] (f : A → Rank α → Option β)
    (h : ∀ i, Learns K (f i) (fun _ => d) (fun _ => p))
    (hs : ∀ M, K M → ∀ i y, f i M = some y → R M y)
    (hp : ∀ M, K M → pr (fun i => f i M = none) ≤ ε) : Checked K R d p ε := by
  let E := (Fintype.equivFin A).symm
  exact ⟨_,Fintype.card_pos,f ∘ E,fun i => h (E i),fun M hM =>
    ⟨fun i => hs M hM (E i),(pr_equiv E (fun i => f i M = none)).le.trans (hp M hM)⟩⟩

theorem Solves.checked (h : Solves K R (fun _ => d) (fun _ => p)) (he : 0 ≤ ε) :
    Checked K R d p ε := by
  obtain ⟨t,ht⟩ := h
  refine Checked.ofSeeds (fun (_ : Unit) M => some (run (bits M) t).out) ?_ ?_ ?_
  · intro _
    refine ⟨Tree.map some t,fun M hM => ?_⟩
    rw [run_map]
    exact ⟨rfl,(ht M hM).2⟩
  · intro M hM _ y hy
    exact Option.some.inj hy ▸ (ht M hM).1
  · intro _ _
    simpa [pr,flag] using he

theorem Checked.pure (y : β) (h : ∀ M, K M → R M y) (he : 0 ≤ ε) : Checked K R d p ε :=
  (Solves.pure y h).checked he

theorem Checked.bound (h : Checked K R d p ε) (hd : d ≤ e) (hp : p ≤ w) (he : ε ≤ η) :
    Checked K R e w η := by
  obtain ⟨n,hn,f,hf,hg⟩ := h
  exact ⟨n,hn,f,fun i => (hf i).bound (fun _ _ => hd) (fun _ _ => hp),
    fun M hx => ⟨(hg M hx).1,(hg M hx).2.trans he⟩⟩

theorem Checked.zip (h : Checked K R d p ε) (k : Checked K S e w η)
    (f : β → γ → δ) (hu : ∀ M, K M → ∀ y z, R M y → S M z → U M (f y z)) :
    Checked K U (max d e) (p+w) (ε+η) := by
  obtain ⟨n,hn,g,hg,hs⟩ := h
  obtain ⟨m,hm,l,hl,ht⟩ := k
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let merge (a : Option β) (b : Option γ) := a.bind fun y => b.map (f y)
  refine .ofSeeds (fun i : Fin n × Fin m => fun M => merge (g i.1 M) (l i.2 M)) ?_ ?_ ?_
  · intro i
    exact (hg i.1).zip (hl i.2) merge (by rintro _ _ _ _ rfl rfl; rfl)
  · intro M hM i y
    cases h1 : g i.1 M with
    | none => simp [merge]
    | some a =>
      cases h2 : l i.2 M with
      | none => simp [merge]
      | some b =>
        intro he
        have hy : f a b = y := Option.some.inj he
        rw [← hy]
        exact hu M hM _ _ ((hs M hM).1 _ _ h1) ((ht M hM).1 _ _ h2)
  · intro M hM
    refine (pr_split (P := fun z : Fin n × Fin m => g z.1 M = none)
      (Q := fun z => l z.2 M = none) ?_).trans ?_
    · intro z
      cases g z.1 M <;> cases l z.2 M <;> simp [merge]
    rw [pr_fst (fun i => g i M = none),pr_snd (fun i => l i M = none)]
    exact add_le_add (hs M hM).2 (ht M hM).2

theorem Checked.bind [Fintype β] (h : Checked K R d p ε)
    (k : ∀ y, Checked (fun M => K M ∧ R M y) S e w η) (hη : 0 ≤ η) :
    Checked K S (d+e) (p+w) (ε+η) := by
  obtain ⟨n,hn,f,hf,hs⟩ := h
  unfold Checked at k
  choose m hm g hg ht using k
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ (b : β) : NeZero (m b) := ⟨(hm b).ne'⟩
  let A := ∀ b, Fin (m b)
  let out (z : Fin n × A) (M : Rank α) := (f z.1 M).bind (fun y => g y (z.2 y) M)
  apply Checked.ofSeeds out
  · rintro ⟨i,z⟩
    refine (hf i).bind (e := fun _ => e) (q := fun _ => w) ?_
    intro b
    cases b with
    | none =>
      exact .pure none fun M hx => by simp only [out,← hx.2,Option.bind_none]
    | some y =>
      apply (hg y (z y)).change id (fun M hx => ⟨hx.1,(hs M hx.1).1 _ _ hx.2.symm⟩)
      · rintro M hx _ rfl
        simp only [id,out,← hx.2,Option.bind_some]
      all_goals intros; exact le_rfl
  · intro M hM z y
    unfold out
    cases he : f z.1 M with
    | none => simp
    | some b => exact (ht b M ⟨hM,(hs M hM).1 _ _ he⟩).1 (z.2 b) y
  · intro M hM
    let E (i : Fin n) := f i M ≠ none
    let F (z : Fin n × A) := out z M = none
    refine (pr_split (P := fun z : Fin n × A => f z.1 M = none)
      (Q := fun z => E z.1 ∧ F z) ?_).trans ?_
    · intro z hz
      exact or_iff_not_imp_left.mpr (fun h' => ⟨h',hz⟩)
    rw [pr_fst (fun i => f i M = none)]
    refine add_le_add (hs M hM).2 (pr_bad_joint E F hη ?_)
    intro i hi
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hi
    simp only [F,out,hy,Option.bind_some]
    exact (marginal hm y (fun j => g y j M = none)).le.trans
      (ht y M ⟨hM,(hs M hM).1 _ _ hy⟩).2

end BatchMI.Efficient
