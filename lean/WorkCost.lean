import WorkTree

/-! Cost accounting for deterministic subroutines on a specified domain.
The work estimate may depend on the unknown rank function. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Efficient.Tree
open scoped Classical

variable {α β γ δ : Type*}
def Solves (K : Rank α → Prop) (R : Rank α → β → Prop) (d p : Rank α → ℕ) :=
  ∃ t : Tree α β, ∀ M, K M → R M (run (bits M) t).out ∧
    (run (bits M) t).rounds ≤ d M ∧ (run (bits M) t).work ≤ p M

abbrev Learns (K : Rank α → Prop) (f : Rank α → β) :=
  Solves K fun M y => y = f M

variable {K K' : Rank α → Prop} {R : Rank α → β → Prop} {S : Rank α → γ → Prop}
  {U : Rank α → δ → Prop} {d e p q a b : Rank α → ℕ}

theorem Solves.pure (y : β) (h : ∀ M, K M → R M y) : Solves K R d p :=
  ⟨.leaf y,fun M hM => ⟨h M hM,Nat.zero_le _,Nat.zero_le _⟩⟩

theorem Solves.change (h : Solves K R d p) (g : β → γ)
    (hk : ∀ M, K' M → K M) (hs : ∀ M, K' M → ∀ y, R M y → S M (g y))
    (hd : ∀ M, K' M → d M ≤ e M) (hp : ∀ M, K' M → p M ≤ q M) : Solves K' S e q := by
  obtain ⟨t,ht⟩ := h
  refine ⟨Tree.map g t, fun M hM => ?_⟩
  obtain ⟨hr,hd',hp'⟩ := ht M (hk M hM)
  rw [run_map]
  exact ⟨hs M hM _ hr,hd'.trans (hd M hM),hp'.trans (hp M hM)⟩

theorem Solves.restrict (h : Solves K R d p) (hk : ∀ M, K' M → K M) :
    Solves K' R d p :=
  h.change id hk (fun _ _ _ hy => hy) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

theorem Solves.map (h : Solves K R d p) (g : β → γ)
    (hs : ∀ M, K M → ∀ y, R M y → S M (g y)) : Solves K S d p :=
  h.change g (fun _ hx => hx) hs (fun _ _ => le_rfl) (fun _ _ => le_rfl)

theorem Solves.bound (h : Solves K R d p) (hd : ∀ M, K M → d M ≤ e M)
    (hp : ∀ M, K M → p M ≤ q M) : Solves K R e q :=
  h.change id (fun _ hx => hx) (fun _ _ _ hy => hy) hd hp

theorem Solves.seq {D P : β → Rank α → ℕ} (h : Solves K R d p)
    (g : ∀ y, Solves (fun M => K M ∧ R M y) S (D y) (P y))
    (hd : ∀ M, K M → ∀ y, R M y → d M + D y M ≤ a M)
    (hp : ∀ M, K M → ∀ y, R M y → p M + P y M ≤ b M) : Solves K S a b := by
  obtain ⟨t,ht⟩ := h
  choose f hf using g
  refine ⟨bind f t,fun M hM => ?_⟩
  obtain ⟨hr,hd',hp'⟩ := ht M hM
  obtain ⟨hs,hd'',hp''⟩ := hf _ M ⟨hM,hr⟩
  rw [run_bind]
  exact ⟨hs,(Nat.add_le_add hd' hd'').trans (hd M hM _ hr),
    (Nat.add_le_add hp' hp'').trans (hp M hM _ hr)⟩

theorem Solves.bind (h : Solves K R d p)
    (g : ∀ y, Solves (fun M => K M ∧ R M y) S e q) :
    Solves K S (fun M => d M + e M) (fun M => p M + q M) :=
  h.seq (D := fun _ => e) (P := fun _ => q) g (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem Solves.zip (h : Solves K R d p) (k : Solves K S e q) (f : β → γ → δ)
    (hu : ∀ M, K M → ∀ y z, R M y → S M z → U M (f y z)) :
    Solves K U (fun M => max (d M) (e M)) (fun M => p M + q M) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨Tree.zip f t s, fun M hM => ?_⟩
  obtain ⟨hr,hd,hp⟩ := ht M hM
  obtain ⟨hu',he,hq⟩ := hs M hM
  obtain ⟨ho,ht',hw⟩ := run_zip (bits M) f t s
  rw [ho,ht']
  exact ⟨hu M hM _ _ hr hu',max_le_max hd he,hw.trans (Nat.add_le_add hp hq)⟩

theorem learns_indep (K : Rank α → Prop) (X : Finset α) :
    Learns K (fun M => M.Indep X) (fun _ => 1) (fun _ => 1) := by
  refine ⟨.ask {X} (fun a => .leaf (a ⟨X,mem_singleton_self _⟩ = true)),?_⟩
  intro M _
  simp [run,Trace.add,bits]

theorem Solves.all {ι : Type*} [Fintype ι] [Nonempty β] {R : ι → Rank α → β → Prop}
    {P : ι → Rank α → ℕ} (h : ∀ i, Solves K (R i) d (P i)) :
    Solves K (fun M (y : ι → β) => ∀ i, R i M (y i)) d (fun M => ∑ i, P i M) := by
  suffices hh : ∀ S : Finset ι, Solves K (fun M (y : ι → β) => ∀ i ∈ S, R i M (y i))
      d (fun M => ∑ i ∈ S, P i M) by
    simpa using hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact .pure (fun _ => Classical.arbitrary β) (by simp)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    have g := (h i).zip (U := fun M (y : ι → β) => ∀ j ∈ insert i S, R j M (y j))
      ih (fun y z => Function.update z i y) (by
        intro M _ y z hy hz j hj
        by_cases he : j = i
        · simpa [he] using hy
        · rw [Function.update_of_ne he]
          exact hz _ ((mem_insert.mp hj).resolve_left he))
    simpa using g

theorem learns_all {ι : Type*} [Fintype ι] [Nonempty β] {f : ι → Rank α → β}
    {P : ι → Rank α → ℕ} (h : ∀ i, Learns K (f i) d (P i)) :
    Learns K (fun M i => f i M) d (fun M => ∑ i, P i M) :=
  (Solves.all (R := fun i M y => y = f i M) h).map id (fun _ _ _ hy => funext hy)

end BatchMI.Efficient
