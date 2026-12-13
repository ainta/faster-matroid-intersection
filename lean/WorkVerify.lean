import WorkChecked
import WorkBasis

/-! Cap both costs, then verify the candidate with one batch of tests.
A failed check and a budget overflow give the same detectable result. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite BatchMI.Efficient.Tree
open scoped Classical
variable {α β : Type*} {K : Rank α → Prop} {R : Rank α → β → Prop}
  {d e p w : ℕ} {ε : ℝ}

theorem Trial.check (h : Trial K R d p ε)
    (verify : ∀ y, Learns K (fun M => R M y) (fun _ => e) (fun _ => w)) :
    Checked K R (d+e) (p+w) ε := by
  obtain ⟨n,hn,G,hg,ht⟩ := h
  choose t hrun using ht
  let capped (i : Fin n) (M : Rank α) := (run (bits M) (clip (t i) d p)).out
  let test (M : Rank α) (y : β) := if R M y then some y else none
  let f (i : Fin n) (M : Rank α) := (capped i M).bind (test M)
  refine ⟨n,hn,f,?_,?_⟩
  · intro i
    have first : Learns K (capped i) (fun _ => d) (fun _ => p) :=
      ⟨clip (t i) d p,fun M _ => ⟨rfl,(fits_clip _ _ _).bounds _⟩⟩
    refine first.bind (e := fun _ => e) (q := fun _ => w) ?_
    rintro (_|y)
    · exact .pure none fun M hx => by simp [f,← hx.2]
    · apply (verify y).change (fun b => if b then some y else none) (fun _ hx => hx.1)
      · rintro M hx _ rfl
        simp [f,← hx.2,test]
      all_goals intros; exact le_rfl
  · intro M hM
    constructor
    · intro i y
      unfold f
      cases capped i M with
      | none => simp
      | some a =>
        simp only [Option.bind_some,test]
        split
        · intro he
          rw [← Option.some.inj he]
          assumption
        · simp
    · apply le_trans _ (hg M hM)
      apply pr_mono
      intro i hi hgood
      obtain ⟨hr,hd,hp⟩ := hrun i M ⟨hM,hgood⟩
      simp only [f,capped,clip_out,hd,hp,and_self,if_true,Option.bind_some,test,hr] at hi
      contradiction

variable [LinearOrder α] {M : Rank α} {C V B : Finset α}

theorem residual_iff (hd : Disjoint C V) :
    Residual M C V B ↔ B ⊆ V ∧ M.Indep (C ∪ B) ∧
      ∀ x ∈ V, x ∉ B → ¬M.Indep (insert x (C ∪ B)) := by
  constructor
  · intro h
    refine ⟨h.sub,h.ind,?_⟩
    intro x hx hout hi
    have hn : x ∉ C ∪ B := fun hm =>
      (mem_union.mp hm).elim (disjoint_right.mp hd hx) hout
    have hs := M.mono (insert_subset (mem_union_right C hx) (union_subset_union_right h.sub))
    rw [← h.eq,h.ind,hi,card_insert_of_notMem hn] at hs
    omega
  · rintro ⟨hs,hi,h⟩
    have he : M.r (C ∪ B ∪ V) = M.r (C ∪ B) := by
      apply flat_union
      intro x hx hj
      exact h x hx (fun he => hj.out (mem_union_right _ he)) (hj.add hi)
    rw [union_assoc,union_eq_right.mpr hs] at he
    exact ⟨hs,hi,he.symm⟩

theorem verify_basis (hd : Disjoint C V) (B : Finset α) :
    Learns K (fun M => Residual M C V B) (fun _ => 1) (fun _ => V.card+1) := by
  have extTests := learns_all (P := fun _ _ => 1)
    (f := fun x : V => fun M => M.Indep (insert x.val (C ∪ B)))
    (fun x => learns_indep K _)
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at extTests
  have tests := extTests.zip (U := fun M p => p = Residual M C V B) (learns_indep K (C ∪ B))
    (fun f i => B ⊆ V ∧ i ∧ ∀ x : V, x.val ∉ B → ¬f x) (by
      rintro M _ _ _ rfl rfl
      exact propext (by simp only [residual_iff hd,Subtype.forall]))
  simpa only [max_self] using tests

variable [Fintype α] {q m : ℕ} [NeZero q] [NeZero m]

theorem checked_basis (room : Room α q m) (hc : ∀ M, K M → M.Indep C)
    (hd : Disjoint C V) (hv : V.card ≤ m^3) :
    Checked K (fun M => Residual M C V) (basisRounds q*m+1)
      (basisQueries q*m^3+(V.card+1)) (basisError (Fintype.card α) q m) :=
  (fast_basis room hc hd hv).check (verify_basis hd)

end BatchMI.Efficient
#print axioms BatchMI.Efficient.checked_basis
