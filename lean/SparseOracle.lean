import Parallel
import Finish

/-!
# Implementation of all sparse priority updates by small basis queries

An input specifies two finite matroid ranks and any fixed choice of a basis
for every restriction after an independent contraction. Basis answers may use
arbitrary tie rules. Queries repeatable on the same input can be cached.
-/
namespace BatchMI
open Finset

variable {α : Type*} [LinearOrder α]

structure Residual (M : Rank α) (C U B : Finset α) : Prop where
  sub : B ⊆ U
  ind : M.Indep (C ∪ B)
  eq : M.r (C ∪ B) = M.r (C ∪ U)

theorem Residual.size {M : Rank α} {C U B : Finset α} (h : Residual M C U B)
    (hd : Disjoint C U) : C.card + B.card = M.r (C ∪ U) := by
  rw [← h.eq,h.ind,card_union_of_disjoint (hd.mono_right h.sub)]

theorem residual_exists (M : Rank α) {C U : Finset α} (hi : M.Indep C) :
    ∃ B, Residual M C U B := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,subset_rfl,by simpa, rfl⟩
  | @insert x U hx ih =>
    obtain ⟨B,hB⟩ := ih
    have heq : M.r (C ∪ insert x B) = M.r (C ∪ insert x U) := by
      have he := spanning_union M (union_subset_union_right hB.sub) hB.eq {x}
      simpa [union_assoc] using he
    by_cases hj : Jump M (C ∪ B) x
    · exact ⟨insert x B,insert_subset_insert x hB.sub,by
        simpa only [union_insert] using hj.add hB.ind,heq⟩
    · refine ⟨B,Subset.trans hB.sub (subset_insert x U), hB.ind, ?_⟩
      rw [← heq,union_insert,flat_eq hj]

structure Device (α : Type*) [LinearOrder α] where
  M : Rank α
  pick : Finset α → Finset α → Finset α
  spec : ∀ C U : Finset α, M.Indep C → Disjoint C U → Residual M C U (pick C U)

theorem device_exists (M : Rank α) : ∃ D : Device α, D.M = M := by
  classical
  have h : ∀ C U, ∃ B, M.Indep C → Disjoint C U → Residual M C U B := by
    intro C U
    by_cases hi : M.Indep C
    · obtain ⟨B,hB⟩ := residual_exists (U := U) M hi
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨∅, fun h' _ => (hi h').elim⟩
  choose pick hp using h
  exact ⟨⟨M,pick,hp⟩,rfl⟩

abbrev World (α : Type*) [LinearOrder α] := Bool → Device α
abbrev BasisQuery (α : Type*) := Bool × Finset α × Finset α

def basisAccess (α : Type*) [LinearOrder α] (k : ℕ) :
    Access (World α) (BasisQuery α) (Finset α) where
  legal x q := (x q.1).M.Indep q.2.1 ∧ Disjoint q.2.1 q.2.2 ∧ q.2.2.card ≤ 2*k
  reply x q := (x q.1).pick q.2.1 q.2.2

variable {k p d l : ℕ} {K : World α → Prop} {i : Bool} {C U : Finset α}

def baseGoal (i : Bool) (C U : Finset α) (x : World α) (B : Finset α) :=
  Residual (x i).M C U B

theorem ask_basis (hp : 1 ≤ p) (hc : ∀ x, K x → (x i).M.Indep C)
    (hd : Disjoint C U) (hu : U.card ≤ 2*k) :
    (basisAccess α k).Solves p (baseGoal i C U) 1 K := by
  classical
  refine ⟨{(i,C,U)},by simpa,?_,?_⟩
  · intro x hx q hq
    obtain rfl := mem_singleton.mp hq
    exact ⟨hc x hx, hd,hu⟩
  · intro a _
    refine ⟨(a i).pick C U,?_⟩
    intro x hx
    have he : (x i).pick C U = (a i).pick C U := hx.2 (i,C,U) (mem_singleton_self _)
    rw [← he]
    exact (x i).spec C U (hc x hx.1) hd

theorem residual_merge {M : Rank α} {C A B V W Z : Finset α}
    (ha : Residual M C V A) (hb : Residual M C W B)
    (hz : Residual M C (A ∪ B) Z) : Residual M C (V ∪ W) Z := by
  refine ⟨hz.sub.trans (union_subset_union ha.sub hb.sub),hz.ind, hz.eq.trans ?_⟩
  have h := merge_rank M (union_subset_union_right ha.sub)
    (union_subset_union_right hb.sub) ha.eq hb.eq
  rw [show (C ∪ A) ∪ (C ∪ B) = C ∪ (A ∪ B) by
        rw [union_assoc, ← union_assoc A, union_comm A, union_assoc,← union_assoc C, union_idempotent],
      show (C ∪ V) ∪ (C ∪ W) = C ∪ (V ∪ W) by
        rw [union_assoc, ← union_assoc V, union_comm V, union_assoc,← union_assoc C, union_idempotent]] at h
  exact h

theorem split_two (U : Finset α) (h : U.card ≤ 2^(l+1)) :
    ∃ V W : Finset α, V ∪ W = U ∧ V.card ≤ 2^l ∧ W.card ≤ 2^l := by
  obtain ⟨V,hv,he⟩ := exists_subset_card_eq (min_le_left U.card (2^l))
  have hc := card_sdiff_add_card_eq_card hv
  rw [pow_succ] at h
  exact ⟨V,U \ V,union_sdiff_of_subset hv,by omega,by omega⟩

/-- A balanced merge tree actually runs as a parallel decision tree. -/
theorem solve_residual (hk : 1 ≤ k) (hc : ∀ x, K x → (x i).M.Indep C)
    (hd : Disjoint C U) (hu : U.card ≤ 2^l)
    (hr : ∀ x, K x → (x i).M.r (C ∪ U) ≤ C.card + k) :
    (basisAccess α k).Solves (2^l) (baseGoal i C U) (l+1) K := by
  induction l generalizing U with
  | zero =>
    apply ask_basis (by simp) hc hd
    simp only [pow_zero] at hu
    omega
  | succ l ih =>
    obtain ⟨V,W,rfl,hv,hw⟩ := split_two U hu
    obtain ⟨hdv,hdw⟩ := disjoint_union_right.mp hd
    have left := ih hdv hv (fun x hx => ((x i).M.mono
        (union_subset_union_right (subset_union_left (s₁ := V) (s₂ := W)))).trans (hr x hx))
    have right := ih hdw hw (fun x hx => ((x i).M.mono
        (union_subset_union_right (subset_union_right (s₁ := V) (s₂ := W)))).trans (hr x hx))
    have both := left.pair right
    rw [show 2^l+2^l=2^(l+1) by ring] at both
    rw [show l+1+1=1+(l+1) by omega]
    apply both.bind
    rintro ⟨A,B⟩
    let P : World α → Prop := fun x => K x ∧ baseGoal i C V x A ∧ baseGoal i C W x B
    by_cases hex : ∃ x, P x
    · obtain ⟨a,ha,hA,hB⟩ := hex
      change Residual _ _ _ _ at hA hB
      have hsize : (A ∪ B).card ≤ 2*k := by
        have ha1 := hA.size hdv
        have ha2 := hB.size hdw
        have hmax := hr a ha
        have hv' := (a i).M.mono (union_subset_union_right
            (subset_union_left (s₁ := V) (s₂ := W)) (s := C))
        have hw' := (a i).M.mono (union_subset_union_right
            (subset_union_right (s₁ := V) (s₂ := W)) (s := C))
        have := card_union_le A B
        omega
      have hdis : Disjoint C (A ∪ B) :=
        disjoint_union_right.mpr ⟨hdv.mono_right hA.sub,hdw.mono_right hB.sub⟩
      have hup : 1 ≤ 2^(l+1) := Nat.one_le_pow _ _ (by decide)
      have one := ask_basis (K := P) (i := i) hup (fun x hx => hc x hx.1) hdis hsize
      exact one.map id (fun _ hx _ hz => residual_merge hx.2.1 hx.2.2 hz)
    · exact Access.done ∅ (fun x hx => (hex ⟨x,hx⟩).elim)

variable [Fintype α]

def rankGoal (i : Bool) (Q : Finset α) (x : World α) (r : ℕ) := (x i).M.r Q = r

theorem solve_rank {Q : Finset α} (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hs : C ⊆ Q) (hc : ∀ x, K x → (x i).M.Indep C)
    (hr : ∀ x, K x → (x i).M.r Q ≤ C.card + k) :
    (basisAccess α k).Solves (2^l) (rankGoal i Q) (l+1) K := by
  have tree := solve_residual (i := i) hk hc (disjoint_sdiff (s := C) (t := Q))
    ((card_le_univ _).trans hn) (by rw [union_sdiff_of_subset hs]; exact hr)
  apply tree.map (fun B => C.card + B.card)
  intro x hx B hB
  have he := Residual.size hB disjoint_sdiff
  rw [union_sdiff_of_subset hs] at he
  exact he.symm

def greedyGoal (i : Bool) (w : α → ℤ) (x : World α) (B : Finset α) := greedy (x i).M w = B

theorem solve_greedy {w : α → ℤ}
    (h : ∀ Q, IsPrefix w Q →
      (basisAccess α k).Solves p (rankGoal i Q) d K) :
    (basisAccess α k).Solves (Fintype.card α * (p+p)) (greedyGoal i w) d K := by
  have run := Access.parallel (fun e =>
    (h (before w e) (prefix_before w e)).pair (h _ (prefix_insert_before w e)))
  apply run.map (fun f => univ.filter fun e => (f e).1 < (f e).2)
  intro x _ f hf
  unfold greedyGoal
  ext e
  obtain ⟨h1,h2⟩ := hf e
  unfold rankGoal at h1 h2
  simp [h1,h2]

/-- Compute a greedy basis from scratch in one layer of unrestricted-size
basis calls. A factor two in the allowed size is harmless. -/
theorem init_greedy (i : Bool) (w : α → ℤ) (K : World α → Prop) :
    (basisAccess α (Fintype.card α)).Solves (Fintype.card α*(1+1)) (greedyGoal i w) 1 K := by
  apply solve_greedy
  intro Q _
  have one := ask_basis (K := K) (U := Q) (k := Fintype.card α) (p := 1)
    (i := i) (C := ∅) le_rfl
    (fun x _ => by simp [Rank.Indep,(x i).M.zero]) (by simp) (by have := card_le_univ Q; omega)
  apply one.map Finset.card
  intro x _ B h
  change Residual _ _ _ _ at h
  have hh := h.size (by simp)
  simp at hh
  exact hh.symm

theorem sparse_greedy {w w' : α → ℤ} {X B : Finset α}
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hold : ∀ x, K x → greedyGoal i w x B)
    (hx : X.card ≤ k) (same : ∀ e, e ∉ X → w' e = w e) :
    (basisAccess α k).Solves (Fintype.card α*(2^l+2^l)) (greedyGoal i w') (l+1) K := by
  apply solve_greedy
  intro Q hQ
  apply solve_rank (C := B ∩ Q) hk hn inter_subset_right
  · intro x h
    have he := hold x h
    unfold greedyGoal at he
    rw [← he]
    exact (update_bound (x i).M same hQ).1
  · intro x h
    have he := hold x h
    unfold greedyGoal at he
    rw [← he]
    exact (update_bound (x i).M same hQ).2.trans (Nat.add_le_add_left hx _)

def bothGoal (p : α → ℕ) (x : World α) (AB : Finset α × Finset α) :=
  leftB (x false).M p = AB.1 ∧ rightB (x true).M p = AB.2

theorem init_pair (K : World α → Prop) :
    (basisAccess α (Fintype.card α)).Solves (4*Fintype.card α)
      (bothGoal (fun _ => 0)) 1 K := by
  have h := (init_greedy false (cost (fun _ => 0)) K).pair
    (init_greedy true (negBid (fun _ => 0)) K)
  rw [show Fintype.card α * (1+1) + Fintype.card α * (1+1) = 4 * Fintype.card α by ring] at h
  exact h

theorem sparse_pair {X : Finset α} {p : α → ℕ} {AB : Finset α × Finset α}
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hold : ∀ x, K x → bothGoal p x AB) (hx : X.card ≤ k) :
    (basisAccess α k).Solves (4*Fintype.card α*2^l) (bothGoal (bump p X)) (l+1) K := by
  have L := sparse_greedy (i := false) (w := cost p) (w' := cost (bump p X))
    (K := K) (B := AB.1) hk hn (fun x h => (hold x h).1) hx
      (fun e he => by simp [cost,bump,he])
  have R := sparse_greedy (i := true) (w := negBid p) (w' := negBid (bump p X))
    (K := K) (B := AB.2) hk hn (fun x h => (hold x h).2) hx
      (fun e he => by simp [negBid,bump,he])
  have h := L.pair R
  rw [show Fintype.card α * (2^l+2^l) + Fintype.card α * (2^l+2^l) =
    4*Fintype.card α*2^l by ring] at h
  exact h

/-- A gap certificate requires no knowledge of the optimum. -/
def Near (g : ℕ) (x : World α) (S : Finset α) : Prop :=
  (x false).M.Indep S ∧ (x true).M.Indep S ∧
    ∀ J, (x false).M.Indep J → (x true).M.Indep J → J.card ≤ S.card + g

/-- From a pair of known current bases, implement all remaining auction
steps. The parameter j counts how many update blocks are still available. -/
theorem auction_tree {m : ℕ} (hm : 0 < m) (hn : Fintype.card α ≤ m^4)
    (hl : Fintype.card α ≤ 2^l) (j : ℕ) {t : ℕ} {p : α → ℕ} {AB : Finset α × Finset α}
    (hb : ∀ x, K x → bothGoal p x AB)
    (hr : ∀ x, K x → Run (x false).M (x true).M m (m^3) t p)
    (hj : t+j = 2*m^2) :
    (basisAccess α (m^3)).Solves (4*Fintype.card α*2^l)
      (Near (2*m^3)) (j*(l+1)) K := by
  induction j using Nat.strong_induction_on generalizing K t p AB with
  | h j ih =>
    let D := (AB.1 \ AB.2).filter fun e => p e < 2*m
    have he : ∀ x, K x → active (x false).M (x true).M m p = D := by
      intro x h
      obtain ⟨h1,h2⟩ := hb x h
      unfold active D
      rw [h1,h2]
    by_cases stop : D.card < m^3
    · apply Access.done (AB.1 ∩ AB.2)
      intro x h
      have he' : common (x false).M (x true).M p = AB.1 ∩ AB.2 := by
        unfold common
        rw [(hb x h).1,(hb x h).2]
      rw [← he']
      obtain ⟨hi,hi'⟩ := common_indep (x false).M (x true).M p
      refine ⟨hi,hi',?_⟩
      intro J h1 h2
      have hh := (fourth_power _ _ hm hn (hr x h) (by rwa [he x h]) h1 h2).2
      omega
    obtain ⟨X,hx,hcard⟩ := exists_subset_card_eq (le_of_not_gt stop)
    have step : ∀ x, K x → Run (x false).M (x true).M m (m^3) (t+1) (bump p X) :=
      fun x h => Run.next (hr x h) (by rwa [he x h]) hcard
    cases j with
    | zero =>
      apply Access.done ∅
      intro x h
      have hbound := iterations _ _ (step x h)
      have ht : t+1 ≤ 2*m^2 := by
        apply le_of_mul_le_mul_right _ (show 0 < m^3 from pow_pos hm _)
        calc
          (t+1)*m^3 ≤ Fintype.card α*(2*m) := hbound
          _ ≤ m^4*(2*m) := Nat.mul_le_mul_right _ hn
          _ = 2*m^2*m^3 := by ring
      omega
    | succ j =>
      rw [Nat.succ_mul j (l+1)]
      apply (sparse_pair (k := m^3) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne'))
        hl hb hcard.le).bind
      intro AB'
      exact ih j (by omega) (t := t+1) (p := bump p X) (AB := AB')
        (fun _ h => h.2) (fun x h => step x h.1) (by omega)

end BatchMI
#print axioms BatchMI.solve_residual
#print axioms BatchMI.sparse_pair
#print axioms BatchMI.auction_tree
