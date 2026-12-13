import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel matroid intersection, the combinatorial core

The elements of the finite type α are ordered only for deterministic tie breaking.
Matroids are presented by finite rank functions. The marginal form of the
rank axioms below is equivalent to the usual rank axioms. No properties of the
two input matroids besides these axioms are assumed.

No oracle machine, running-time bound or randomized basis algorithm is formalized here.
-/

namespace BatchMI
open Finset

/-- Finite matroid rank in the diminishing-returns presentation. -/
structure Rank (α : Type*) where
  r : Finset α → ℕ
  zero : r ∅ = 0
  mono : Monotone r
  unit : ∀ [DecidableEq α] (U : Finset α) (e : α), r (insert e U) ≤ r U + 1
  diminishing : ∀ [DecidableEq α] {U V : Finset α} {e : α},
    U ⊆ V → r V < r (insert e V) → r U < r (insert e U)

variable {α : Type*} [LinearOrder α]

def Rank.Indep (M : Rank α) (S : Finset α) : Prop := M.r S = S.card

theorem add_rank_le (M : Rank α) (S T : Finset α) :
    M.r (S ∪ T) ≤ M.r S + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [union_insert, card_insert_of_notMem he]
    have := M.unit (S ∪ T) e
    omega

theorem rank_le_sdiff (M : Rank α) (S T : Finset α) :
    M.r T ≤ M.r S + (T \ S).card := by
  apply le_trans _ (add_rank_le M S (T \ S))
  apply M.mono
  intro e he
  by_cases h : e ∈ S
  · exact mem_union.mpr (.inl h)
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨he,h⟩))

theorem rank_le_card (M : Rank α) (S : Finset α) : M.r S ≤ S.card := by
  simpa [M.zero] using add_rank_le M ∅ S

theorem Rank.Indep.subset {M : Rank α} {T S : Finset α}
    (hs : M.Indep S) (h : T ⊆ S) : M.Indep T := by
  have h1 := rank_le_sdiff M T S
  have h2 := card_sdiff_add_card_eq_card h
  have h3 := rank_le_card M T
  unfold Rank.Indep at *
  omega


/-- A subset of equal rank still spans after adjoining any other set. -/
theorem spanning_union (M : Rank α) {A B : Finset α} (h : A ⊆ B)
    (heq : M.r A = M.r B) (Z : Finset α) : M.r (A ∪ Z) = M.r (B ∪ Z) := by
  induction Z using Finset.induction_on with
  | empty => simpa
  | @insert e Z _ ih =>
    rw [union_insert,union_insert]
    have hu : A ∪ Z ⊆ B ∪ Z := union_subset_union_left h
    have hl := M.mono (insert_subset_insert e hu)
    have he := M.mono (subset_insert e (A ∪ Z))
    have hbound := M.unit (B ∪ Z) e
    by_cases ht : M.r (B ∪ Z) < M.r (insert e (B ∪ Z))
    · have := M.diminishing hu ht
      omega
    · omega

/-- An internal merge can discard all elements except the two child bases. -/
theorem merge_rank (M : Rank α) {A B U V : Finset α} (ha : A ⊆ U) (hb : B ⊆ V)
    (hra : M.r A = M.r U) (hrb : M.r B = M.r V) :
    M.r (A ∪ B) = M.r (U ∪ V) := by
  rw [spanning_union M ha hra,union_comm U,spanning_union M hb hrb,union_comm V]

/-- Contracting a known independent C, on sets disjoint from C, can be
implemented by adding C to each independence query. -/
theorem contract_test (M : Rank α) {C T : Finset α} (hC : M.Indep C)
    (hd : Disjoint C T) : M.r (C ∪ T) - M.r C = T.card ↔ M.Indep (C ∪ T) := by
  have h := M.mono (subset_union_left (s₁ := C) (s₂ := T))
  unfold Rank.Indep at *
  rw [card_union_of_disjoint hd]
  omega

variable [Fintype α]

def before (w : α → ℤ) (y : α) : Finset α :=
  univ.filter fun x => w x < w y ∨ (w x = w y ∧ x < y)

@[simp] theorem mem_before {w : α → ℤ} {x y : α} :
    x ∈ before w y ↔ w x < w y ∨ (w x = w y ∧ x < y) := by
  simp [before]

def IsPrefix (w : α → ℤ) (P : Finset α) : Prop :=
  ∀ y ∈ P, before w y ⊆ P

theorem prefix_before (w : α → ℤ) (e : α) : IsPrefix w (before w e) := by
  intro y hy x hx
  rw [mem_before] at *
  rcases hx with hx | ⟨hx,hxy⟩ <;> rcases hy with hy | ⟨hy,hye⟩
  · exact Or.inl (lt_trans hx hy)
  · exact Or.inl (hx.trans_eq hy)
  · exact Or.inl (hx.trans_lt hy)
  · exact Or.inr ⟨hx.trans hy, lt_trans hxy hye⟩

theorem prefix_insert_before (w : α → ℤ) (e : α) :
    IsPrefix w (insert e (before w e)) := by
  intro y hy x hx
  apply mem_insert.mpr
  right
  rcases mem_insert.mp hy with h | h
  · subst y
    exact hx
  · exact prefix_before w e y h hx

theorem last_item (w : α → ℤ) {P : Finset α} (hP : P.Nonempty) :
    ∃ e ∈ P, ∀ x ∈ P, x = e ∨ x ∈ before w e := by
  obtain ⟨y, hy, hmax⟩ := P.exists_max_image w hP
  let T := P.filter (fun x => w x = w y)
  have hT : T.Nonempty := ⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩
  let e := T.max' hT
  have he : e ∈ T := max'_mem T hT
  obtain ⟨heP, heq⟩ := mem_filter.mp he
  refine ⟨e, heP, ?_⟩
  intro x hx
  by_cases hxe : x = e
  · exact Or.inl hxe
  right
  rw [mem_before, heq]
  rcases (hmax x hx).eq_or_lt with h | h
  · have hxt : x ∈ T := mem_filter.mpr ⟨hx, h⟩
    exact Or.inr ⟨h,lt_of_le_of_ne (le_max' T x hxt) hxe⟩
  · exact Or.inl h

/-- Compute the greedy set by all prefix ranks. -/
def greedy (M : Rank α) (w : α → ℤ) : Finset α :=
  univ.filter fun e => M.r (before w e) < M.r (insert e (before w e))

@[simp] theorem mem_greedy {M : Rank α} {w : α → ℤ} {e : α} :
    e ∈ greedy M w ↔ M.r (before w e) < M.r (insert e (before w e)) := by
  simp [greedy]

theorem greedy_prefix (M : Rank α) (w : α → ℤ) (P : Finset α)
    (hP : IsPrefix w P) :
    M.Indep (greedy M w ∩ P) ∧ M.r P = (greedy M w ∩ P).card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      simp [Rank.Indep, M.zero]
    obtain ⟨e,he,hlast⟩ := last_item w h
    have hp : P.erase e = before w e := by
      ext x
      rw [mem_erase]
      constructor
      · rintro ⟨hne,hx⟩
        exact (hlast x hx).resolve_left hne
      · intro hx
        refine ⟨?_,hP e he hx⟩
        intro heq
        subst x
        simp at hx
    obtain ⟨hi, hr⟩ := ih (P.erase e) (erase_ssubset he) (hp ▸ prefix_before w e)
    rw [hp] at hi hr
    have hPe : P = insert e (before w e) := by rw [← hp, insert_erase he]
    rw [hPe]
    by_cases hb : e ∈ greedy M w
    · rw [inter_insert_of_mem hb,card_insert_of_notMem (by simp)]
      have hm := mem_greedy.mp hb
      have hs := M.diminishing (inter_subset_right (s₁ := greedy M w)) hm
      have hu := M.unit (before w e) e
      have hu' := M.unit (greedy M w ∩ before w e) e
      unfold Rank.Indep at *
      rw [card_insert_of_notMem (by simp)]
      omega
    · rw [inter_insert_of_notMem hb]
      have hm := M.mono (subset_insert e (before w e))
      rw [mem_greedy] at hb
      exact ⟨hi, by omega⟩

theorem greedy_indep (M : Rank α) (w : α → ℤ) : M.Indep (greedy M w) := by
  simpa using (greedy_prefix M w univ (by intro _ _; exact subset_univ _)).1

/-- Deleting changed items identifies a prefix in the old order. -/
theorem match_prefix {w w' : α → ℤ} {X Q : Finset α}
    (same : ∀ e, e ∉ X → w' e = w e) (hQ : IsPrefix w' Q) :
    ∃ P, IsPrefix w P ∧ ∀ e, e ∉ X → (e ∈ P ↔ e ∈ Q) := by
  rcases (Q \ X).eq_empty_or_nonempty with hem | hne
  · refine ⟨∅, by simp [IsPrefix], ?_⟩
    intro e he
    have hn : e ∉ Q := by
      intro h
      have : e ∈ Q \ X := mem_sdiff.mpr ⟨h, he⟩
      simp [hem] at this
    simp [hn]
  obtain ⟨e,he,hlast⟩ := last_item w hne
  obtain ⟨heQ, heX⟩ := mem_sdiff.mp he
  refine ⟨insert e (before w e), prefix_insert_before w e, ?_⟩
  intro x hx
  rw [mem_insert]
  constructor
  · rintro (rfl | h)
    · exact heQ
    · apply hQ e heQ
      rw [mem_before, same x hx, same e heX]
      exact mem_before.mp h
  · intro h
    exact hlast x (mem_sdiff.mpr ⟨h,hx⟩)

/-- The new ingredient. Contract all old basis elements that lie in Q.
The residual rank on Q is at most the number of items whose weights changed. -/
theorem update_bound (M : Rank α) {w w' : α → ℤ} {X Q : Finset α}
    (same : ∀ e, e ∉ X → w' e = w e) (hQ : IsPrefix w' Q) :
    M.Indep (greedy M w ∩ Q) ∧ M.r Q ≤ (greedy M w ∩ Q).card + X.card := by
  refine ⟨(greedy_indep M w).subset inter_subset_left, ?_⟩
  obtain ⟨P, hP, hm⟩ := match_prefix same hQ
  have hpq : (P \ Q) ∪ (Q \ P) ⊆ X := by
    intro e h
    by_contra hx
    rcases mem_union.mp h with h | h
    · exact (mem_sdiff.mp h).2 ((hm e hx).mp (mem_sdiff.mp h).1)
    · exact (mem_sdiff.mp h).2 ((hm e hx).mpr (mem_sdiff.mp h).1)
  have hd : Disjoint (P \ Q) (Q \ P) := by
    rw [disjoint_left]
    intro e hp hq
    exact (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have hc := card_le_card hpq
  rw [card_union_of_disjoint hd] at hc
  have hs : greedy M w ∩ P ⊆ (greedy M w ∩ Q) ∪ (P \ Q) := by
    intro e he
    obtain ⟨heb,hep⟩ := mem_inter.mp he
    by_cases heq : e ∈ Q
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨heb,heq⟩))
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hep,heq⟩))
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := rank_le_sdiff M P Q
  have h3 := (greedy_prefix M w P hP).2
  omega

/-- A retained item stays selected if its predecessor set shrinks. -/
theorem retain (M : Rank α) {w w' : α → ℤ} {e : α}
    (he : e ∈ greedy M w) (h : before w' e ⊆ before w e) :
    e ∈ greedy M w' :=
  mem_greedy.mpr (M.diminishing h (mem_greedy.mp he))

def cost (p : α → ℕ) (e : α) : ℤ := ↑(p e / 2)
def negBid (p : α → ℕ) (e : α) : ℤ := -↑((p e + 1) / 2)
def bump (p : α → ℕ) (X : Finset α) (e : α) := p e + if e ∈ X then 1 else 0

variable (M N : Rank α)

def leftB (p : α → ℕ) := greedy M (cost p)
def rightB (p : α → ℕ) := greedy N (negBid p)
def common (p : α → ℕ) := leftB M p ∩ rightB N p
def active (H : ℕ) (p : α → ℕ) :=
  (leftB M p \ rightB N p).filter fun e => p e < 2*H

def Good (H : ℕ) (p : α → ℕ) : Prop :=
  (∀ e, p e ≤ 2*H) ∧ ∀ e ∈ rightB N p, e ∉ leftB M p → p e = 0

/-- The two updates change weights only in the selected batch. -/
theorem batch_prefixes {p : α → ℕ} {X Q : Finset α} :
    (IsPrefix (cost (bump p X)) Q →
      M.Indep (leftB M p ∩ Q) ∧ M.r Q ≤ (leftB M p ∩ Q).card + X.card) ∧
    (IsPrefix (negBid (bump p X)) Q →
      N.Indep (rightB N p ∩ Q) ∧ N.r Q ≤ (rightB N p ∩ Q).card + X.card) := by
  constructor
  · exact update_bound M (fun e he => by simp [cost, bump, he])
  · exact update_bound N (fun e he => by simp [negBid, bump, he])

theorem good_bump {H : ℕ} {p : α → ℕ} {X : Finset α}
    (hg : Good M N H p) (hx : X ⊆ active M N H p) :
    Good M N H (bump p X) := by
  have hl : ∀ e ∈ leftB M p, cost (bump p X) e = cost p e →
      e ∈ leftB M (bump p X) := by
    intro e he heq
    apply retain M he
    intro y hy
    rw [mem_before, heq] at hy
    rw [mem_before]
    have hc : cost p y ≤ cost (bump p X) y := by unfold cost bump; omega
    rcases hy with h | ⟨h,hye⟩
    · exact Or.inl (hc.trans_lt h)
    · rcases hc.eq_or_lt with h' | h'
      · exact Or.inr ⟨h'.trans h,hye⟩
      · exact Or.inl (h'.trans_eq h)
  have hr : ∀ e ∈ rightB N (bump p X), negBid (bump p X) e = negBid p e →
      e ∈ rightB N p := by
    intro e he heq
    apply retain N he
    intro y hy
    rw [mem_before] at hy
    rw [mem_before, heq]
    have hc : negBid (bump p X) y ≤ negBid p y := by unfold negBid bump; omega
    rcases hy with h | ⟨h,hye⟩
    · exact Or.inl (hc.trans_lt h)
    · rcases hc.eq_or_lt with h' | h'
      · exact Or.inr ⟨h'.trans h,hye⟩
      · exact Or.inl (h'.trans_eq h)
  constructor
  · intro e
    by_cases he : e ∈ X
    · have := (mem_filter.mp (hx he)).2
      simp only [bump, if_pos he]
      omega
    · simpa [bump, he] using hg.1 e
  · intro e her hel
    by_cases he : e ∈ X
    · obtain ⟨heL,heR⟩ := mem_sdiff.mp (mem_filter.mp (hx he)).1
      have h1 : cost (bump p X) e ≠ cost p e := fun h => hel (hl e heL h)
      have h2 : negBid (bump p X) e ≠ negBid p e := fun h => heR (hr e her h)
      simp only [cost, negBid, bump, if_pos he] at h1 h2
      omega
    · have heR := hr e her (by simp [negBid,bump,he])
      have heL : e ∉ leftB M p := fun h => hel (hl e h (by simp [cost,bump,he]))
      simpa [bump,he] using hg.2 e heR heL

def low (p : α → ℕ) (j : ℕ) := univ.filter fun e => p e ≤ 2*j+1
def high (p : α → ℕ) (j : ℕ) := univ.filter fun e => 2*j+1 ≤ p e
def layer (p : α → ℕ) (S : Finset α) (j : ℕ) := S.filter fun e => p e = 2*j+1

theorem low_prefix (p : α → ℕ) (j : ℕ) : IsPrefix (cost p) (low p j) := by
  intro e he x hx
  simp only [low,mem_filter,mem_univ,true_and] at he ⊢
  simp only [mem_before,cost] at hx
  omega

theorem high_prefix (p : α → ℕ) (j : ℕ) : IsPrefix (negBid p) (high p j) := by
  intro e he x hx
  simp only [high,mem_filter,mem_univ,true_and] at he ⊢
  simp only [mem_before,negBid] at hx
  omega

theorem common_indep (p : α → ℕ) :
    M.Indep (common M N p) ∧ N.Indep (common M N p) :=
  ⟨(greedy_indep M (cost p)).subset inter_subset_left,
   (greedy_indep N (negBid p)).subset inter_subset_right⟩

/-- The covering certificate works for any common independent set J. -/
theorem certificate {p : α → ℕ} {H j : ℕ} (hg : Good M N H p) (hj : j < H)
    {J : Finset α} (hm : M.Indep J) (hn : N.Indep J) :
    J.card ≤ (common M N p).card + (active M N H p).card +
      (layer p (common M N p) j).card := by
  have hcov : J ⊆ (J ∩ low p j) ∪ (J ∩ high p j) := by
    intro e he
    simp [he,low,high]
    omega
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 : (J ∩ low p j).card ≤ (leftB M p ∩ low p j).card := by
    rw [← (hm.subset (inter_subset_left (s₂ := low p j))), leftB,
        ← (greedy_prefix M _ _ (low_prefix p j)).2]
    exact M.mono inter_subset_right
  have h3 : (J ∩ high p j).card ≤ (rightB N p ∩ high p j).card := by
    rw [← (hn.subset (inter_subset_left (s₂ := high p j))), rightB,
        ← (greedy_prefix N _ _ (high_prefix p j)).2]
    exact N.mono inter_subset_right
  let L := leftB M p ∩ low p j
  let R := rightB N p ∩ high p j
  have hu : L ∪ R ⊆ common M N p ∪ active M N H p := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨hel,hep⟩ := mem_inter.mp he
      by_cases her : e ∈ rightB N p
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hel,her⟩))
      · have := (mem_filter.mp hep).2
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hel,her⟩, by omega⟩))
    · obtain ⟨her,hep⟩ := mem_inter.mp he
      have hel : e ∈ leftB M p := by
        by_contra h
        have := hg.2 e her h
        have := (mem_filter.mp hep).2
        omega
      exact mem_union.mpr (.inl (mem_inter.mpr ⟨hel,her⟩))
  have hi : L ∩ R ⊆ layer p (common M N p) j := by
    intro e he
    obtain ⟨hl,hr⟩ := mem_inter.mp he
    obtain ⟨hel,hlo⟩ := mem_inter.mp hl
    obtain ⟨her,hhi⟩ := mem_inter.mp hr
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hel,her⟩,
      le_antisymm (mem_filter.mp hlo).2 (mem_filter.mp hhi).2⟩
  have h4 := (card_le_card hu).trans (card_union_le _ _)
  have h5 := card_le_card hi
  have h6 := card_union_add_card_inter L R
  change (J ∩ low p j).card ≤ L.card at h2
  change (J ∩ high p j).card ≤ R.card at h3
  omega

omit [Fintype α] in
theorem thin_layer (p : α → ℕ) (S : Finset α) {H : ℕ} (hh : 0 < H) :
    ∃ j < H, (layer p S j).card ≤ S.card / H := by
  have hd : (↑(range H) : Set ℕ).PairwiseDisjoint (layer p S) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro e hei hej
    have hi := (mem_filter.mp hei).2
    have hj := (mem_filter.mp hej).2
    omega
  have hu : (range H).biUnion (layer p S) ⊆ S := by
    intro e he
    obtain ⟨j,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  have hsum := card_le_card hu
  rw [card_biUnion hd] at hsum
  obtain ⟨j,hj,hmin⟩ := (range H).exists_min_image (fun i => (layer p S i).card)
    ⟨0, mem_range.mpr hh⟩
  refine ⟨j,mem_range.mp hj,(Nat.le_div_iff_mul_le hh).mpr ?_⟩
  have hmul : (∑ _i ∈ range H, (layer p S j).card) ≤
      ∑ i ∈ range H, (layer p S i).card := sum_le_sum hmin
  simpa [Nat.mul_comm] using hmul.trans hsum

def mass (p : α → ℕ) := ∑ e, p e

theorem mass_bump (p : α → ℕ) (X : Finset α) :
    mass (bump p X) = mass p + X.card := by
  simp only [mass,bump,sum_add_distrib]
  congr 1
  rw [← sum_filter, filter_mem_eq_inter]
  simp

/-- Any sequence of legal batches. No assumption on which legal batch is used. -/
inductive Run (H k : ℕ) : ℕ → (α → ℕ) → Prop where
  | start : Run H k 0 (fun _ => 0)
  | next {t : ℕ} {p : α → ℕ} {X : Finset α} :
      Run H k t p → X ⊆ active M N H p → X.card = k → Run H k (t+1) (bump p X)

theorem run_invariants {H k t : ℕ} {p : α → ℕ} (hr : Run M N H k t p) :
    Good M N H p ∧ mass p = t*k := by
  induction hr with
  | start => simp [Good, mass]
  | @next t p X _ hx hcard ih =>
    refine ⟨good_bump M N ih.1 hx, ?_⟩
    rw [mass_bump,ih.2,hcard,Nat.add_mul,Nat.one_mul]

theorem iterations {H k t : ℕ} {p : α → ℕ} (hr : Run M N H k t p) :
    t*k ≤ Fintype.card α * (2*H) := by
  obtain ⟨hg,hm⟩ := run_invariants M N hr
  rw [← hm]
  simpa [mass] using (sum_le_card_nsmul univ p (2*H) (fun e _ => hg.1 e))

/-- If still active, a legal next batch always exists. -/
theorem can_step {H k t : ℕ} {p : α → ℕ} (hr : Run M N H k t p)
    (ha : k ≤ (active M N H p).card) :
    ∃ X : Finset α, X ⊆ active M N H p ∧ X.card = k ∧
      Run M N H k (t+1) (bump p X) := by
  obtain ⟨X,hx,hc⟩ := exists_subset_card_eq ha
  exact ⟨X,hx,hc,Run.next hr hx hc⟩

/-- Every stopped execution produces a common independent set S.
Its gap against *any* comparator J is bounded by k - 1 + floor(|S| / H). -/
theorem stopped {H k t : ℕ} {p : α → ℕ} (hh : 0 < H)
    (hr : Run M N H k t p) (hs : (active M N H p).card < k) :
    t*k ≤ Fintype.card α * (2*H) ∧
    M.Indep (common M N p) ∧ N.Indep (common M N p) ∧
    ∀ J, M.Indep J → N.Indep J →
      J.card ≤ (common M N p).card + (k-1) + (common M N p).card / H := by
  obtain ⟨h1,h2⟩ := common_indep M N p
  refine ⟨iterations M N hr,h1,h2,?_⟩
  intro J hm hn
  obtain ⟨j,hj,hl⟩ := thin_layer p (common M N p) hh
  have hc := certificate M N (run_invariants M N hr).1 hj hm hn
  omega


/-- Pure arithmetic for choosing H=m and k=m^3 where 1 ≤ m and n ≤ m^4.
The first bound counts updates and the second counts single augmentations. -/
theorem fourth_power {m t : ℕ} {p : α → ℕ} (hm : 0 < m)
    (hn : Fintype.card α ≤ m^4)
    (hr : Run M N m (m^3) t p) (hs : (active M N m p).card < m^3)
    {J : Finset α} (hJ : M.Indep J) (hJ' : N.Indep J) :
    t ≤ 2*m^2 ∧ J.card - (common M N p).card ≤ 2*m^3 := by
  obtain ⟨hb,_,_,hg⟩ := stopped M N hm hr hs
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < m^3 from pow_pos hm _)
    calc
      t * m^3 ≤ Fintype.card α * (2*m) := hb
      _ ≤ m^4 * (2*m) := Nat.mul_le_mul_right _ hn
      _ = 2*m^2 * m^3 := by ring
  · have hcard : (common M N p).card ≤ m*m^3 := by
      calc
        _ ≤ Fintype.card α := card_le_univ _
        _ ≤ m^4 := hn
        _ = _ := by ring
    have hdiv : (common M N p).card / m ≤ m^3 := Nat.div_le_of_le_mul hcard
    have := hg J hJ hJ'
    omega

end BatchMI

#print axioms BatchMI.batch_prefixes
#print axioms BatchMI.can_step
#print axioms BatchMI.stopped

#print axioms BatchMI.merge_rank
#print axioms BatchMI.contract_test
#print axioms BatchMI.fourth_power
