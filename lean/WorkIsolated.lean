import WorkLuck

/-! Certifying simultaneous deletions from the unmarked votes. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {A α : Type*} [DecidableEq α] {b : ℕ} {f Z : A → Finset α} {z : Fin b → A}
  {R S W : Finset α} {x : α} {i : Fin b}

@[simp] theorem mem_isolated :
    i ∈ isolated f Z R S z ↔
    Hits (f (z i)) R ∧ ¬Hits (Z (z i)) (rivals (f ∘ z) S i) := by simp [isolated]

def detached (f Z : A → Finset α) (W : Finset α) (z : Fin b → A) :=
  (isolated f Z W W z).biUnion (f ∘ z)

theorem from_kept (hf : Thin f) (hi : i ∈ isolated f Z W W z) (hx : x ∈ f (z i)) : x ∈ W := by
  obtain ⟨y,hy,hw⟩ := (mem_isolated.mp hi).1
  rwa [card_le_one.mp (hf _) x hx y hy]

theorem detached_card (hf : Thin f) (hs : ∀ a, f a ⊆ Z a) (W : Finset α) (z : Fin b → A) :
    (detached f Z W z).card = (isolated f Z W W z).card := by
  have hd : (↑(isolated f Z W W z) : Set (Fin b)).PairwiseDisjoint (f ∘ z) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro x hx hx'
    apply (mem_isolated.mp hi).2
    exact ⟨x,hs _ hx,mem_rivals.mpr ⟨from_kept hf hj hx',j,hne.symm,hx'⟩⟩
  have he (i : Fin b) (hi : i ∈ isolated f Z W W z) : ((f ∘ z) i).card = 1 := by
    obtain ⟨x,hx,_⟩ := (mem_isolated.mp hi).1
    exact le_antisymm (hf _) (one_le_card.mpr ⟨x,hx⟩)
  rw [detached,card_biUnion hd,sum_congr rfl he]
  simp

theorem detached_witness (hf : Thin f) (hs : ∀ a, f a ⊆ Z a) (hx : x ∈ detached f Z W z) :
    ∃ a, x ∈ Z a ∧ ¬Hits (Z a) ((detached f Z W z).erase x) := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  refine ⟨z i,hs _ hx,?_⟩
  rintro ⟨y,hy,hy'⟩
  obtain ⟨hne,hm⟩ := mem_erase.mp hy'
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hm
  have hij : j ≠ i := by
    rintro rfl
    exact hne (card_le_one.mp (hf _) y hj' x hx)
  exact (mem_isolated.mp hi).2 ⟨y,hy,mem_rivals.mpr ⟨from_kept hf hj hj',j,hij,hj'⟩⟩

theorem guaranteed (hf : Thin f) (hs : ∀ a, f a ⊆ Z a) (h1 : R ∩ observed f z ⊆ W)
    (h2 : W ⊆ S) (hm : Many f Z R S z) : b ≤ 128*(detached f Z W z).card := by
  rw [detached_card hf hs]
  refine le_trans hm (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨⟨x,hx,hx'⟩,hn⟩ := mem_isolated.mp hi
  refine mem_isolated.mpr ⟨⟨x,hx,h1 (mem_inter.mpr ⟨hx',mem_observed.mpr ⟨i,hx⟩⟩)⟩,?_⟩
  rintro ⟨y,hy,hr⟩
  obtain ⟨hy',hh⟩ := mem_rivals.mp hr
  exact hn ⟨y,hy,mem_rivals.mpr ⟨h2 hy',hh⟩⟩

end BatchMI.Efficient

namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V G U H : Finset α}
  {q m : ℕ} [NeZero q] {z : Panel α q m}

/-- The first component consists of certified direct deletions. The second
contains certified frequent elements to be added to the running group. -/
def Finds (C V : Finset α) (q m : ℕ) [NeZero q] (M : Rank α)
    (y : Finset α × Finset α) :=
  Safe M C V y.1 ∧ y.2 ⊆ V ∧ ∀ x ∈ y.2, 1/(price m:ℝ) ≤ freq q m M C V x

def Useful (q m : ℕ) [NeZero q] (M : Rank α) (C V G : Finset α)
    (y : Finset α × Finset α) :=
  uncovered q m M C V G ≤ 1/16 ∨ m^2 ≤ 128*y.1.card ∨ m^2 ≤ 128*y.2.card ∨
  1/128 ≤ mass (ballot (q := q) (m := m) M C V G) y.2

def direct (M : Rank α) (C V G : Finset α) (z : Panel α q m) (U : Finset α) :=
  detached (ballot M C V G) (source M C V) (observed (ballot M C V G) z \ U) z

theorem direct_ok (hc : M.Indep C) (hd : Disjoint C V) (z : Panel α q m) (U : Finset α) :
    Safe M C V (direct M C V G z U) := by
  apply direct_safe (q := q) (m := m) hc hd
  intro x hx
  obtain ⟨a,ha,hn⟩ := detached_witness ballot_thin ballot_source hx
  exact ⟨a.1,ha,hn⟩

theorem gains (hc : M.Indep C) (hd : Disjoint C V)
    (hu : Classified q m 512 C V (observed (ballot M C V G) z) M U)
    (hh : Classified q m 65536 C V (observed (ballot M C V G) z) M H) :
    Finds C V q m M (direct M C V G z U,H) ∧
    (Lucky M C V G z → Useful q m M C V G (direct M C V G z U,H)) := by
  refine ⟨⟨direct_ok hc hd z U,hh.1.trans (observed_sub z),hh.2.2⟩,?_⟩
  rintro (hl|hl|hl)
  · exact Or.inl hl
  · right; left
    apply guaranteed ballot_thin ballot_source _ _ hl
    · intro x hx
      obtain ⟨hn,hx⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hx,fun hm => mem_compl.mp hn (mem_stock.mpr (hu.2.2 x hm))⟩
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_compl.mpr (fun hm => hn (hu.2.1 x hx (mem_stock.mp hm)))
  · have hs : stock q m 65536 M C V ∩ observed (ballot M C V G) z ⊆ H := by
      intro x hx
      obtain ⟨hx',hx⟩ := mem_inter.mp hx
      exact hh.2.1 x hx (mem_stock.mp hx')
    exact Or.inr (Or.inr (hl.imp (fun h => h.trans (Nat.mul_le_mul_left _ (card_le_card hs)))
      (fun h => h.trans (mass_mono _ hs))))

end BatchMI.Efficient
#print axioms BatchMI.Efficient.gains
