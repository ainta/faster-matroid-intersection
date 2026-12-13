import WorkCost
import SparseOracle

/-! Nested restrictions in any specified priority order and adaptive
binary search for the last accepted restriction. -/
noncomputable section
namespace BatchMI.Efficient
open Finset
open scoped Classical

variable {α : Type*} {K : Rank α → Prop} {n L : ℕ}

/-- Locate a number by threshold tests, spending at most one query per bit. -/
theorem binary {k : Rank α → ℕ} (hk : ∀ M, K M → k M ≤ n)
    (test : ∀ i, i ≤ n → Learns K (fun M => i ≤ k M) (fun _ => 1) (fun _ => 1))
    (hn : n < 2^L) :
    Learns K k (fun _ => L) (fun _ => L) := by
  suffices aux : ∀ (l a : ℕ) (D : Rank α → Prop), (∀ M, D M → K M) →
      (∀ M, D M → a ≤ k M ∧ k M < a+2^l) →
      Learns D k (fun _ => l) (fun _ => l) from
    aux L 0 K (fun _ h => h) (fun M hM => ⟨by omega,by simpa using (hk M hM).trans_lt hn⟩)
  intro l
  induction l with
  | zero =>
    intro a D _ hb
    exact .pure a fun M hM => by have := hb M hM; simp at this; omega
  | succ l ih =>
    intro a D hd hb
    by_cases h : a+2^l ≤ n
    · rw [Nat.add_comm l 1]
      refine ((test _ h).restrict hd).bind (e := fun _ => l) (q := fun _ => l) ?_
      intro z
      apply ih (if z then a+2^l else a) _ (fun M hM => hd M hM.1)
      intro M hM
      have hh := hb M hM.1
      rw [pow_succ] at hh
      rw [hM.2]
      split <;> omega
    · apply (ih a D hd (fun M hM => ⟨(hb M hM).1,(hk M (hd M hM)).trans_lt
        (lt_of_not_ge h)⟩)).bound <;> intros <;> omega

variable [LinearOrder α] [Fintype α] {w : α → ℤ} {C V X Y : Finset α} {M : Rank α}

def Initial (w : α → ℤ) (V X : Finset α) :=
  X ⊆ V ∧ ∀ y ∈ X, ∀ x ∈ V, x ∈ before w y → x ∈ X

theorem Initial.self (w : α → ℤ) (V : Finset α) : Initial w V V :=
  ⟨subset_rfl,fun _ _ _ h _ => h⟩

theorem Initial.compare (h : Initial w V X) (g : Initial w V Y) (hc : X.card ≤ Y.card) :
    X ⊆ Y := by
  by_contra hn
  obtain ⟨x,hx,hny⟩ := not_subset.mp hn
  have h' : ¬Y ⊆ X := fun hy => hn (eq_of_subset_of_card_le hy hc).symm.subset
  obtain ⟨y,hy,hnx⟩ := not_subset.mp h'
  have hx' : x ∉ before w y := fun hb => hny (g.2 y hy x (h.1 hx) hb)
  have hy' : y ∉ before w x := fun hb => hnx (h.2 x hx y (g.1 hy) hb)
  have hne : x ≠ y := by rintro rfl; contradiction
  simp only [mem_before] at hx' hy'
  grind

theorem initial_exists (w : α → ℤ) (V : Finset α) (n : ℕ) :
    ∃ X, Initial w V X ∧ X.card = min n V.card := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : V.card ≤ n
    · exact ⟨_,Initial.self w V,(min_eq_right h).symm⟩
    obtain ⟨e,he,hm⟩ := last_item w (card_pos.mp (by omega : 0 < V.card))
    obtain ⟨X,hx,hc⟩ := ih (V.erase e) (erase_ssubset he)
    have := card_erase_add_one he
    refine ⟨X,⟨hx.1.trans (erase_subset _ _),?_⟩,by omega⟩
    intro y hy x hv hxy
    obtain ⟨hne,hyv⟩ := mem_erase.mp (hx.1 hy)
    apply hx.2 y hy x _ hxy
    refine mem_erase.mpr ⟨?_,hv⟩
    intro heq
    subst x
    have := prefix_before w e y ((hm y hyv).resolve_left hne) hxy
    simp at this

def take (w : α → ℤ) (V : Finset α) (n : ℕ) := (initial_exists w V n).choose

theorem take_initial (w : α → ℤ) (V : Finset α) (n : ℕ) : Initial w V (take w V n) :=
  (initial_exists w V n).choose_spec.1

@[simp] theorem card_take (w : α → ℤ) (V : Finset α) (n : ℕ) :
    (take w V n).card = min n V.card := (initial_exists w V n).choose_spec.2

theorem take_sub (w : α → ℤ) (V : Finset α) (n : ℕ) : take w V n ⊆ V :=
  (take_initial w V n).1

theorem take_mono (w : α → ℤ) (V : Finset α) : Monotone (take w V) :=
  fun _ _ h => (take_initial _ _ _).compare (take_initial w V _) (by simp; omega)

@[simp] theorem take_zero (w : α → ℤ) (V : Finset α) : take w V 0 = ∅ :=
  card_eq_zero.mp (by simp)

@[simp] theorem take_full (w : α → ℤ) (V : Finset α) : take w V V.card = V :=
  eq_of_subset_of_card_le (take_sub _ _ _) (by simp)

/-- Adjacent prefix lengths differ by a single new element. -/
theorem take_succ (w : α → ℤ) (h : n < V.card) :
    ∃ x ∈ V, x ∉ take w V n ∧ take w V (n+1) = insert x (take w V n) := by
  have hs := take_mono w V (Nat.le_succ n)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (take w V (n+1) \ take w V n).card = 1 by
    rw [card_sdiff_of_subset hs,card_take,card_take]; omega)
  have hx' := mem_sdiff.mp (hx.symm ▸ mem_singleton_self x :
    x ∈ take w V (n+1) \ take w V n)
  exact ⟨x,take_sub _ _ _ hx'.1,hx'.2,by
    simpa only [hx,singleton_union] using (sdiff_union_of_subset hs).symm⟩

def stop (M : Rank α) (C V : Finset α) (w : α → ℤ) :=
  Nat.findGreatest (fun i => M.Indep (C ∪ take w V i)) V.card

theorem stop_le : stop M C V w ≤ V.card := Nat.findGreatest_le _

theorem stop_ind (hc : M.Indep C) : M.Indep (C ∪ take w V (stop M C V w)) :=
  Nat.findGreatest_spec (Nat.zero_le V.card) (P := fun i => M.Indep (C ∪ take w V i))
    (by simpa)

theorem le_stop {i : ℕ} (hi : i ≤ V.card) (h : M.Indep (C ∪ take w V i)) :
    i ≤ stop M C V w := Nat.le_findGreatest hi h

theorem stop_next (h : stop M C V w < V.card) :
    ¬M.Indep (C ∪ take w V (stop M C V w + 1)) :=
  fun he => (Nat.lt_irrefl _) (le_stop h he)

theorem stop_lt (hc : M.Indep C) (hv : ¬M.Indep (C ∪ V)) :
    stop M C V w < V.card := by
  refine lt_of_le_of_ne stop_le fun h => hv ?_
  simpa [h] using (stop_ind (w := w) (V := V) hc)

theorem learn_stop (w : α → ℤ) (hv : V.card < 2^L) (hc : ∀ M, K M → M.Indep C) :
    Learns K (fun M => stop M C V w) (fun _ => L) (fun _ => L) := by
  apply binary (fun _ _ => stop_le) _ hv
  intro i hi
  apply (learns_indep K (C ∪ take w V i)).map id
  intro M hM y hy
  rw [id,hy]
  exact propext ⟨le_stop hi,fun h => (stop_ind (hc M hM)).subset
    (union_subset_union_right (take_mono w V h))⟩

end BatchMI.Efficient
