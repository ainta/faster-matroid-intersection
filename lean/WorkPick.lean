import WorkQueries
import Mathlib.Data.Fintype.Perm

/-!
# A uniform vote using only intersection tests

Choose a fresh random permutation of the ambient ground set. The index of
the first hit can be computed by binary search. Swapping two elements gives
a bijection of the seeds witnessing equal winning probabilities.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

variable {α : Type*} [Fintype α] {X T : Finset α} {x y : α}

def number (π : Equiv.Perm α) (x : α) := (Fintype.equivFin α (π x)).val

theorem number_inj (π : Equiv.Perm α) : Function.Injective (number π) :=
  fun _ _ h => π.injective ((Fintype.equivFin α).injective (Fin.ext h))

theorem number_lt (π : Equiv.Perm α) (x : α) : number π x < Fintype.card α :=
  (Fintype.equivFin α (π x)).isLt

def pick (π : Equiv.Perm α) (X : Finset α) :=
  X.filter fun x => ∀ y ∈ X, number π x ≤ number π y

@[simp] theorem mem_pick {π : Equiv.Perm α} :
    x ∈ pick π X ↔ x ∈ X ∧ ∀ y ∈ X, number π x ≤ number π y := mem_filter

theorem pick_sub (π : Equiv.Perm α) (X : Finset α) : pick π X ⊆ X := filter_subset _ _

theorem pick_small (π : Equiv.Perm α) (X : Finset α) : (pick π X).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h1⟩ := mem_pick.mp hx
  obtain ⟨hy,h2⟩ := mem_pick.mp hy
  exact number_inj π (le_antisymm (h1 _ hy) (h2 _ hx))

theorem pick_nonempty (π : Equiv.Perm α) : (pick π X).Nonempty ↔ X.Nonempty := by
  refine ⟨fun h => h.mono (pick_sub _ _),fun h => ?_⟩
  obtain ⟨x,hx,hh⟩ := X.exists_min_image (number π) h
  exact ⟨x,mem_pick.mpr ⟨hx,hh⟩⟩

theorem pick_one (π : Equiv.Perm α) (h : X.Nonempty) : (pick π X).card = 1 :=
  le_antisymm (pick_small _ _) (card_pos.mpr ((pick_nonempty π).mpr h))

def firstNumber (π : Equiv.Perm α) (X : Finset α) :=
  if h : X.Nonempty then X.inf' h (number π) else Fintype.card α

theorem firstNumber_eq (π : Equiv.Perm α) (hx : x ∈ pick π X) :
    firstNumber π X = number π x := by
  obtain ⟨hx,hm⟩ := mem_pick.mp hx
  rw [firstNumber,dif_pos ⟨x,hx⟩]
  exact le_antisymm (inf'_le _ hx) (le_inf' _ _ hm)

theorem firstNumber_le (π : Equiv.Perm α) (X : Finset α) :
    firstNumber π X ≤ Fintype.card α := by
  rcases X.eq_empty_or_nonempty with rfl|h
  · simp [firstNumber]
  obtain ⟨x,hx⟩ := (pick_nonempty π).mpr h
  exact (firstNumber_eq π hx).le.trans (number_lt _ _).le

theorem pick_eq (π : Equiv.Perm α) (X : Finset α) :
    univ.filter (fun x => number π x = firstNumber π X) = pick π X := by
  ext x
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨fun h => ?_,fun hx => (firstNumber_eq π hx).symm⟩
  by_cases he : X.Nonempty
  · obtain ⟨y,hy⟩ := (pick_nonempty π).mpr he
    rwa [number_inj π (h.trans (firstNumber_eq π hy))]
  · rw [firstNumber,dif_neg he] at h
    exact ((number_lt π x).ne h).elim

theorem first_test (π : Equiv.Perm α) (X : Finset α) {i : ℕ} (hi : i ≤ Fintype.card α) :
    ¬Hits X (univ.filter fun x => number π x < i) ↔ i ≤ firstNumber π X := by
  by_cases he : X.Nonempty
  · rw [firstNumber,dif_pos he,le_inf'_iff]
    simp [Hits]
  · simp [not_nonempty_iff_eq_empty.mp he,Hits,firstNumber,hi]

theorem learn_pick {K : Rank α → Prop} {Z : Rank α → Finset α} {L : ℕ}
    (π : Equiv.Perm α) (h : Testable K Z) (hn : Fintype.card α < 2^L) :
    Learns K (fun M => pick π (Z M)) (fun _ => L) (fun _ => L) := by
  have hk : Learns K (fun M => firstNumber π (Z M)) (fun _ => L) (fun _ => L) := by
    apply binary (fun _ _ => firstNumber_le _ _) _ hn
    intro i hi
    apply (h (univ.filter fun x => number π x < i)).map Not
    rintro M _ _ rfl
    exact propext (first_test _ _ hi)
  apply hk.map (fun n => univ.filter fun x => number π x = n)
  rintro M _ _ rfl
  exact pick_eq _ _

variable [DecidableEq α]

def relabel (x y : α) : Equiv.Perm α ≃ Equiv.Perm α where
  toFun π := (Equiv.swap x y).trans π
  invFun π := (Equiv.swap x y).trans π
  left_inv π := by ext; simp
  right_inv π := by ext; simp

theorem chance_equal (hx : x ∈ X) (hy : y ∈ X) :
    pr (fun π => x ∈ pick π X) = pr (fun π => y ∈ pick π X) := by
  have hs (a : α) (ha : a ∈ X) : Equiv.swap x y a ∈ X := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  rw [← pr_equiv (relabel x y) (fun π => y ∈ pick π X)]
  apply pr_congr
  intro π
  simp only [mem_pick,hx,hy,true_and,number,relabel,Equiv.coe_fn_mk,
    Equiv.trans_apply,Equiv.swap_apply_right]
  exact ⟨fun h a ha => h _ (hs a ha),fun h a ha => by simpa using h _ (hs a ha)⟩

theorem chance_pick (hx : x ∈ X) :
    pr (fun π => x ∈ pick π X) = 1/(X.card : ℝ) := by
  have hp : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have h := avg_length X (fun π => pick π X) (fun π => pick_sub π X)
  rw [sum_congr rfl (fun y hy => chance_equal hy hx),sum_const,nsmul_eq_mul] at h
  simp only [pick_one _ ⟨x,hx⟩,Nat.cast_one,avg_const] at h
  exact (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact h.symm)

end BatchMI.Efficient
