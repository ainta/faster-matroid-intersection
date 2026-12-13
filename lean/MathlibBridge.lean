import Finish
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Relating the finite rank formulation to Mathlib's matroid API

Elements outside a matroid's ground set act as loops. When both grounds are
the whole finite type, this is exactly the usual common-ground formulation.
-/
namespace BatchMI
open Finset

variable {α : Type*}

private theorem finiteRank (M : Matroid α) (U : Finset α) :
    M.eRk (U : Set α) ≠ ⊤ :=
  Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite U.finite_toSet)

noncomputable def toRank (M : Matroid α) : Rank α where
  r U := (M.eRk (U : Set α)).toNat
  zero := by simp [M.eRk_empty]
  mono := by
    intro U V h
    exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h)) (finiteRank M V)
  unit := by
    intro _ U e
    have hh : M.eRk (U : Set α) + 1 ≠ ⊤ := by simp [finiteRank M U]
    have h := ENat.toNat_le_toNat (M.eRk_insert_le_add_one e (U : Set α)) hh
    rw [ENat.toNat_add (finiteRank M U) (by simp),ENat.toNat_one] at h
    rwa [Finset.coe_insert]
  diminishing := by
    intro _ U V e huv h
    have sub : (U : Set α) ⊆ (V : Set α) := Finset.coe_subset.mpr huv
    have hu : (U : Set α) ⊆ (↑(insert e U) : Set α) ∩ (V : Set α) :=
       Set.subset_inter (Finset.coe_subset.mpr (subset_insert e U)) sub
    have hv : (↑(insert e V) : Set α) ⊆ (↑(insert e U) : Set α) ∪ (V : Set α) := by
      rw [Finset.coe_insert,Finset.coe_insert]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hxe | hxv
      · subst x
        exact Or.inl (Set.mem_insert e _)
      · exact Or.inr hxv
    have lhs := (add_le_add (M.eRk_mono hu) (M.eRk_mono hv)).trans
      (M.eRk_inter_add_eRk_union_le _ _)
    have hm := ENat.toNat_le_toNat lhs (by
      simp [finiteRank M V])
    rw [ENat.toNat_add (finiteRank M U) (finiteRank M (insert e V)),
        ENat.toNat_add (finiteRank M (insert e U)) (finiteRank M V)] at hm
    omega

theorem toRank_iff (M : Matroid α) (T : Finset α) :
    (toRank M).Indep T ↔ M.Indep (T : Set α) := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite T.finite_toSet,
      Set.encard_coe_eq_coe_finsetCard]
  change (M.eRk (T : Set α)).toNat = T.card ↔ _
  constructor
  · intro h
    rw [← h, ENat.natCast_toNat (finiteRank M T)]
  · intro h
    simp [h]

/-- A direct specialization to two arbitrary Mathlib matroids. -/
theorem exact_mathlib [LinearOrder α] [Fintype α] (M N : Matroid α) {m : ℕ}
    (hm : 0 < m) (hn : Fintype.card α ≤ m^4) :
    (∃ t u T, Execution (toRank M) (toRank N) m t u T) ∧
    ∀ t u T, Execution (toRank M) (toRank N) m t u T →
      M.Indep (T : Set α) ∧ N.Indep (T : Set α) ∧
      (∀ J : Finset α, M.Indep (J : Set α) → N.Indep (J : Set α) → J.card ≤ T.card) ∧
      t ≤ 2*m^2 ∧ u ≤ 2*m^3 := by
  refine ⟨execution_exists _ _ hm,?_⟩
  intro t u T h
  obtain ⟨hi,hj,hmax,ht,hu⟩ := exact_and_counts hm hn h
  exact ⟨(toRank_iff M T).mp hi, (toRank_iff N T).mp hj,
    fun J h1 h2 => hmax J ((toRank_iff M J).mpr h1) ((toRank_iff N J).mpr h2),
    ht,hu⟩

end BatchMI

#print axioms BatchMI.exact_mathlib
