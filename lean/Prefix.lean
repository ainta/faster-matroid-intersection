import SparseOracle
import Repair

/-! # Updating a dense order by balanced intervals

The known members of the current prefix in the old basis A are
contracted in C. Only F crosses from the prefix into a subproblem.
At most kappa elements have to be carried, where kappa is the largest
prefix rank deficit. Both children receive a basis of their own prefix.
-/

namespace BatchMI.Smooth
open Finset
variable {α : Type*} [LinearOrder α]
variable {M : Rank α} {A P C F U V F₀ Y₀ Q : Finset α}

structure Interval (M : Rank α) (A P Q C F : Finset α) : Prop where
  before : Disjoint P Q
  carry : Disjoint C F
  cover : C ∪ F ⊆ P
  rank : M.r (C ∪ F) = M.r P
  ind : M.Indep (C ∪ F)
  old : A ∩ P ⊆ C
  keep : M.Indep (C ∪ (A ∩ Q))

namespace Interval

theorem initial (hA : M.Indep A) (Q : Finset α) : Interval M A ∅ Q ∅ ∅ := by
  constructor <;> simp [Rank.Indep, M.zero]
  exact hA.subset inter_subset_left

theorem bound (H : Interval M A P Q C F) :
    F.card ≤ M.r P - (A ∩ P).card := by
  have hx := H.rank
  rw [H.ind,card_union_of_disjoint H.carry] at hx
  have hh := card_le_card H.old
  omega

theorem strong_bound [Fintype α] (H : Interval M A P Q C F)
    {w : α → ℤ} (hp : IsPrefix w P) (ha : M.Indep A) :
    F.card ≤ (greedy M w \ A).card := by
  have h := residual_prefix M w A P ha hp
  rw [ha.subset inter_subset_left] at h
  exact H.bound.trans h

theorem first (H : Interval M A P (U ∪ V) C F) :
    M.Indep (C ∪ (A ∩ U)) ∧ Disjoint (C ∪ (A ∩ U)) F := by
  have hfu : Disjoint F U :=
    H.before.mono (subset_union_right.trans H.cover) subset_union_left
  exact ⟨H.keep.subset (union_subset_union_right
    (inter_subset_inter Subset.rfl subset_union_left)), disjoint_union_left.mpr
      ⟨H.carry,hfu.symm.mono_left inter_subset_right⟩⟩

theorem second (H : Interval M A P (U ∪ V) C F)
    (hF : Residual M (C ∪ (A ∩ U)) F F₀) :
    M.Indep (C ∪ (A ∩ U) ∪ F₀) ∧ Disjoint (C ∪ (A ∩ U) ∪ F₀) (U \ A) := by
  have hpu : Disjoint P U := H.before.mono_right subset_union_left
  have hc : Disjoint C U := hpu.mono_left (subset_union_left.trans H.cover)
  have hf : Disjoint F₀ U := hpu.mono_left (hF.sub.trans (subset_union_right.trans H.cover))
  exact ⟨hF.ind,disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hc.mono_right sdiff_subset,disjoint_left.mpr
      (fun _ hi ht => (mem_sdiff.mp ht).2 (mem_inter.mp hi).1)⟩,hf.mono_right sdiff_subset⟩⟩

theorem left (H : Interval M A P (U ∪ V) C F)
    (hF : Residual M (C ∪ (A ∩ U)) F F₀) :
    Interval M A P U (C ∪ F₀) (F \ F₀) := by
  have he : C ∪ F₀ ∪ (F \ F₀) = C ∪ F := by
    rw [union_assoc,union_sdiff_of_subset hF.sub]
  constructor
  · exact H.before.mono_right subset_union_left
  · exact disjoint_union_left.mpr ⟨H.carry.mono_right sdiff_subset,
      disjoint_left.mpr (fun _ he hg => (mem_sdiff.mp hg).2 he)⟩
  · exact he.symm ▸ H.cover
  · rw [he,H.rank]
  · rw [he]; exact H.ind
  · exact H.old.trans subset_union_left
  rw [union_right_comm]
  exact hF.ind

theorem right (H : Interval M A P (U ∪ V) C F) (hUV : Disjoint U V)
    (hF : Residual M (C ∪ (A ∩ U)) F F₀)
    (hY : Residual M (C ∪ (A ∩ U) ∪ F₀) (U \ A) Y₀) :
    Interval M A (P ∪ U) V (C ∪ (A ∩ U)) (F₀ ∪ Y₀) := by
  have hu : (A ∩ U) ∪ (U \ A) = U := by
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  constructor
  · exact disjoint_union_left.mpr ⟨H.before.mono_right subset_union_right,hUV⟩
  · exact disjoint_union_right.mpr
      ⟨H.first.2.mono_right hF.sub,
        (H.second hF).2.mono subset_union_left hY.sub⟩
  · rw [← union_assoc,union_right_comm C (A ∩ U),union_assoc]
    exact union_subset_union ((union_subset_union_right hF.sub).trans H.cover)
      (union_subset inter_subset_right (hY.sub.trans sdiff_subset))
  · rw [← union_assoc,hY.eq,spanning_union M (union_subset_union_right hF.sub) hF.eq,
      union_right_comm C (A ∩ U),union_assoc,hu,spanning_union M H.cover H.rank]
  · rw [← union_assoc]; exact hY.ind
  · rw [inter_union_distrib_left]
    exact union_subset_union H.old Subset.rfl
  rw [union_assoc,← inter_union_distrib_left]
  exact H.keep

theorem child_sizes (H : Interval M A P (U ∪ V) C F)
    (hF : Residual M (C ∪ (A ∩ U)) F F₀)
    (hY : Residual M (C ∪ (A ∩ U) ∪ F₀) (U \ A) Y₀) :
    (F \ F₀).card + (F₀ ∪ Y₀).card = F.card + Y₀.card ∧
    F₀.card + Y₀.card ≤ M.r (P ∪ U) - (A ∩ (P ∪ U)).card := by
  have hd : Disjoint F₀ Y₀ := (H.second hF).2.mono subset_union_right hY.sub
  have hd' : Disjoint U (∅ : Finset α) := by simp
  have hh : Interval M A P (U ∪ ∅) C F := by
    rw [union_empty]
    exact ⟨H.before.mono_right subset_union_left,H.carry,H.cover,H.rank,H.ind,H.old,
      H.first.1⟩
  have hb := (hh.right hd' hF hY).bound
  rw [card_union_of_disjoint hd] at hb ⊢
  rw [← add_assoc, card_sdiff_add_card_eq_card hF.sub]
  exact ⟨rfl,hb⟩

end Interval
end BatchMI.Smooth

#print axioms BatchMI.Smooth.Interval.strong_bound
#print axioms BatchMI.Smooth.Interval.left
#print axioms BatchMI.Smooth.Interval.right
#print axioms BatchMI.Smooth.Interval.child_sizes
