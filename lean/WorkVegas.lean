import WorkFallback

/-!
# Zero-error basis algorithms over Mathlib matroids

There is just one oracle bit, independence, per queried subset. The work cap
holds on every branch, including arbitrary answer strings. The tail and mean
statements count actual rounds on each fixed matroid.
-/
noncomputable section
namespace BatchMI
open Finset Efficient BatchMI.Efficient.Tree BatchMI.Finite
open scoped Classical

abbrev BasisTree (α : Type*) := Efficient.Tree α (Finset α)

def independenceBits {α : Type*} (M : Matroid α) (X : Finset α) : Bool :=
  decide (M.Indep (X : Set α))

theorem independenceBits_eq {α : Type*} (M : Matroid α) :
    independenceBits M = bits (toRank M) := by
  funext X
  simp [independenceBits,bits,toRank_iff]

variable {α : Type*} [Fintype α]

structure BasisVegas (B d p s : ℕ) (alg : Fin s → BasisTree α) : Prop where
  seed_pos : 0 < s
  confidence_pos : 0 < B
  all_branches : ∀ i, Fits (alg i) (d + Fintype.card α) p
  correct : ∀ (M : Matroid α) i, M.IsBase ((run (independenceBits M) (alg i)).out : Set α)
  high_probability : ∀ M,
    B * (univ.filter (fun i => d < (run (independenceBits M) (alg i)).rounds)).card ≤ s
  mean_rounds : ∀ M, (∑ i, (run (independenceBits M) (alg i)).rounds) ≤ s * (d+1)
  total_queries : ∀ M i, (run (independenceBits M) (alg i)).work ≤ p

structure GreedyVegas [LinearOrder α] (w : α → ℤ) (B d p s : ℕ) (alg : Fin s → BasisTree α)
    : Prop extends BasisVegas B d p s alg where
  prescribed : ∀ M i, (run (independenceBits M) (alg i)).out = greedy (toRank M) w

namespace Efficient
variable {B d p s : ℕ}

theorem count_tail (hs : 0 < s) (hb : 0 < B) (T : Fin s → ℕ)
    (h : pr (fun i => d < T i) ≤ 1/(B:ℝ)) :
    B * (univ.filter (fun i => d < T i)).card ≤ s := by
  rw [pr_def,Fintype.card_fin,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm] at h
  rw [filter_congr_decidable univ (fun i => d < T i) (fun _ => Classical.propDecidable _)] at h
  exact_mod_cast h

theorem count_mean (T : Fin s → ℕ) (h : ∀ i, T i ≤ d+B)
    (ht : B * (univ.filter (fun i => d < T i)).card ≤ s) :
    (∑ i, T i) ≤ s*(d+1) := by
  have he : (∑ i, T i) ≤ ∑ i, (d + if d < T i then B else 0) := by
    apply sum_le_sum
    intro i _
    split
    · exact h i
    · omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_comm _ B] at he
  rw [Nat.mul_succ]
  omega

variable [LinearOrder α]

theorem greedy_isBase (M : Matroid α) (w : α → ℤ) : M.IsBase (greedy (toRank M) w : Set α) := by
  have hc : (toRank M).Indep ∅ := by simp [Rank.Indep,(toRank M).zero]
  have h := ordered_basis (w := w) (V := univ) hc
  rw [ordered_ground,residual_iff (by simp)] at h
  simp only [empty_union,mem_univ,true_implies] at h
  refine ((toRank_iff M _).mp h.2.1).isBase_of_maximal ?_
  intro J hJ hs
  apply Set.Subset.antisymm hs
  intro x hx
  by_contra hn
  apply h.2.2 x hn
  apply (toRank_iff M _).mpr
  rw [coe_insert]
  exact hJ.subset (Set.insert_subset hx hs)

theorem to_vegas {w : α → ℤ}
    (h : Checked (fun _ => True) (fun M Y => Y = greedy M w) d p (1/(B:ℝ)))
    (hb : Fintype.card α+1 ≤ B) :
    ∃ (s : ℕ) (alg : Fin s → BasisTree α), GreedyVegas w B d (p+Fintype.card α) s alg := by
  have hB : 0 < B := by omega
  obtain ⟨s,hs,f,hf,hh⟩ := h
  choose t ht using hf
  obtain ⟨r,hr,hr'⟩ := fallback w
  let finish (b : Option (Option (Finset α))) := match b.join with
    | none => r
    | some A => Tree.leaf A
  have good (b) : Fits (finish b) (Fintype.card α) (Fintype.card α) := by
    unfold finish
    split
    · exact hr
    · trivial
  let alg (i : Fin s) := Tree.bind finish (clip (t i) d p)
  have fit (i) : Fits (alg i) (d+Fintype.card α) (p+Fintype.card α) :=
    fits_bind finish _ (fits_clip _ _ _) good
  have short (M : Rank α) (i) : (run (bits M) (clip (t i) d p)).out = some (f i M) := by
    obtain ⟨he,hd,hp⟩ := ht i M trivial
    rw [clip_out,if_pos ⟨hd,hp⟩,he]
  have exactAns (M : Matroid α) (i) : (run (independenceBits M) (alg i)).out = greedy (toRank M) w := by
    rw [independenceBits_eq]
    unfold alg
    rw [run_bind,short]
    cases he : f i (toRank M) with
    | none => exact hr' _
    | some y => exact (hh _ trivial).1 i y he
  have tail (M : Matroid α) :
      B * (univ.filter (fun i => d < (run (independenceBits M) (alg i)).rounds)).card ≤ s := by
    apply count_tail hs hB
    rw [independenceBits_eq]
    apply le_trans _ (hh (toRank M) trivial).2
    apply pr_mono
    intro i hi
    unfold alg at hi
    rw [run_bind,short] at hi
    cases hf' : f i (toRank M) with
    | none => rfl
    | some y =>
      rw [hf'] at hi
      change d < (run (bits (toRank M)) (clip (t i) d p)).rounds + 0 at hi
      exact ((not_lt_of_ge ((fits_clip (t i) d p).bounds (bits (toRank M))).1) (by simpa using hi)).elim
  refine ⟨s,alg,⟨⟨hs,hB,fit,?_,tail,?_,?_⟩,exactAns⟩⟩
  · intro M i
    rw [exactAns]
    exact greedy_isBase _ _
  · intro M
    exact count_mean _ (fun i => ((fit i).bounds _).1.trans (Nat.add_le_add_left
      (show Fintype.card α ≤ B by omega) _)) (tail M)
  · exact fun _ i => ((fit i).bounds _).2

end Efficient
end BatchMI
#print axioms BatchMI.Efficient.to_vegas
