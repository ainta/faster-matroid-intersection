import CubeTrace

/-!
# Deterministic coordinates of the greedy basis

Every orthant has positive probability in the limit. Hence a
zero-variance bit must be a loop or a coloop. In this case its
interactions vanish already on every finite grid, in both directions.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite Scores
open scoped Classical

theorem prob_below (z : ℝ) :
    Tendsto (fun N => pr (fun u : Draw N => noise u < z)) fine (𝓝 (Real.sigmoid z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => by
    rw [Real.dist_eq]
    exact cdf (fun _ => id) (fun _ h => h.le)) fine_mesh

variable {α : Type*} [Fintype α] [LinearOrder α] {δ : ℝ}

theorem orthant_pos (hd : 0 < δ) (x y : α → ℝ) (b : α → Prop)
    (P : (α → ℝ) → Prop) {r : ℝ}
    (hp : ∀ u, (∀ j, u j < y j ↔ b j) → P u)
    (hl : Tendsto (fun N => pr (fun o => P (independent_noise (scores N δ x) o))) fine (𝓝 r)) :
    0 < r := by
  let z j := (y j-x j)/δ
  let p j := if b j then Real.sigmoid (z j) else 1 - Real.sigmoid (z j)
  let W (N : ℕ) (j : α) (t : Draw N) := noise t < z j ↔ b j
  have hh (j : α) : Tendsto (fun N => pr (W N j)) fine (𝓝 (p j)) := by
    by_cases h : b j
    · simpa only [p,W,h,if_true,iff_true] using prob_below (z j)
    simp only [p,W,h,if_false,iff_false,pr_not]
    exact tendsto_const_nhds.sub (prob_below (z j))
  have hn : 0 < ∏ j, p j := by
    apply prod_pos
    intro j _
    unfold p
    split
    · exact Real.sigmoid_pos _
    exact sub_pos.mpr (Real.sigmoid_lt_one _)
  apply hn.trans_le
  apply le_of_tendsto_of_tendsto (tendsto_finsetProd univ fun j _ => hh j) hl
  apply Eventually.of_forall
  intro N
  dsimp only
  rw [← pr_all (W N)]
  apply pr_mono
  intro o ho
  apply hp
  intro j
  apply Iff.trans _ (show noise (o j) < z j ↔ b j from ho j)
  simp only [independent_noise,scores,z,lt_div_iff₀ hd]
  constructor <;> intro a <;> linarith

variable (M : Rank α) (hd : 0 < δ) (x : α → ℝ) (i : α)
include hd in
theorem inclusion_pos {y : α → ℝ} (hy : i ∈ chosen M y) : 0 < prob M δ x i := by
  refine orthant_pos hd x y (fun j => j ≠ i) (fun u => i ∈ chosen M u) ?_ (to_prob M δ x i)
  intro u h
  exact stay M hy (le_of_not_gt fun h' => (h i).mp h' rfl) (fun j hj => ((h j).mpr hj).le)

include hd in
theorem exclusion_pos {y : α → ℝ} (hy : i ∉ chosen M y) : 0 < 1 - prob M δ x i := by
  refine orthant_pos hd x y (fun j => j = i) (fun u => i ∉ chosen M u) ?_ ?_
  · intro u h hu
    exact hy (stay M hu ((h i).mpr rfl).le fun j hj => le_of_not_gt fun h' => hj ((h j).mp h'))
  simp only [pr_not]
  exact tendsto_const_nhds.sub (to_prob M δ x i)

include hd in
theorem constant_of_zero (h : ¬0 < varBit (prob M δ x i)) (y z : α → ℝ) :
    i ∈ chosen M y ↔ i ∈ chosen M z := by
  have hs (u v : α → ℝ) (hu : i ∈ chosen M u) : i ∈ chosen M v := by
    by_contra hv
    exact h (mul_pos (inclusion_pos M hd x i hu) (exclusion_pos M hd x i hv))
  exact ⟨hs y z,hs z y⟩

theorem same_of_constant (hc : ∀ y z, i ∈ chosen M y ↔ i ∈ chosen M z)
    {u v : α → ℝ} (he : ∀ j, j ≠ i → u j = v j) :
    chosen M u = chosen M v := by
  have hu (a b : α → ℝ) (h : a i ≤ b i) (ha : ∀ j, j ≠ i → a j = b j) :
      chosen M b = chosen M a := by
    apply eq_of_subset_of_card_le _ (by simp [chosen,greedy_size])
    intro j hj
    by_contra hn
    have hi : j = i := mem_singleton.mp (single M h ha (mem_sdiff.mpr ⟨hj,hn⟩))
    subst j
    exact hn ((hc b a).mp hj)
  rcases le_total (u i) (v i) with h|h
  · exact (hu u v h he).symm
  exact hu v u h (fun j hj => (he j hj).symm)

theorem zero_influence (hc : ∀ y z, i ∈ chosen M y ↔ i ∈ chosen M z)
    (δ : ℝ) (N : ℕ) (j : α) :
    influence M N δ x i j = 0 ∧ influence M N δ x j i = 0 := by
  let z := scores N δ x
  have he (u v : α → Draw N) : bits M z u i = bits M z v i :=
    congrArg flag (propext (hc _ _))
  have hs (u v : α → Draw N) : bits M z u j = bits M z (Product.patch {i} u v) j := by
    unfold bits
    rw [same_of_constant M i hc (u:=independent_noise z u)
      (v:=independent_noise z (Product.patch {i} u v)) (fun l hl => by
        simp [independent_noise,Product.patch,hl])]
  constructor
  · unfold influence Product.cost
    rw [show (fun v : (α → Draw N) × (α → Draw N) =>
        (bits M z v.1 i - bits M z (Product.patch {j} v.1 v.2) i)^2) = (fun _ => 0)
      from funext (fun v => by rw [he v.1 (Product.patch {j} v.1 v.2)]; simp)]
    simp
  unfold influence Product.cost
  simp only [show scores N δ x = z from rfl,← hs,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,avg_const,zero_div]

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.constant_of_zero
#print axioms BatchMI.Smooth.Logistic.zero_influence
