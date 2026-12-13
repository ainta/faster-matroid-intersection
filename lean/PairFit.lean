import Boundary

/-! # Existence of a predictor on one pair for any new scores

Costs are expected Hamming distances. The perturbation entering the
bound is the expected number of actual bit changes on the pair.
-/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite Bits
open scoped Classical
variable {α S : Type*} [LinearOrder α] [Fintype α] [Fintype S] [Nonempty S]

omit [Fintype S] [Nonempty S] in
theorem beats_rev (z : α → S → ℝ) {i j : α} (hne : i ≠ j) :
    beats z j i = fun o => ¬ beats z i j o := by
  funext o
  apply propext
  let v := order (independent_noise z o)
  change j ∈ before v i ↔ i ∉ before v j
  constructor
  · intro h h'
    have ht := prefix_before v i j h h'
    simp at ht
  intro h
  exact mem_before.mpr ((comparable_scores hne v).resolve_left (mt mem_before.mpr h))

def fixed_cost (M : Rank α) (z : α → S → ℝ) (i : α) (b : Prop) :=
  dist (event M z i) (point b)
def win_cost (M : Rank α) (z : α → S → ℝ) (i j : α) :=
  dist (event M z i) (beats z i j)
def moved_cost (M : Rank α) (z y : α → S → ℝ) (i : α) :=
  dist (event M y i) (event M z i)

def fits (M : Rank α) (z : α → S → ℝ) (i j : α) (d : ℝ) :=
  (∃ b c : Prop, fixed_cost M z i b + fixed_cost M z j c ≤ d) ∨
    win_cost M z i j + win_cost M z j i ≤ d

theorem background_fit (M : Rank α) (z : α → S → ℝ) (a : α → S)
    {i j : α} (hne : i ≠ j) :
    let u := event M z i
    let v := event M z j
    let f := fixbit M z i j a i
    let g := fixbit M z i j a j
    fits M z i j (dist u f + dist v g + 2*miss f g) := by
  intro u v f g
  rcases frozen_dichotomy M z a hne with h|h
  · right
    unfold win_cost
    rw [beats_rev z hne]
    have hh := winner f g (beats z i j) h
    let r := beats z i j
    change dist u r + dist v (fun o => ¬r o) ≤ _
    have hn : 0 ≤ miss f g := avg_nonneg fun _ => abs_nonneg _
    change dist f r + dist g (fun o => ¬r o) = _ at hh
    linarith only [hn,hh,triangle u f r,triangle v g (fun o => ¬r o)]
  obtain ⟨b,c,hu⟩ := independent f g h
  left
  refine ⟨b,c,?_⟩
  change dist u (point b) + dist v (point c) ≤ _
  linarith only [hu,triangle u f (point b),triangle v g (point c)]

omit [Nonempty S] in
theorem fits_mono {M : Rank α} {z : α → S → ℝ} {i j : α} {d e : ℝ}
    (h : fits M z i j d) (he : d ≤ e) : fits M z i j e := by
  rcases h with ⟨b,c,h⟩|h
  · exact .inl ⟨b,c,h.trans he⟩
  exact .inr (h.trans he)

theorem fit_pair (M : Rank α) (z y : α → S → ℝ) (A : Network α)
    (ha : dominates A (bits M z)) {i j : α} (hne : i ≠ j) :
    fits M y i j (10*(A.out {i,j} i + A.out {i,j} j) +
      4*(moved_cost M z y i + moved_cost M z y j)) := by
  let x := event M z i
  let w := event M z j
  let u := event M y i
  let v := event M y j
  let s := A.out {i,j} i + A.out {i,j} j
  obtain ⟨h₁,h₂⟩ := cross_estimate M z A ha hne
  change var (total x w) ≤ 2*s at h₁
  change Product.cost (fun o => flag (x o)) (univ \ {i,j}) +
    Product.cost (fun o => flag (w o)) (univ \ {i,j}) ≤ s at h₂
  have hs : 0 ≤ s := add_nonneg (A.out_nn _ _) (A.out_nn _ _)
  change fits M y i j (10*s + 4*(dist u x + dist v w))
  rcases count_bound x w with ⟨b,h⟩|h
  · left
    refine ⟨b,b,?_⟩
    change dist u (point b) + dist v (point b) ≤ _
    linarith only [h,h₁,hs,triangle u x (point b),triangle v w (point b),
      dist_nn u x,dist_nn v w]
  obtain ⟨a,hh⟩ := Bits.select {i,j} x w u v
  apply fits_mono (background_fit M y a hne)
  apply hh.trans
  linarith only [h,h₁,h₂]

theorem fit_single (M : Rank α) (z y : α → S → ℝ) (i : α) :
    ∃ b : Prop, fixed_cost M y i b ≤
      2*Frame.variance_row (Law.uniform _) (bits M z) i + moved_cost M z y i := by
  obtain ⟨b,hb⟩ := best (event M z i)
  refine ⟨b,?_⟩
  simp only [Frame.variance_row,Law.uniform_mean]
  change dist (event M y i) (point b) ≤
    2*(pr (event M z i)*(1-pr (event M z i))) + dist (event M y i) (event M z i)
  linarith only [hb,triangle (event M y i) (event M z i) (point b)]

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.fit_pair
#print axioms BatchMI.Smooth.Scores.fit_single
