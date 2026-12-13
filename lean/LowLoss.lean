import Entropy

/-! # Finding pairs directly from the endpoint potential

Logarithmic losses come in two orientations. If a pair has low loss
in both orientations then each endpoint can have only this one partner.
We charge every nonmatching edge by its length and two vertex charges.
-/
noncomputable section
namespace BatchMI.Smooth.Frame
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (E : Frame α)

theorem rate_nn : 0 ≤ rate α :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by simp))

theorem distance_sym (s : Bool) (i j : α) :
    E.distance s i j = E.distance s j i := by
  unfold distance
  exact sum_congr rfl fun _ _ => by ring

theorem three_edges (s : Bool) (i j k l : α) :
    E.distance s k l ≤ 3*(E.distance s i k + E.distance s i j + E.distance s j l) := by
  simp only [distance,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  let a := E.y s k x-E.y s i x
  let b := E.y s i x-E.y s j x
  let c := E.y s j x-E.y s l x
  have hh := add_nonneg (sq_nonneg (a-b)) (add_nonneg (sq_nonneg (b-c)) (sq_nonneg (a-c)))
  unfold a b c at hh
  linarith only [hh]

def bias (s : Bool) (i : α) := E.phi s i - E.phi (!s) i
def loss (s : Bool) (i j : α) :=
  rate α * E.fare s i j + E.phi s i - E.phi (!s) j
def gap (s : Bool) (i j : α) :=
  2*rate α * E.distance s i j + E.bias s i + E.bias s j

theorem exp_loss (s : Bool) (i j : α) :
    Real.exp (-E.loss s i j) =
      Real.exp (-rate α*E.fare s i j)*E.total (rate α) (!s) j / E.total (rate α) s i := by
  unfold loss phi
  rw [show -(rate α*E.fare s i j + Real.log (E.total (rate α) s i) -
      Real.log (E.total (rate α) (!s) j)) =
      -rate α*E.fare s i j+Real.log (E.total (rate α) (!s) j) -
        Real.log (E.total (rate α) s i) from by ring,
    Real.exp_sub,Real.exp_add,Real.exp_log (E.total_pos _ _ _),
    Real.exp_log (E.total_pos _ _ _)]

theorem loss_sum (s : Bool) (i : α) :
    ∑ j, Real.exp (-E.loss s i j) ≤ 1 := by
  simp only [E.exp_loss,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one (E.total_pos _ _ _)).mpr (E.potential s i)

theorem loss_nn (s : Bool) (i j : α) : 0 ≤ E.loss s i j := by
  have h := (single_le_sum (f:=fun j => Real.exp (-E.loss s i j))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans (E.loss_sum s i)
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp h)

theorem gap_sym (s : Bool) (i j : α) : E.gap s i j = E.gap s j i := by
  rw [gap,gap,E.distance_sym s i j]
  ring

theorem gap_eq (s : Bool) {i j : α} (h : i ≠ j) :
    E.gap s i j = E.loss s i j + E.loss s j i := by
  simp only [gap,bias,loss,fare,h,h.symm,if_false,E.distance_sym s j i]
  ring

theorem gap_nn (s : Bool) {i j : α} (h : i ≠ j) : 0 ≤ E.gap s i j := by
  rw [E.gap_eq s h]
  exact add_nonneg (E.loss_nn _ _ _) (E.loss_nn _ _ _)

def pair (s : Bool) (i j : α) := i ≠ j ∧ E.gap s i j < 1/2

theorem pair_sym {s : Bool} {i j : α} (h : E.pair s i j) : E.pair s j i :=
  ⟨h.1.symm, (E.gap_sym s j i).trans_lt h.2⟩

theorem pair_heavy {s : Bool} {i j : α} (h : E.pair s i j) :
    1/2 < Real.exp (-E.loss s i j) := by
  have h₁ := h.2
  rw [E.gap_eq s h.1] at h₁
  linarith [E.loss_nn s j i,Real.add_one_le_exp (-E.loss s i j)]

theorem pair_unique {s : Bool} {i j k : α} (hj : E.pair s i j) (hk : E.pair s i k) :
    j=k := by
  by_contra h
  let f := fun j => Real.exp (-E.loss s i j)
  have ht : f k ≤ ∑ x ∈ univ.erase j, f x :=
    single_le_sum (f:=f) (fun _ _ => (Real.exp_pos _).le)
      (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)
  have hu : ∑ x, f x ≤ 1 := E.loss_sum s i
  rw [← add_sum_erase _ _ (mem_univ j)] at hu
  have h₁ : 1/2 < f j := E.pair_heavy hj
  have h₂ : 1/2 < f k := E.pair_heavy hk
  linarith

def price (s : Bool) (i k : α) :=
  if i=k then (1:ℝ) else 8*rate α*E.distance s i k + E.bias s i + E.bias s k

theorem price_eq (s : Bool) {i k : α} (h : i ≠ k) :
    E.price s i k = E.gap s i k + 6*rate α*E.distance s i k := by
  rw [price,if_neg h,gap]
  ring

theorem price_ge (s : Bool) {i k : α} (h : i ≠ k) :
    E.gap s i k ≤ E.price s i k := by
  rw [E.price_eq s h]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) rate_nn) (E.dist_nn _ _ _))

noncomputable def toll (s : Bool) (i : α) :=
  univ.inf' (univ_nonempty_iff.mpr ⟨i⟩) (E.price s i)

theorem toll_min (s : Bool) (i k : α) : E.toll s i ≤ E.price s i k :=
  inf'_le _ (mem_univ _)

theorem toll_eq (s : Bool) (i : α) : ∃ k, E.toll s i = E.price s i k := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_inf' (s:=univ) (univ_nonempty_iff.mpr ⟨i⟩) (E.price s i)
  exact ⟨k,hk⟩

theorem toll_nn (s : Bool) (i : α) : 0 ≤ E.toll s i := by
  obtain ⟨k,hk⟩ := E.toll_eq s i
  rw [hk]
  by_cases h : i=k
  · simp [price,h]
  exact (E.gap_nn s h).trans (E.price_ge s h)

theorem cheap_partner {s : Bool} {i : α} (h : E.toll s i < 1/2) :
    ∃ k, E.pair s i k ∧ E.toll s i = 8*rate α*E.distance s i k + E.bias s i + E.bias s k := by
  obtain ⟨k,hk⟩ := E.toll_eq s i
  have he : i ≠ k := by
    intro hii
    rw [hk,price,if_pos hii] at h
    norm_num at h
  exact ⟨k,⟨he,(E.price_ge s he).trans_lt (hk.symm.trans_lt h)⟩,
    by rw [hk,price,if_neg he]⟩

theorem nonmatch {s : Bool} {i j : α} (hne : i ≠ j) (h : ¬ E.pair s i j) :
    1/2 ≤ 8*rate α*E.distance s i j + E.toll s i + E.toll s j := by
  have hu : 0 ≤ 8*rate α*E.distance s i j :=
    mul_nonneg (mul_nonneg (by norm_num) rate_nn) (E.dist_nn _ _ _)
  by_cases hi : E.toll s i < 1/2
  · by_cases hj : E.toll s j < 1/2
    · obtain ⟨k,hk,he⟩ := E.cheap_partner hi
      obtain ⟨l,hl,hf⟩ := E.cheap_partner hj
      have hkl : k ≠ l := by
        intro h0
        subst l
        exact hne (E.pair_unique (E.pair_sym hk) (E.pair_sym hl))
      have hlb : 1/2 ≤ E.gap s i j := le_of_not_gt (fun ht => h ⟨hne,ht⟩)
      have ht := mul_le_mul_of_nonneg_left (E.three_edges s i j k l)
        (show 0 ≤ 2*rate α from mul_nonneg (by norm_num) rate_nn)
      have hp := E.gap_nn s hkl
      unfold gap at hp hlb
      linarith only [hlb,hp,he,hf,ht,
        mul_nonneg (rate_nn (α:=α)) (E.dist_nn s i k),
        mul_nonneg (rate_nn (α:=α)) (E.dist_nn s j l)]
    linarith [E.toll_nn s i]
  linarith [E.toll_nn s j]

end BatchMI.Smooth.Frame
#print axioms BatchMI.Smooth.Frame.pair_unique
#print axioms BatchMI.Smooth.Frame.nonmatch

