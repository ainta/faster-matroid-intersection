import Transport

/-! # Low-cost alternating paths

A path is specified by its initial side, its endpoints, and the list of
its interior vertices. The cost of the step out of a vertex is a squared
Euclidean distance in the current embedding. We set the cost of staying
at the same label to one. The difference between the two embeddings of
a given label is the corresponding coordinate vector.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

structure Frame (α : Type*) where
  y : Bool → α → α → ℝ
  jump : ∀ i k, y false i k - y true i k = Network.unit i k

namespace Frame

variable {α : Type*}

def sign (s : Bool) : ℝ := if s then -1 else 1

theorem sign_sq (s : Bool) : (sign s)^2 = 1 := by cases s <;> norm_num [sign]

def offset (s : Bool) (f : α → ℝ) : List α → ℝ
  | [] => 0
  | x :: l => sign (!s) * f x + offset (!s) f l

theorem offset_zero (s : Bool) (f : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, f x = 0) : offset s f l = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    simp [offset,h.1,ih _ h.2]

theorem offset_congr (s : Bool) (f g : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, f x = g x) : offset s f l = offset s g l := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    simp [offset,h.1,ih _ h.2]

def test (s : Bool) : List α → α → ℝ
  | [], _ => 0
  | x::l, i => if x = i then sign (!s) else test (!s) l i

theorem test_out (s : Bool) {i : α} {l : List α} (h : i ∉ l) :
    test s l i = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at h
    simp [test,Ne.symm h.1,ih _ h.2]

theorem test_offset (s : Bool) {l : List α} (h : l.Nodup) :
    offset s (test s l) l = l.length := by
  induction l generalizing s with
  | nil => simp [offset]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    have he : offset (!s) (test s (x::l)) l = offset (!s) (test (!s) l) l := by
      apply offset_congr
      intro i hi
      have hxi : x ≠ i := fun he => hx (he.symm ▸ hi)
      simp [test,hxi]
    rw [offset,he,ih _ hl]
    simp only [test,if_true,← sq,sign_sq,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

variable [Fintype α]

theorem test_mass (s : Bool) {l : List α} (h : l.Nodup) :
    ∑ k, (test s l k)^2 = (l.length : ℝ) := by
  induction l generalizing s with
  | nil => simp [test]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    have he (i : α) :
        (test s (x::l) i)^2 = flag (x=i) + (test (!s) l i)^2 := by
      by_cases ht : x=i
      · subst i
        simp [test,test_out _ hx,sign_sq]
      simp [test,ht]
    simp only [he,sum_add_distrib,ih _ hl]
    simp [flag,add_comm]

variable (E : Frame α)

def project (s : Bool) (i : α) (f : α → ℝ) := ∑ k, E.y s i k * f k
def distance (s : Bool) (i j : α) := ∑ k, (E.y s i k - E.y s j k)^2
def fare (s : Bool) (i j : α) := if i=j then (1:ℝ) else E.distance s i j

theorem dist_nn (s : Bool) (i j : α) : 0 ≤ E.distance s i j :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem fare_le (s : Bool) (i j : α) : E.distance s i j ≤ E.fare s i j := by
  by_cases h : i=j
  · simp [fare,distance,h]
  simp [fare,h]

theorem fare_nn (s : Bool) (i j : α) : 0 ≤ E.fare s i j :=
  (E.dist_nn s i j).trans (E.fare_le s i j)

theorem jump_sign (s : Bool) (i : α) (f : α → ℝ) :
    E.project s i f - E.project (!s) i f = sign s * f i := by
  have he : E.project false i f - E.project true i f = f i := by
    simp only [project,← sum_sub_distrib,← sub_mul,E.jump,Network.eval_unit]
  cases s <;> simp [sign] <;> linarith

theorem one_step (s : Bool) (i j : α) (f : α → ℝ) :
    (E.project s i f - E.project s j f)^2 ≤ E.fare s i j * ∑ k, (f k)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (E.fare_le s i j)
    (sum_nonneg (fun _ _ => sq_nonneg _)))
  simp only [project,distance,← sum_sub_distrib,← sub_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def bill (s : Bool) (i : α) : List α → α → ℝ
  | [], j => E.fare s i j
  | x::l, j => E.fare s i x + bill (!s) x l j

theorem bill_nn (s : Bool) (i : α) (l : List α) (j : α) : 0 ≤ E.bill s i l j := by
  induction l generalizing s i with
  | nil => exact E.fare_nn _ _ _
  | cons x l ih => exact add_nonneg (E.fare_nn _ _ _) (ih _ _)

theorem bill_prefix (s : Bool) (i : α) (p q : List α) (x j : α) :
    E.bill s i p x ≤ E.bill s i (p++x::q) j := by
  induction p generalizing s i with
  | nil => exact le_add_of_nonneg_right (E.bill_nn _ _ _ _)
  | cons a p ih =>
    simp only [List.cons_append,bill]
    exact add_le_add le_rfl (ih (!s) a)

def cheap (s : Bool) (i : α) (l : List α) (j : α) := E.bill s i l j < 1/8

theorem take_prefix {s : Bool} {i x j : α} {p q : List α}
    (h : E.cheap s i (p++x::q) j) : E.cheap s i p x :=
  (E.bill_prefix s i p q x j).trans_lt h

theorem skip {s : Bool} {i x j : α} {l : List α}
    (h : E.cheap s i (x::l) j) : E.cheap (!s) x l j :=
  lt_of_le_of_lt (le_add_of_nonneg_left (E.fare_nn s i x)) h

theorem add_square {a b m A B : ℝ} (hm : 0 < m)
    (ha : a^2 ≤ A) (hb : b^2 ≤ m*B) :
    (a+b)^2 ≤ (m+1)*(A+B) := by
  apply le_of_mul_le_mul_left _ hm
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ m*(m+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ m+1 by positivity)
  nlinarith only [h₁,h₂,sq_nonneg (m*a-b)]

theorem walk_bound (s : Bool) (i : α) (l : List α) (j : α) (f : α → ℝ) (hj : f j = 0) :
    (E.project s i f-E.project s j f + offset s f l)^2 ≤
    (l.length + (1:ℝ))*(E.bill s i l j * ∑ k, f k ^ 2) := by
  induction l generalizing s i with
  | nil => simpa [offset,bill] using E.one_step s i j f
  | cons x l ih =>
    have h := add_square (show 0 < l.length+(1:ℝ) by positivity)
      (E.one_step s i x f) (ih (!s) x)
    have he : E.project s i f - E.project s j f + offset s f (x::l) =
        (E.project s i f-E.project s x f) +
        (E.project (!s) x f-E.project (!s) j f + offset (!s) f l) := by
      have hx := E.jump_sign (!s) x f
      simp only [Bool.not_not] at hx
      rw [offset]
      have h0 := E.jump_sign s j f
      rw [hj,mul_zero] at h0
      linarith
    rw [he,bill,add_mul (E.fare s i x),List.length_cons,Nat.cast_add,Nat.cast_one]
    exact h

end Frame
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Frame.walk_bound

