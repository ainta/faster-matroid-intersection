import FixedPair

/-! # Controlling the distortion caused by fixing the outside scores

All inputs are finite uniform products. The greedy choices of both
score vectors use the same point in this product.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite Product
open scoped Classical

namespace Bits
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem some_le (f : Ω → ℝ) : ∃ o, f o ≤ avg f := by
  obtain ⟨o,ho,hl⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨o,(avg_const (A:=Ω) (f o)).symm.trans_le
    (avg_mono (fun j => hl j (mem_univ _)))⟩

omit [Nonempty Ω] in
theorem miss_dist (x y u v : Ω → Prop) :
    miss u v ≤ miss x y + dist u x + dist v y := by
  unfold miss dist
  rw [← avg_add,← avg_add]
  apply avg_mono
  intro o
  unfold total
  rw [abs_le]
  constructor <;> linarith only [neg_abs_le (flag (x o) + flag (y o) - 1),
    le_abs_self (flag (x o) + flag (y o) - 1),neg_abs_le (flag (u o)-flag (x o)),
    le_abs_self (flag (u o)-flag (x o)),neg_abs_le (flag (v o)-flag (y o)),
    le_abs_self (flag (v o)-flag (y o))]

variable {α S : Type*} [DecidableEq α] [Fintype α] [Fintype S] [Nonempty S]

def fix (J : Finset α) (x : (α → S) → Prop) (b o : α → S) := x (patch J b o)

theorem recovered (J : Finset α) (f : (α → S) → ℝ) :
    avg (fun b => avg (fun o => f (patch J b o))) = avg f := by
  have h := avg_equiv (toggle J)
    (fun v : (α → S) × (α → S) => f v.1)
  simpa only [toggle,Equiv.coe_fn_mk,avg_prod,avg_const] using h

theorem fix_dist (J : Finset α) (x u : (α → S) → Prop) :
    avg (fun b => dist (fix J x b) (fix J u b)) = dist x u :=
  recovered J (fun o => |flag (x o) - flag (u o)|)

theorem fix_miss (J : Finset α) (x y : (α → S) → Prop) :
    avg (fun b => miss (fix J x b) (fix J y b)) = miss x y :=
  recovered J (fun o => |total x y o-1|)

omit [Nonempty S] in
theorem fix_cost (J : Finset α) (x : (α → S) → Prop) :
    avg (fun b => dist x (fix J x b)) =
      2*Product.cost (fun o => flag (x o)) (univ \ J) := by
  have he : ∀ b o : α → S, patch J b o = patch (univ \ J) o b := by
    intro b o
    ext i
    by_cases h : i ∈ J <;> simp [patch,h]
  rw [Product.cost,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),avg_prod]
  unfold dist
  rw [avg_comm]
  apply avg_congr
  intro o
  apply avg_congr
  intro b
  rw [fix,he]
  by_cases h : x o <;> by_cases g : x (patch (univ \ J) o b) <;> norm_num [h,g]

theorem moved (J : Finset α) (x u : (α → S) → Prop) :
    avg (fun b => dist u (fix J u b)) ≤
      2*dist u x + 2*Product.cost (fun o => flag (x o)) (univ \ J) := by
  have h (b : α → S) :
      dist u (fix J u b) ≤ dist u x + dist x (fix J x b) + dist (fix J x b) (fix J u b) := by
    linarith only [triangle u x (fix J u b),triangle x (fix J x b) (fix J u b)]
  have hh := avg_mono h
  rw [avg_add,avg_add,avg_const,fix_cost J x,fix_dist,dist_comm x u] at hh
  linarith

theorem select (J : Finset α) (x y u v : (α → S) → Prop) :
    ∃ b, dist u (fix J u b) + dist v (fix J v b) + 2 * miss (fix J u b) (fix J v b) ≤
      4*(dist u x + dist v y) + 2*miss x y +
        2*(Product.cost (fun o => flag (x o)) (univ \ J) +
           Product.cost (fun o => flag (y o)) (univ \ J)) := by
  obtain ⟨b,hh⟩ := some_le fun b => dist u (fix J u b) + dist v (fix J v b) +
    2*miss (fix J u b) (fix J v b)
  rw [avg_add,avg_add,avg_mul,fix_miss] at hh
  exact ⟨b,by linarith only [hh,moved J x u,moved J y v,miss_dist x y u v]⟩

end Bits
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Bits.select
