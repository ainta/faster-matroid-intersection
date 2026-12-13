import SwapEnergy

/-! # Learning a pair of bits

For two indicator variables with count N the best of the constants
00, 11 and the option of selecting exactly one has expected count
error at most twice the variance of N. For a fixed background the
two bits are independent or the earlier label wins whenever one is
selected. Either case gives an actual rule for the pair.
-/
noncomputable section
namespace BatchMI.Smooth.Bits
open Finset BatchMI.Finite
open scoped Classical
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def dist (x y : Ω → Prop) := avg fun o => |flag (x o)-flag (y o)|
def total (x y : Ω → Prop) (o : Ω) := flag (x o)+flag (y o)
def miss (x y : Ω → Prop) := avg fun o => |total x y o-1|
def var (f : Ω → ℝ) := avg (fun o => (f o)^2) - (avg f)^2
def point (c : Prop) : Ω → Prop := fun _ => c

omit [Nonempty Ω] in
theorem dist_nn (x y : Ω → Prop) : 0 ≤ dist x y := avg_nonneg fun _ => abs_nonneg _

omit [Nonempty Ω] in
theorem dist_comm (x y : Ω → Prop) : dist x y = dist y x :=
  avg_congr (fun _ => abs_sub_comm _ _)

omit [Nonempty Ω] in
theorem triangle (x y z : Ω → Prop) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  rw [← avg_add]
  exact avg_mono fun _ => abs_sub_le _ _ _

omit [Nonempty Ω] in
theorem var_eq (x : Ω → Prop) : var (fun o => flag (x o)) = pr x * (1 - pr x) := by
  have h : ∀ o, (flag (x o))^2 = flag (x o) := by intro o; unfold flag; split <;> simp
  simp only [var,h,pr]
  ring

omit [Nonempty Ω] in
theorem zeros (x : Ω → Prop) : dist x (point False) = pr x := by
  simp [dist,point,abs_of_nonneg (flag_nonneg _),pr]

theorem ones (x : Ω → Prop) : dist x (point True) = 1-pr x := by
  have h : ∀ o, |flag (x o)-1| = 1-flag (x o) := by
    intro o
    rw [abs_of_nonpos (sub_nonpos.mpr (flag_le _)),neg_sub]
  simp [dist,point,h,pr,avg_sub]

theorem best (x : Ω → Prop) :
    ∃ b : Prop, dist x (point b) ≤ 2*(pr x*(1-pr x)) := by
  rcases le_total (pr x) (1/2) with h|h
  · refine ⟨False,?_⟩
    rw [zeros]
    nlinarith only [mul_nonneg (pr_nonneg x) (sub_nonneg.mpr h)]
  refine ⟨True,?_⟩
  rw [ones]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (pr_le x)) (sub_nonneg.mpr h)]

theorem count_identity (x y : Ω → Prop) :
    var (total x y) = miss x y - (avg (total x y)-1)^2 ∧
      |avg (total x y)-1| ≤ miss x y := by
  let z := total x y
  have h : ∀ o, |z o - 1| = (z o)^2-2*z o+1 := by
    intro o
    simp only [z,total]
    by_cases hx : x o <;> by_cases hy : y o <;> norm_num [hx,hy]
  constructor
  · change var z = avg (fun o => |z o - 1|) - (avg z-1)^2
    simp only [h,avg_add,avg_sub,avg_const,avg_mul,var]
    ring
  apply abs_le.mpr
  constructor
  · have hh := avg_mono fun o => neg_abs_le (z o - 1)
    have neg_avg (f : Ω → ℝ) : avg (fun i => -f i) = -avg f := by
      simp [avg,neg_div]
    simpa only [neg_avg,avg_sub,avg_const,z,miss] using hh
  have hh := avg_mono fun o => le_abs_self (z o - 1)
  simpa only [avg_sub,avg_const,z,miss] using hh

theorem count_bound (x y : Ω → Prop) :
    (∃ b : Prop, dist x (point b) + dist y (point b) ≤ 2*var (total x y)) ∨
    miss x y ≤ 2*var (total x y) := by
  obtain ⟨he,hl⟩ := count_identity x y
  let d := avg (total x y)-1
  have h : miss x y * (1-|d|) ≤ var (total x y) := by
    rw [he,← sq_abs]
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (avg (total x y)-1))]
  rcases le_total |d| (1/2) with h₀|h₀
  · right
    have hh : 0 ≤ miss x y := avg_nonneg fun _ => abs_nonneg _
    nlinarith
  left
  have hd : |d| ≤ 1 := by
    apply hl.trans
    apply avg_le
    intro o
    by_cases hx : x o <;> by_cases hy : y o <;> norm_num [total,hx,hy]
  have hb : 1-|d| ≤ 2*var (total x y) := by
    have hu : 1/2 ≤ miss x y := h₀.trans hl
    nlinarith
  have hu : d = pr x + pr y - 1 := by unfold d total pr; rw [avg_add]
  rcases le_total d 0 with hh|hh
  · refine ⟨False,?_⟩
    rw [zeros,zeros]
    rw [abs_of_nonpos hh] at hb
    linarith
  refine ⟨True,?_⟩
  rw [ones,ones]
  rw [abs_of_nonneg hh] at hb
  linarith

theorem independent (x y : Ω → Prop)
    (h : pr (fun o => x o ∧ y o) = pr x*pr y) :
    ∃ b c : Prop, dist x (point b) + dist y (point c) ≤ 2*miss x y := by
  obtain ⟨b,hb⟩ := best x
  obtain ⟨c,hc⟩ := best y
  refine ⟨b,c,?_⟩
  have he : miss x y = 1-pr x-pr y+2*pr (fun o => x o ∧ y o) := by
    have ht : ∀ o, |total x y o-1| = 1-flag (x o)-flag (y o)+2*flag (x o ∧ y o) := by
      intro o
      by_cases hx : x o <;> by_cases hy : y o <;> norm_num [total,hx,hy]
    simp only [miss,ht,avg_add,avg_sub,avg_const,avg_mul,pr]
  rw [h] at he
  linarith only [he,hb,hc,sq_nonneg (pr x+pr y-1)]

omit [Nonempty Ω] in
theorem winner (x y b : Ω → Prop)
    (h : ∀ o, (b o → y o → x o) ∧ (¬b o → x o → y o)) :
    dist x b + dist y (fun o => ¬b o) = miss x y := by
  unfold dist miss
  rw [← avg_add]
  apply avg_congr
  intro o
  have hh := h o
  by_cases hx : x o <;> by_cases hy : y o <;> by_cases hb : b o <;>
    norm_num [total,hx,hy,hb] at *

end BatchMI.Smooth.Bits
#print axioms BatchMI.Smooth.Bits.count_bound
#print axioms BatchMI.Smooth.Bits.independent
#print axioms BatchMI.Smooth.Bits.winner
