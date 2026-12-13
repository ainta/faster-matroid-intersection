import UniqueWalk

/-! # An exponential potential over low-cost endpoints

There is at most one low-cost path to any given endpoint. The weights
of those endpoints, plus one for the empty path, give a positive
supersolution of the alternating matrix inequalities.
-/
noncomputable section
namespace BatchMI.Smooth.Frame
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [Fintype α] (E : Frame α) (C : ℝ)

def channel (s : Bool) (i k j : α) :=
  if h : ∃ l, E.cheap s i l k then
    Real.exp (-C * E.bill s i h.choose k) * flag (h.choose.headD k = j)
  else 0

def entry (s : Bool) (i k : α) := ∑ j, E.channel C s i k j
def atom (s : Bool) (i k : α) := flag (i=k) + E.entry C s i k
def total (s : Bool) (i : α) := ∑ k, E.atom C s i k

theorem channel_nn (s : Bool) (i k j : α) : 0 ≤ E.channel C s i k j := by
  unfold channel
  split
  · exact mul_nonneg (Real.exp_pos _).le (flag_nonneg _)
  exact le_rfl

theorem channel_eq {s : Bool} {i k : α} {l : List α} (h : E.cheap s i l k) (j : α) :
    E.channel C s i k j = Real.exp (-C*E.bill s i l k)*flag (l.headD k=j) := by
  have he : ∃ r, E.cheap s i r k := ⟨l,h⟩
  rw [channel,dif_pos he,E.unique he.choose_spec h]

theorem entry_nn (s : Bool) (i k : α) : 0 ≤ E.entry C s i k :=
  sum_nonneg (fun j _ => E.channel_nn C s i k j)

theorem entry_none {s : Bool} {i k : α} (h : ¬∃ l, E.cheap s i l k) :
    E.entry C s i k = 0 := by
  simp [entry,channel,h]

theorem entry_path {s : Bool} {i k : α} {l : List α} (h : E.cheap s i l k) :
    E.entry C s i k = Real.exp (-C*E.bill s i l k) := by
  simp [entry,E.channel_eq C h,flag]

theorem atom_self (s : Bool) (i : α) : E.atom C s i i = 1 := by
  have h : ¬∃ l, E.cheap s i l i := fun ⟨_,hl⟩ => (E.simple hl).2.2.2 rfl
  simp [atom,E.entry_none C h]

theorem atom_nn (s : Bool) (i k : α) : 0 ≤ E.atom C s i k :=
  add_nonneg (flag_nonneg _) (E.entry_nn C s i k)

theorem atom_le (hC : 0 < C) (s : Bool) (i k : α) : E.atom C s i k ≤ 1 := by
  by_cases hi : i=k
  · subst k
    exact (E.atom_self C s i).le
  rw [atom,flag_no hi,zero_add]
  by_cases h : ∃ l, E.cheap s i l k
  · rw [E.entry_path C h.choose_spec]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
      (E.bill_nn _ _ _ _))
  rw [E.entry_none C h]
  norm_num

theorem total_eq (s : Bool) (i : α) :
    E.total C s i = 1 + ∑ k, E.entry C s i k := by
  simp [total,atom,sum_add_distrib,flag]

theorem total_lower (s : Bool) (i : α) : 1 ≤ E.total C s i := by
  rw [E.total_eq]
  exact le_add_of_nonneg_right (sum_nonneg (fun k _ => E.entry_nn _ _ _ _))

theorem total_pos (s : Bool) (i : α) : 0 < E.total C s i :=
  zero_lt_one.trans_le (E.total_lower C s i)

theorem total_upper (hC : 0 < C) (s : Bool) (i : α) :
    E.total C s i ≤ Fintype.card α := by
  simpa only [total,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=univ) (fun k _ => E.atom_le C hC s i k)

theorem path_bound (hC : 0 < C) (s : Bool) (i k : α) (l : List α) :
    Real.exp (-C*E.bill s i l k) ≤
      Real.exp (-C*(1/8)) + E.channel C s i k (l.headD k) := by
  by_cases h : E.cheap s i l k
  · rw [E.channel_eq C h,flag_yes rfl,mul_one]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply le_add_of_le_of_nonneg _ (E.channel_nn _ _ _ _ _)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (not_lt.mp h) (neg_nonpos.mpr hC.le))

theorem extend (hC : 0 < C) (s : Bool) (i k j : α) :
    Real.exp (-C*E.fare s i j) * E.atom C (!s) j k ≤
      Real.exp (-C*(1/8)) + E.channel C s i k j := by
  by_cases hj : j=k
  · subst j
    rw [E.atom_self,mul_one]
    exact E.path_bound C hC s i k []
  rw [atom,flag_no hj,zero_add]
  by_cases h : ∃ l, E.cheap (!s) j l k
  · rw [E.entry_path C h.choose_spec,← Real.exp_add,← mul_add]
    exact E.path_bound C hC s i k (j::h.choose)
  rw [E.entry_none C h,mul_zero]
  exact add_nonneg (Real.exp_pos _).le (E.channel_nn _ _ _ _ _)

theorem supersolution (hC : 0 < C)
    (hN : (Fintype.card α : ℝ)^2 * Real.exp (-C*(1/8)) ≤ 1) (s : Bool) (i : α) :
    ∑ j, Real.exp (-C*E.fare s i j) * E.total C (!s) j ≤ E.total C s i := by
  conv_lhs =>
    simp only [total,mul_sum]
    rw [sum_comm]
  apply (sum_le_sum fun k _ => sum_le_sum fun j _ => E.extend C hC s i k j).trans
  rw [E.total_eq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,entry,← mul_assoc,← sq]
  exact add_le_add hN le_rfl

def rate (α : Type*) [Fintype α] := 16*Real.log ((Fintype.card α : ℝ)+1)

theorem rate_pos [Nonempty α] : 0 < rate α := by
  have h : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold rate
  exact mul_pos (by norm_num) (Real.log_pos (by linarith))

theorem rate_budget : (Fintype.card α : ℝ)^2 * Real.exp (-rate α * (1/8)) ≤ 1 := by
  let a := (Fintype.card α : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have h1 : 0 < a+1 := by linarith
  have he : -rate α * (1/8) = -(Real.log (a+1) + Real.log (a+1)) := by
    unfold rate a
    ring
  rw [he,Real.exp_neg,Real.exp_add,Real.exp_log h1,← div_eq_mul_inv]
  apply (div_le_iff₀ (mul_pos h1 h1)).mpr
  change a^2 ≤ 1*((a+1)*(a+1))
  nlinarith

theorem potential (s : Bool) (i : α) :
    ∑ j, Real.exp (-rate α*E.fare s i j)*E.total (rate α) (!s) j ≤
      E.total (rate α) s i := by
  have : Nonempty α := ⟨i⟩
  exact E.supersolution (rate α) rate_pos rate_budget s i

end BatchMI.Smooth.Frame
#print axioms BatchMI.Smooth.Frame.potential

