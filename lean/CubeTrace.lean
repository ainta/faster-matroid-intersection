import Scales

/-!
# Averaging over a finite grid of input weights

Uniform continuity on a slightly enlarged cube permits a finite
difference estimate everywhere on the grid. The differences telescope
after conditioning on all coordinates but one. The same resolution
works for all input matroids on the fixed finite ground set.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Filter Topology Logistic BatchMI.Finite
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α]

instance finiteRanks : _root_.Finite (Rank α) := by
  let encode (M : Rank α) (A : Finset α) : Fin (Fintype.card α + 1) :=
    ⟨M.r A,Nat.lt_succ_of_le ((rank_le_card M A).trans (card_le_univ A))⟩
  apply _root_.Finite.of_injective encode
  intro M L h
  have he : M.r = L.r := funext fun A => congrArg Fin.val (congrFun h A)
  cases M; cases L
  congr

namespace Split

def weights (N : ℕ) (o : α → Draw N) (j : α) := ((o j).val:ℝ)*mesh N

omit [LinearOrder α] [Fintype α] in
theorem mesh_one (N : ℕ) : mesh N ≤ 1 := by
  unfold mesh
  rw [div_le_iff₀ (by positivity)]
  simp

omit [LinearOrder α] [Fintype α] in
theorem weights_cube {N : ℕ} (o : α → Draw N) : Cube (weights N o) := by
  intro j
  have h : ((o j).val:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (o j).isLt.le
  unfold weights mesh
  rw [← mul_div_assoc,mul_one]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr h⟩

theorem diff_step (j : α) (f g : (α → ℝ) → ℝ) (hg : Continuous g)
    (hd : ∀ w s, HasDerivAt (fun z => f (shift w j z)) (g (shift w j s)) s) :
    ∀ᶠ N in fine, ∀ w, Cube w →
      g w * mesh N ≤ f (shift w j (mesh N)) - f w + mesh N := by
  let box : Set (α → ℝ) := Set.Icc (fun _ => -1) (fun _ => 2)
  have hc : IsCompact box := isCompact_Icc
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg.continuousOn) 1 zero_lt_one
  filter_upwards [fine_mesh.eventually_lt_const hr] with N hN
  intro w hw
  obtain ⟨z,hz,he⟩ := segment (hd w) 0 (mesh N)
  rw [sub_zero,sub_zero,abs_of_pos (mesh_pos _)] at hz
  rw [shift_zero,sub_zero] at he
  have hs (k : α) : |w k - shift w j z k| ≤ mesh N := by
    by_cases h : k=j
    · subst k
      simpa [shift] using hz
    simpa [shift,h] using (mesh_pos N).le
  have hw₀ : w ∈ box := ⟨fun k => by linarith [(hw k).1],fun k => by linarith [(hw k).2]⟩
  have hw₁ : shift w j z ∈ box := by
    constructor <;> intro k <;> linarith [hw k,abs_le.mp (hs k),mesh_one N]
  have hd' := hh w hw₀ (shift w j z) hw₁ ((dist_pi_lt_iff hr).mpr
    fun k => by rw [Real.dist_eq]; exact (hs k).trans_lt hN)
  rw [Real.dist_eq] at hd'
  have hx := (abs_lt.mp hd').2
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hx.le (mesh_pos N).le]

theorem cube_deriv (j : α) (f g : (α → ℝ) → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (hg : Continuous g) (hd : ∀ w s, HasDerivAt (fun z => f (shift w j z)) (g (shift w j s)) s) :
    ∀ᶠ N in fine, avg (fun o => g (weights N o)) ≤ 2 := by
  filter_upwards [diff_step j f g hg hd] with N hN
  rw [expose j]
  apply avg_le
  intro o
  let w := weights N o
  let φ (a : ℕ) := f (Function.update w j ((a:ℝ)*mesh N))
  have hc (a : Draw N) :
      weights N (Function.update o j a) = Function.update w j ((a.val:ℝ)*mesh N) := by
    ext k
    by_cases h : k=j
    · subst k; simp [weights]
    simp [weights,h,w]
  have hh (a : Draw N) :
      g (weights N (Function.update o j a)) * mesh N ≤ φ (a.val+1)-φ a.val + mesh N := by
    apply (hN _ (weights_cube _)).trans_eq
    simp only [hc,shift,Function.update_self,Function.update_idem,φ,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
  have h₀ : 0 ≤ φ 0 := (hf _).1
  have h₁ : φ (N+1) ≤ 1 := (hf _).2
  have hm : ((N:ℝ)+1)*mesh N = 1 := by unfold mesh; field_simp
  have hb := sum_le_sum (s:=univ) (fun a _ => hh a)
  rw [← sum_mul,sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun a => φ (a+1) - φ a),sum_range_sub,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,hm] at hb
  rw [avg,Fintype.card_fin,Nat.cast_succ,← mul_one_div]
  change (∑ a, g (weights N (Function.update o j a))) * mesh N ≤ _
  linarith only [hb,h₀,h₁]

variable (m : Contest α) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)

include ht' in
theorem diagonal_avg (i : ℕ) (j : α) :
    ∀ᶠ N in fine, avg (fun o => diagonal m ht i (weights N o) j) ≤ 2*scale i := by
  have he := cube_deriv j (fun w => out m t i w j)
    (fun w => diagonal m ht i w j / scale i) (fun _ => prob_range _ _ _ _)
    ((diagonal_continuous m ht ht' i j).div_const _) (fun w => diagonal_derivative m w ht ht' i j)
  filter_upwards [he] with N hN
  rw [← div_le_iff₀ (scale_pos _),div_eq_mul_inv,← avg_mul']
  simpa only [div_eq_mul_inv] using hN

def correction (α : Type*) [Fintype α] (t : ℝ) (i : ℕ) :=
  Fintype.card α * ((i:ℝ)*Real.sqrt (8*(4*t^2)*Real.log (Fintype.card α+1)))

def traceBound (ht : 0 < t) (i : ℕ) (w : α → ℝ) :=
  (∑ j, diagonal m ht i w j) + correction α t i

theorem trace_nonneg (i : ℕ) (w : α → ℝ) : 0 ≤ traceBound m ht i w := by
  have hh (j : α) : ((left m t w i).plus (right m t w i)).degree j ≤ 1 := by
    have he : ((left m t w i).plus (right m t w i)).degree j =
        (left m t w i).degree j + (right m t w i).degree j := by
      simp only [Network.degree,Network.plus,sum_add_distrib]
    rw [he]
    unfold left right
    linarith [graph_quarter (m false) (scale_pos i) (w-center m t w (i+1)) j,
      graph_quarter (m true) (scale_pos i) (center m t w (i+1)) j]
  apply le_trans _ (Network.multiscale_trace _ _ (tau_pos ht) i hh)
  exact sum_nonneg fun j _ => add_nonneg (Network.energy_nonneg _ _) (Network.energy_nonneg _ _)

include ht' in
theorem trace_avg (i : ℕ) :
    ∀ᶠ N in fine, ∀ M : Contest α, avg (fun o => traceBound M ht i (weights N o)) ≤
      Fintype.card α * (2*scale i) + correction α t i := by
  apply eventually_all.mpr
  intro M
  filter_upwards [eventually_all.mpr (diagonal_avg M ht ht' i)] with N hN
  unfold traceBound
  rw [avg_add,avg_sum,avg_const]
  apply add_le_add _ le_rfl
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => hN j)

end Split
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Split.trace_avg
