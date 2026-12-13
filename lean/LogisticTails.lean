import GridRepair

/-!
# Logistic tails and two-coordinate events

We bound the probability of overcoming a score deficit by slicing the
loser's lower tail into unit intervals. The loss in the comparison is
linear in the cutoff. No term depends on the number of grid points.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Real BatchMI.Finite
open scoped Classical

theorem exp_one_bound : exp 1 ≤ 4 := by
  have h : 1/2 ≤ exp (-(1/2)) := by linarith [add_one_le_exp (-(1/2))]
  rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
  rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,exp_add]
  norm_num at h
  nlinarith [exp_pos (1/2)]

theorem exp_two_bound : exp 2 ≤ 16 := by
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [exp_one_bound,exp_pos 1]

theorem sigmoid_exp (x : ℝ) : sigmoid x ≤ exp x := by
  rw [sigmoid_def,inv_le_iff_one_le_mul₀ (by positivity),mul_add,
    exp_neg,mul_inv_cancel₀ (exp_pos _).ne']
  linarith [exp_pos x]

theorem half_exp (x : ℝ) (hx : 0 ≤ x) : exp (-x) / 2 ≤ sigmoid (-x) := by
  rw [sigmoid_def,neg_neg,exp_neg]
  have h : 1 ≤ exp x := one_le_exp hx
  field_simp
  linarith

variable {N L : ℕ} {d : ℝ}

def FineTail (N L : ℕ) := mesh N ≤ exp (-(L:ℝ))/128

theorem fine_tail (L : ℕ) : ∀ᶠ N in fine, FineTail N L :=
  fine_mesh.eventually_le_const (by positivity)

theorem FineTail.near (h : FineTail N L) {x : ℝ} (hx : x ≤ L) :
    mesh N ≤ exp (-x)/128 :=
  h.trans (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hx)) (by norm_num))

theorem FineTail.small (h : FineTail N L) : mesh N ≤ 1/128 := by
  simpa using h.near (Nat.cast_nonneg L)

theorem thin_left (N : ℕ) (x : ℝ) :
    pr (fun t : Draw N => noise t ≤ -x) ≤ exp (-x)+mesh N :=
  (upper N _).trans (add_le_add (sigmoid_exp _) le_rfl)

theorem thin_right (N : ℕ) (x : ℝ) :
    pr (fun t : Draw N => x ≤ noise t) ≤ exp (-x)+mesh N := by
  rw [← pr_equiv (Fin.revPerm (n:=N+1))]
  have he : (fun t : Draw N => x ≤ noise (Fin.revPerm t)) = (fun t => noise t ≤ -x) := by
    ext t
    change x ≤ noise t.rev ↔ _
    rw [rev_noise]; constructor <;> intro h <;> linarith
  rw [he]
  exact thin_left _ _

theorem tail_abs (h : FineTail N L) :
    pr (fun t : Draw N => (L:ℝ) < |noise t|) ≤ 4 * exp (-(L:ℝ)) := by
  have h₁ := pr_or (fun t : Draw N => noise t ≤ -(L:ℝ)) (fun t => (L:ℝ) ≤ noise t)
  apply le_trans _ (h₁.trans (add_le_add (thin_left _ _) (thin_right _ _)) |>.trans ?_)
  · apply pr_mono
    intro t ht
    rcases lt_abs.mp ht with ht|ht
    · exact Or.inr ht.le
    left; linarith
  unfold FineTail at h
  linarith [exp_pos (-(L:ℝ))]

def middleLo (t : Draw N) := -2 ≤ noise t ∧ noise t ≤ 0
def middleHi (t : Draw N) := 0 ≤ noise t ∧ noise t ≤ 2

theorem central_lo (h : FineTail N L) : 1/8 ≤ pr (@middleLo N) := by
  have hs : sigmoid (-2) ≤ 1/4 := by
    rw [sigmoid_def,neg_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [add_one_le_exp 2]
  have hp := lower N 0
  rw [sigmoid_zero] at hp
  have hh : pr (fun t : Draw N => noise t < 0) ≤
      pr (fun t : Draw N => noise t ≤ -2) + pr (@middleLo N) := by
    apply pr_split
    intro a ha
    exact (le_total (noise a) (-2)).imp_right fun ht => ⟨ht,ha.le⟩
  linarith [upper N (-2),h.small]

theorem central_hi (h : FineTail N L) : 1/8 ≤ pr (@middleHi N) := by
  rw [← pr_equiv (Fin.revPerm (n:=N+1))]
  have he : (fun t : Draw N => middleHi (Fin.revPerm t)) = middleLo := by
    ext t
    change middleHi t.rev ↔ _
    rw [middleHi,rev_noise,middleLo]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [he]
  exact central_lo h

theorem deep_left (h : FineTail N L) (hd : 0 ≤ d) (hu : d ≤ L) :
    exp (-d)/64 ≤ pr (fun t : Draw N => noise t < -(d+2)) := by
  have he : exp (-d) = exp (-(d+2))*exp 2 := by rw [← exp_add]; ring_nf
  have hh : exp (-d) ≤ 16*exp (-(d+2)) := by
    rw [he,mul_comm]; exact mul_le_mul_of_nonneg_right exp_two_bound (exp_pos _).le
  linarith only [hh,h.near hu,half_exp (d+2) (by linarith),lower N (-(d+2)),exp_pos (-d)]

theorem deep_right (h : FineTail N L) (hd : 0 ≤ d) (hu : d ≤ L) :
    exp (-d)/64 ≤ pr (fun t : Draw N => d+2 < noise t) := by
  rw [← pr_equiv (Fin.revPerm (n:=N+1))]
  have he : (fun t : Draw N => d+2 < noise (Fin.revPerm t)) =
      (fun t => noise t < -(d+2)) := by
    ext t
    change d+2 < noise t.rev ↔ _
    rw [rev_noise]; constructor <;> intro ht <;> linarith
  rw [he]
  exact deep_left h hd hu

variable {α : Type*} [Fintype α] [LinearOrder α] {i j : α}

theorem two_draws (hne : i ≠ j) (P Q : Draw N → Prop) :
    pr (fun o : α → Draw N => P (o i) ∧ Q (o j)) = pr P * pr Q := by
  rw [pr_unseen i P (fun o => Q (o j)) (fun u r => by simp [Ne.symm hne]),pr_eval]

theorem strip (h : FineTail N L) (hu : d ≤ L) (hne : i ≠ j) (k : Fin L) :
    pr (fun o : α → Draw N =>
      d-((k.val:ℝ)+1) ≤ noise (o i) ∧ noise (o j) ≤ -(k.val:ℝ)) ≤ 10 * exp (-d) := by
  have hk : (k.val:ℝ) ≤ L := by exact_mod_cast k.isLt.le
  have hk' : exp (-(k.val:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by simp)
  have hr : pr (fun t : Draw N => noise t ≤ -(k.val:ℝ)) ≤ 2*exp (-(k.val:ℝ)) := by
    linarith [thin_left N (k.val:ℝ),h.near hk,exp_pos (-(k.val:ℝ))]
  rw [two_draws hne (fun t : Draw N => d-((k.val:ℝ)+1) ≤ noise t)
    (fun t => noise t ≤ -(k.val:ℝ))]
  apply (mul_le_mul (thin_right N _) hr (pr_nonneg _) (add_nonneg (exp_pos _).le (mesh_pos _).le)).trans
  have he : exp (-(d - ((k.val:ℝ) + 1))) * exp (-(k.val:ℝ)) = exp (-d)*exp 1 := by
    simp only [← exp_add]; congr 1; ring
  linarith only [mul_le_mul_of_nonneg_left exp_one_bound (exp_pos (-d)).le,
    mul_le_mul_of_nonneg_left hk' (mesh_pos N).le,h.near hu,he,exp_pos (-d)]

theorem strip_index {x : ℝ} (ha : -(L:ℝ) ≤ x) (hb : x < 0) :
    ∃ k : Fin L, -((k.val:ℝ)+1) ≤ x ∧ x ≤ -(k.val:ℝ) := by
  induction L with
  | zero => simp at ha; linarith
  | succ L ih =>
    rw [Nat.cast_succ] at ha
    by_cases h : -(L:ℝ) ≤ x
    · obtain ⟨k,hk⟩ := ih h
      exact ⟨k.castSucc,hk⟩
    exact ⟨Fin.last L,ha,(lt_of_not_ge h).le⟩

theorem upset (h : FineTail N L) (hu : d ≤ L) (hne : i ≠ j) :
    pr (fun o : α → Draw N => -(L:ℝ) ≤ noise (o j) ∧ d+noise (o j) ≤ noise (o i)) ≤
      (2 + L*10:ℝ)*exp (-d) := by
  let P (k : Fin L) (o : α → Draw N) :=
    d-((k.val:ℝ)+1) ≤ noise (o i) ∧ noise (o j) ≤ -(k.val:ℝ)
  have hp : pr (fun o => ∃ k, P k o) ≤ (L:ℝ)*(10*exp (-d)) := by
    simpa only [Fintype.card_fin] using pr_exists (P:=P) (strip h hu hne)
  apply le_trans _ ((pr_or (fun o : α → Draw N => d ≤ noise (o i)) (fun o => ∃ k, P k o)).trans ?_)
  · apply pr_mono
    rintro o ⟨hl,hr⟩
    by_cases hb : noise (o j) < 0
    · obtain ⟨k,hk,hk'⟩ := strip_index hl hb
      exact Or.inr ⟨k,by linarith,hk'⟩
    left; linarith
  rw [pr_eval i (fun t => d ≤ noise t)]
  linarith [thin_right N d,h.near hu,exp_pos (-d)]

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.upset
