import GreedyJump

/-!
# One accelerated iteration at fixed scale

The potential pays for the remaining optimization error. The credit
also includes the divergence carried from the preceding step, so that
the sum of two divergences pays for moving the stored greedy bases.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Logistic BatchMI.Finite
open scoped Classical

abbrev State (α : Type*) := (α → ℝ) × (α → ℝ)

structure Stage (α : Type*) where
  w : α → ℝ
  a : α → ℝ
  δ : ℝ
  t : ℝ
  hd : 0 < δ
  hu : δ ≤ 1
  ht : 0 < t
  ht' : t ≤ 1/2

namespace Stage
open Momentum
variable {α : Type*} (E : Stage α)

def start : State α := (E.a,E.a)
def mix (q : State α) (i : α) := (q.1 i+E.t*q.2 i)/(1+E.t)
def mark (p : α → ℝ) (s : Bool) := if s then p else E.w-p
def step (q : State α) (g : α → ℝ) : State α :=
  (E.mix q-g,fun i => (1-E.t)*q.2 i + E.t*E.mix q i - g i/E.t)

theorem blend (q : State α) (i : α) : (1+E.t)*E.mix q i = q.1 i+E.t*q.2 i :=
  mul_div_cancel₀ _ (by linarith [E.ht])

@[simp] theorem mix_start : E.mix E.start = E.a := by
  ext i
  apply mul_left_cancel₀ (show 1+E.t ≠ 0 by linarith [E.ht])
  rw [blend]
  simp only [start]; ring

variable [Fintype α] [LinearOrder α] (m : Contest α)

def objective := Split.F m E.δ E.t E.w E.a
def target := Split.price m E.δ E.t E.w E.a
def exactGrad (p : α → ℝ) := Split.grad m E.δ E.t E.w E.a p
def V (q y : α → ℝ) := divergence (E.objective m) q y (E.exactGrad m y)
def pot (q : State α) := potential (E.objective m) E.t (E.target m) q.1 q.2
def credit (q : State α) (old : α → ℝ) := E.V m q.1 old + 3*E.pot m q
def cost (q : State α) (old : α → ℝ) := E.V m q.1 old + E.V m q.1 (E.mix q)

theorem best (p : α → ℝ) : E.objective m (E.target m) ≤ E.objective m p :=
  Split.minimum m E.w E.a E.hd E.ht E.ht' _

theorem positive (q : State α) : 0 ≤ E.pot m q :=
  potential_nn _ _ _ _ _ (E.best m _)

theorem V_pos (q y : α → ℝ) : 0 ≤ E.V m q y := by
  unfold V divergence objective exactGrad
  linarith only [Split.lower m E.w E.a y E.hd E.t q,radius_nn E.t q y]

theorem credit_pos (q : State α) (old : α → ℝ) : 0 ≤ E.credit m q old :=
  add_nonneg (E.V_pos m _ _) (mul_nonneg (by norm_num) (E.positive m _))

theorem credit_start : E.credit m E.start E.a = 3*E.pot m E.start := by
  have he : E.V m E.a E.a = 0 := by simp [V,divergence,ip]
  rw [credit,show E.start.1 = E.a from rfl,he,zero_add]

theorem update (q : State α) (g : α → ℝ) :
    Update (E.objective m) E.t (E.target m) q.1 q.2 (E.mix q) (E.exactGrad m (E.mix q))
      g (E.step q g).1 (E.step q g).2 := by
  refine ⟨E.ht,E.ht',E.blend q,rfl,fun i => ?_,E.best m,
    Split.lower m E.w E.a _ E.hd _,Split.upper m E.w E.a _ E.hd E.ht E.ht'⟩
  simp only [step,mul_sub,mul_div_cancel₀ _ E.ht.ne']

theorem progress (q : State α) (g : α → ℝ) {z : ℝ}
    (he : Momentum.sq (g-E.exactGrad m (E.mix q)) ≤ z) (old : α → ℝ) :
    E.pot m (E.step q g) ≤ (1-E.t/2)*E.pot m q + (2/E.t)*z ∧
    E.cost m q old + E.credit m (E.step q g) (E.mix q) ≤ E.credit m q old + 3*((2/E.t)*z) := by
  have h := E.update m q g
  have hh := h.contraction.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) E.ht.le)))
  constructor
  · exact (le_add_of_nonneg_right h.saved_nonneg).trans hh
  have hp := mul_nonneg E.ht.le (E.positive m q)
  unfold cost credit V
  unfold pot at hp ⊢
  linarith only [hh,hp,h.motion]

theorem close_of_potential (q : State α) {r : ℝ} (hr : 0 ≤ r)
    (hp : E.pot m q ≤ E.t^2/2*r^2) (i : α) : |q.1 i-E.target m i| ≤ r := by
  have ht := E.ht
  have h : E.t^2/2 * Momentum.sq (q.1-E.target m) ≤ E.pot m q := by
    rw [← Split.radius_eq]
    unfold pot potential objective target
    linarith only [Split.min_radius m E.w E.a E.hd E.ht E.ht' q.1,
      radius_nn E.t q.2 (Split.price m E.δ E.t E.w E.a)]
  have hh := le_of_mul_le_mul_left (h.trans hp) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hr
  rw [sq_abs]
  exact (single_le_sum (f:=fun j => (q.1 j-E.target m j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hh

theorem loss_le (s : Bool) (u y : α → ℝ) :
    D (m s) E.δ (E.mark y s) (E.mark u s) / E.δ ≤ 4 * E.V m u y / E.δ^2 := by
  have hd := E.hd
  have he : D (m s) E.δ (E.mark y s) (E.mark u s) ≤ Split.losses m E.δ E.w y u := by
    cases s
    · exact le_add_of_nonneg_right (D_nn _ _ _ _)
    exact le_add_of_nonneg_left (D_nn _ _ _ _)
  unfold V objective exactGrad
  rw [Split.div_eq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hd.le, radius_nn E.t u y]

theorem mean_move (q : State α) (old : α → ℝ) (s : Bool) :
    ∀ᶠ N in fine, (travel (m s) N E.δ (E.mark (E.mix q) s) (E.mark old s))^2 ≤
      64*Fintype.card α * (E.cost m q old / E.δ^2) + 40*Fintype.card α := by
  filter_upwards [travel_between (m s) E.hd (E.mark (E.mix q) s) (E.mark old s)
    (E.mark q.1 s)] with N hN
  apply hN.trans
  have hh := mul_le_mul_of_nonneg_left (add_le_add (E.loss_le m s q.1 (E.mix q))
    (E.loss_le m s q.1 old)) (by positivity : 0 ≤ 16*(Fintype.card α:ℝ))
  exact (add_le_add hh le_rfl).trans_eq (by unfold cost; ring)

end Stage
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Stage.progress
#print axioms BatchMI.Smooth.Stage.mean_move
