import Split

/-!
# Existence and stability of the exact price split

A gradient step maps a compact box into itself. At a minimum on that
box the step must be zero. A comparison at the largest difference of
two prices then converts coordinate residuals into price errors.
-/
noncomputable section
namespace BatchMI.Smooth.Split
open Finset Logistic Momentum
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (m : Contest α)
variable {δ t : ℝ} (w a : α → ℝ)

omit [LinearOrder α] in
theorem sq_eq_zero {x : α → ℝ} (hx : Momentum.sq x ≤ 0) : x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm ((single_le_sum (f:=fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hx) (sq_nonneg _))

theorem scalar_box {p u b r : ℝ}
    (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (hr : t^2*r = δ/4)
    (hp : u-r ≤ p ∧ p ≤ u+r) (hb : -1 ≤ b ∧ b ≤ 1) :
    u-r ≤ p - (4*t^2*(p-u)-δ*b)/4 ∧ p - (4*t^2*(p-u)-δ*b)/4 ≤ u+r := by
  have h : 0 ≤ 1 - t^2 := by nlinarith
  constructor
  · linarith only [hr,mul_le_mul_of_nonneg_left hp.1 h,mul_le_mul_of_nonneg_left hb.1 hd.le]
  linarith only [hr,mul_le_mul_of_nonneg_left hp.2 h,mul_le_mul_of_nonneg_left hb.2 hd.le]

theorem root_exists (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ p, residual m δ t w a p = 0 := by
  let r := δ/4/t^2
  have hr : t^2*r = δ/4 := mul_div_cancel₀ _ (by positivity)
  have hn : 0 ≤ r := by unfold r; positivity
  let box := Set.Icc (fun i => a i-r) (fun i => a i+r)
  have hc : IsCompact box := isCompact_Icc
  have ha : a ∈ box := ⟨fun i => sub_le_self _ hn,fun i => le_add_of_nonneg_right hn⟩
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨a,ha⟩ (continuous_F m w a δ t).continuousOn
  let g := grad m δ t w a p
  have hs (i : α) := scalar_box hd ht ht' hr (u:=a i) (p:=p i) ⟨hp.1 i,hp.2 i⟩
    (gap_bound m w p δ i)
  have h₁ : p-g ∈ box := ⟨fun i => (hs i).1,fun i => (hs i).2⟩
  have h₂ : F m δ t w a p ≤ F m δ t w a (p-g) := hmin h₁
  have h₃ := upper m w a p hd ht ht' (p-g)
  have hi : ip (grad m δ t w a p) (p-g-p) = -Momentum.sq g := by
    rw [show p-g-p = -g by abel]
    simp [ip,Momentum.sq,g,pow_two]
  have he : Momentum.sq (p-g-p) = Momentum.sq g := by
    rw [show p-g-p = -g by abel]; simp [Momentum.sq]
  rw [hi,he] at h₃
  have hz : g = 0 := sq_eq_zero (by linarith only [h₂,h₃])
  refine ⟨p,?_⟩
  funext i
  have hh : residual m δ t w a p i / 4 = 0 := congrFun hz i
  exact (div_eq_zero_iff.mp hh).resolve_right (by norm_num)

def price (δ t : ℝ) (w a : α → ℝ) :=
  Classical.epsilon (fun p => residual m δ t w a p = 0)

theorem root (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    residual m δ t w a (price m δ t w a) = 0 :=
  Classical.epsilon_spec (root_exists m w a hd ht ht')

theorem first_order (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (i : α) :
    gap m δ w (price m δ t w a) i =
      (4*t^2/δ)*((price m δ t w a) i - a i) := by
  have h := congrFun (root m w a hd ht ht') i
  unfold residual at h
  rw [div_mul_eq_mul_div,eq_div_iff hd.ne']
  simp only [Pi.zero_apply] at h
  linarith

theorem min_radius (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (x : α → ℝ) :
    F m δ t w a (price m δ t w a) + radius t x (price m δ t w a) ≤ F m δ t w a x := by
  have hg : grad m δ t w a (price m δ t w a) = 0 := by
    funext i
    simp only [grad,root m w a hd ht ht',Pi.zero_apply,zero_div]
  simpa only [hg,Stages.ip_zero,add_zero] using lower m w a (price m δ t w a) hd t x

theorem minimum (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (x : α → ℝ) :
    F m δ t w a (price m δ t w a) ≤ F m δ t w a x :=
  le_trans (le_add_of_nonneg_right (radius_nn _ _ _)) (min_radius m w a hd ht ht' x)

theorem residual_max (hd : 0 < δ) (t : ℝ) (p q : α → ℝ)
    (i : α) (h : ∀ j, p j-q j ≤ p i-q i) :
    4*t^2*(p i-q i) ≤ residual m δ t w a p i - residual m δ t w a q i := by
  have hl : prob (m false) δ (w-p) i ≤ prob (m false) δ (w-q) i :=
    prob_monotone _ _ _ _ fun j => by simp only [Pi.sub_apply]; linarith [h j]
  have hr : prob (m true) δ q i ≤ prob (m true) δ p i := prob_monotone _ _ _ _ h
  have hg : gap m δ w p i ≤ gap m δ w q i := sub_le_sub hl hr
  unfold residual
  linarith only [mul_le_mul_of_nonneg_left hg hd.le]

theorem price_error (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2) (p : α → ℝ)
    {r : ℝ} (h : ∀ j, |residual m δ t w a p j| ≤ 4*t^2*r) (i : α) :
    |p i - price m δ t w a i| ≤ r := by
  let z := price m δ t w a
  have hu (p q : α → ℝ) (hp : ∀ j,
      residual m δ t w a p j - residual m δ t w a q j ≤ 4*t^2*r) :
      p i-q i ≤ r := by
    obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun j => p j-q j) ⟨i,mem_univ i⟩
    apply (hj i (mem_univ i)).trans
    exact le_of_mul_le_mul_left ((residual_max m w a hd t p q j
      (fun k => hj k (mem_univ k))).trans (hp j)) (by positivity)
  apply abs_sub_le_iff.mpr
  have hz (j) : residual m δ t w a z j = 0 := congrFun (root m w a hd ht ht') j
  exact ⟨hu p z (fun j => by rw [hz,sub_zero]; exact (abs_le.mp (h j)).2),
    hu z p (fun j => by rw [hz,zero_sub]; linarith [(abs_le.mp (h j)).1])⟩

theorem price_center (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (b : α → ℝ) {r : ℝ} (h : ∀ i, |b i-a i| ≤ r) (i : α) :
    |price m δ t w b i - price m δ t w a i| ≤ r := by
  apply price_error m w a hd ht ht' _ _ i
  intro j
  have hh : residual m δ t w a (price m δ t w b) j = 4*t^2*(b j-a j) := by
    have he := congrFun (root m w b hd ht ht') j
    simp only [residual,Pi.zero_apply] at he ⊢
    linarith
  rw [hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*t^2)]
  exact mul_le_mul_of_nonneg_left (h j) (by positivity)

end BatchMI.Smooth.Split
#print axioms BatchMI.Smooth.Split.root
#print axioms BatchMI.Smooth.Split.price_error
