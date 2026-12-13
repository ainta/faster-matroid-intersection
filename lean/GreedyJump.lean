import BoundedDiff

/-!
# From motion of scores to the number of query passes

Couple the two greedy bases with the same noise vector. One changed
coordinate can change the distance by at most two. Its mean square
is controlled by the loss at the original scores.
-/
noncomputable section
namespace BatchMI.Smooth.Logistic
open Finset Filter Topology BatchMI.Finite Scores
open scoped Classical

variable {α : Type*} [Fintype α] [LinearOrder α] (M : Rank α) {δ : ℝ}

def jump (N : ℕ) (δ : ℝ) (y x : α → ℝ) (o : α → Draw N) :=
  (chosen M (y+disturb N δ o) \ chosen M (x+disturb N δ o)).card

def travel (N : ℕ) (δ : ℝ) (y x : α → ℝ) :=
  avg (fun o => (jump M N δ y x o : ℝ))

theorem travel_eq (N : ℕ) (δ : ℝ) (y x : α → ℝ) :
    travel M N δ y x = changes M (Law.uniform _) (disturb N δ) y x :=
  (Law.uniform_mean _).symm

omit [Fintype α] in
theorem transfer_count (A B C D : Finset α) (ha : (A \ C).card ≤ 1) (hb : (D \ B).card ≤ 1) :
    ((A \ B).card:ℝ) - (C \ D).card ≤ 2 := by
  have hs : A \ B ⊆ (C \ D) ∪ ((A \ C) ∪ (D \ B)) := by
    intro i
    simp
    tauto
  rw [sub_le_iff_le_add']
  norm_cast
  have h := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le (A \ C) (D \ B)
  omega

theorem jump_bound (N : ℕ) (δ : ℝ) (y x : α → ℝ) (i : α) (o v : α → Draw N)
    (h : ∀ j, j ≠ i → o j = v j) :
    |(jump M N δ y x o:ℝ) - jump M N δ y x v| ≤ 2 := by
  have he (w : α → ℝ) (j : α) (hj : j ≠ i) :
      (w+disturb N δ o) j = (w+disturb N δ v) j := by simp [disturb,h j hj]
  have he' (w : α → ℝ) (j : α) (hj : j ≠ i) := (he w j hj).symm
  exact abs_sub_le_iff.mpr
    ⟨transfer_count _ _ _ _ (single_count M (he y)) (single_count M (he' x)),
      transfer_count _ _ _ _ (single_count M (he' y)) (single_count M (he x))⟩

theorem jump_tail (N : ℕ) (δ : ℝ) (y x : α → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card α ≤ k^2) (L : ℕ) :
    pr (fun o => travel M N δ y x + k*(L:ℝ) < jump M N δ y x o) ≤
      Real.exp (1-(L:ℝ)/4) :=
  Exposure.tail _ (jump_bound M N δ y x) hk hn L

theorem travel_square (hd : 0 < δ) (y x : α → ℝ) :
    ∀ᶠ N in fine, (travel M N δ y x)^2 ≤
      8*Fintype.card α * (D M δ y x / δ) + 10*Fintype.card α := by
  rcases isEmpty_or_nonempty α with h|h
  · apply Eventually.of_forall
    intro N
    have he (o) : jump M N δ y x o = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_univ _).trans (Fintype.card_eq_zero_iff.mpr h).le)
    simp [travel,he]
  have hh := (fine_mesh.const_mul (2*(Fintype.card α:ℝ))).eventually_lt_const
    (show 2*(Fintype.card α:ℝ)*0 < 1 by simp)
  filter_upwards [hh,(to_loss M δ y x).eventually_lt_const
    (lt_add_of_pos_right _ hd)] with N he hl
  have hz := coupled_grid M y x _ hd (mul_nonneg (by norm_num) (mesh_pos N).le)
    (grid_spread N hd)
  change δ * (changes M (Law.uniform _) (disturb N δ) y x)^2 ≤
      8*Fintype.card α * loss M (Law.uniform _) (disturb N δ) y x +
        2*δ*((Fintype.card α:ℝ)*(2*mesh N))^2 at hz
  have hs : ((Fintype.card α:ℝ)*(2*mesh N))^2 ≤ Fintype.card α := by
    have hn : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α:=α)
    apply le_trans _ hn
    have hm : 0 ≤ mesh N := (mesh_pos N).le
    exact pow_le_one₀ (by positivity) (by linarith)
  rw [travel_eq]
  apply le_of_mul_le_mul_left _ hd
  apply hz.trans
  have ha := mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ 8*(Fintype.card α:ℝ))
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*δ by positivity)
  rw [mul_add,mul_left_comm δ,mul_div_cancel₀ _ hd.ne']
  linarith only [ha,hb]

theorem travel_between (hd : 0 < δ) (y x u : α → ℝ) :
    ∀ᶠ N in fine, (travel M N δ y x)^2 ≤
      16*Fintype.card α * (D M δ y u/δ + D M δ x u/δ) + 40*Fintype.card α := by
  filter_upwards [travel_square M hd y u,travel_square M hd x u] with N h₁ h₂
  have ht : travel M N δ y x ≤ travel M N δ y u + travel M N δ x u := by
    rw [travel_eq,travel_eq,travel_eq,changes_symm M _ _ x u]
    exact changes_triangle _ _ _ _ _ _
  have hn : 0 ≤ travel M N δ y x := avg_nonneg (fun _ => by positivity)
  apply (pow_le_pow_left₀ hn ht 2).trans
  linarith only [h₁,h₂,sq_nonneg (travel M N δ y u-travel M N δ x u)]

end BatchMI.Smooth.Logistic
#print axioms BatchMI.Smooth.Logistic.jump_tail
#print axioms BatchMI.Smooth.Logistic.travel_between
