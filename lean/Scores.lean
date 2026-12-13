import Repair

/-! # Greedy maximization of real scores, including ties
Use the negative count of strictly lower scores to encode a real priority
order in the integer order used by the decision trees.
-/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α]

def order (u : α → ℝ) (i : α) : ℤ :=
  -((univ.filter fun j => u j < u i).card : ℤ)

omit [LinearOrder α] in
theorem reverse {u : α → ℝ} {i j : α} (h : u i < u j) : order u j < order u i := by
  have ht : (univ.filter fun k => u k < u i) ⊂ univ.filter fun k => u k < u j := by
    constructor
    · exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩
    intro hn
    exact lt_irrefl (u i) (mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  have hh := card_lt_card ht
  unfold order
  omega

omit [LinearOrder α] in
theorem order_eq {u : α → ℝ} {i j : α} (h : u i = u j) : order u i = order u j := by
  unfold order
  rw [h]

theorem higher {u : α → ℝ} {i j : α} :
    i ∈ before (order u) j ↔ u j < u i ∨ (u i = u j ∧ i < j) := by
  rw [mem_before]
  rcases lt_trichotomy (u i) (u j) with h|h|h
  · simp [h.not_gt,h.ne,(reverse h).not_gt,(reverse h).ne']
  · simp [h,order_eq h]
  exact iff_of_true (.inl (reverse h)) (.inl h)

def chosen (M : Rank α) (u : α → ℝ) := greedy M (order u)
def score (u : α → ℝ) (A : Finset α) := ∑ i ∈ A, u i

omit [Fintype α] in
theorem same_height (x : α → ℝ) (A P : Finset α) (e : α) (h : e ∈ P) (t : ℝ) :
    (∑ i ∈ A ∩ P, (x i-t)) =
    (∑ i ∈ A ∩ P.erase e, (x i-x e)) + (A ∩ P).card * (x e-t) := by
  have he : A ∩ P.erase e = (A ∩ P).erase e := by ext; simp; tauto
  rw [he]
  have hh : (∑ i ∈ (A ∩ P).erase e, (x i-x e)) = ∑ i ∈ A ∩ P, (x i-x e) := by
    by_cases ha : e ∈ A
    · simpa using add_sum_erase (A ∩ P) (fun i => x i-x e) (mem_inter.mpr ⟨ha,h⟩)
    rw [erase_eq_of_notMem (by simp [ha])]
  rw [hh]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem greedy_weight (M : Rank α) (x : α → ℝ) {A : Finset α} (ha : M.Indep A)
    (P : Finset α) (hp : IsPrefix (order x) P) (t : ℝ) (ht : ∀ i ∈ P, t ≤ x i) :
    (∑ i ∈ A ∩ P, (x i-t)) ≤ ∑ i ∈ chosen M x ∩ P, (x i-t) := by
  induction P using Finset.strongInductionOn generalizing t with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨e,he,hl⟩ := last_item (order x) he
    have h1 : P.erase e = before (order x) e := by
      ext z
      rw [mem_erase]
      refine ⟨fun h => (hl z h.2).resolve_left h.1,fun h => ⟨?_,hp e he h⟩⟩
      intro ht
      subst z
      simp at h
    have h2 : IsPrefix (order x) (P.erase e) := by rw [h1]; exact prefix_before _ _
    have h3 : ∀ i ∈ P.erase e, x e ≤ x i := by
      rw [h1]
      intro i hi
      rcases higher.mp hi with h|h
      · exact h.le
      exact h.1.symm.le
    have hc : (A ∩ P).card ≤ (chosen M x ∩ P).card :=
      (ha.subset (inter_subset_left (s₂:=P))).symm.trans_le
        ((M.mono inter_subset_right).trans_eq (greedy_prefix M (order x) P hp).2)
    rw [same_height x A P e he,same_height x (chosen M x) P e he]
    exact add_le_add (ih _ (erase_ssubset he) h2 (x e) h3)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sub_nonneg.mpr (ht e he)))

theorem optimum (M : Rank α) (x : α → ℝ) {A : Finset α} (ha : M.Indep A)
    (hr : A.card = M.r univ) : score x A ≤ score x (chosen M x) := by
  let t := -(∑ i, |x i|)
  have ht (i : α) (_ : i ∈ (univ : Finset α)) : t ≤ x i :=
    (neg_le_neg (single_le_sum (f:=fun i => |x i|)
      (fun _ _ => abs_nonneg _) (mem_univ i))).trans (neg_abs_le _)
  have h := greedy_weight M x ha univ (fun _ _ => subset_univ _) t ht
  simpa only [inter_univ,sum_sub_distrib,sum_const,nsmul_eq_mul,hr,chosen,greedy_size,
    sub_le_sub_iff_right,score] using h

theorem stay (M : Rank α) {x y : α → ℝ} {i : α} (h : i ∈ chosen M x)
    (hi : x i ≤ y i) (ho : ∀ j, j ≠ i → y j ≤ x j) : i ∈ chosen M y := by
  apply mem_greedy.mpr
  apply M.diminishing _ (mem_greedy.mp h)
  intro j hj
  have hn : j ≠ i := by intro h; subst j; simp at hj
  rw [higher] at hj ⊢
  rcases hj with hl|⟨he,hji⟩
  · exact .inl (lt_of_le_of_lt hi (hl.trans_le (ho _ hn)))
  rcases (hi.trans (he.symm.le.trans (ho _ hn))).eq_or_lt with h|h
  · exact .inr ⟨h.symm,hji⟩
  exact .inl h

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.optimum
#print axioms BatchMI.Smooth.Scores.stay

