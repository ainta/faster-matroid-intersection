import Resample

/-!
# Rank repair for a correlated choice of pair winners

Use a nominal ordering w and a realized ordering v. Each label in W is
the unwanted member of a pair. The labels in T are the desired winners
and the fixed inclusions. R is the prediction, U its inclusion set in W,
V the high-scoring members of W omitted by the prediction, and D the
low-scoring members of U. The actual greedy basis X need not be close to
the prediction on every outcome.

The combinatorial result compares the number of elements needed to repair
the rank of T with the error of the predictor, using only two elementary
frequency inequalities. The latter can be applied to any distribution
with finite support, including the distribution on ordering patterns
induced by continuous scores.
-/

noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical
variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Scan W in order w after a forced (possibly dependent) prefix J. -/
def scan (M : Rank α) (w : α → ℤ) (J W : Finset α) : Finset α :=
  W.filter fun e => Jump M (J ∪ (W ∩ before w e)) e

@[simp] theorem mem_scan {M : Rank α} {w : α → ℤ} {J W : Finset α} {e : α} :
    e ∈ scan M w J W ↔ e ∈ W ∧ Jump M (J ∪ (W ∩ before w e)) e := by simp [scan]

theorem scan_sub (M : Rank α) (w : α → ℤ) (J W : Finset α) :
    scan M w J W ⊆ W := filter_subset _ _

theorem keep_earlier {M : Rank α} {w : α → ℤ} {J T Q W : Finset α}
    (hJ : J ⊆ T) (hQ : Q ⊆ W) :
    scan M w T W ∩ Q ⊆ scan M w J Q := by
  intro e he
  obtain ⟨hs,hq⟩ := mem_inter.mp he
  exact mem_scan.mpr ⟨hq, (mem_scan.mp hs).2.sub
    (union_subset_union hJ (inter_subset_inter hQ Subset.rfl))⟩

theorem scan_rank (M : Rank α) (w : α → ℤ) (J W : Finset α) :
    M.r J + (scan M w J W).card = M.r (J ∪ W) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with h|h
    · simp [h,scan]
    obtain ⟨e,he,hl⟩ := last_item w h
    have hl' : W ∩ before w e = W.erase e := by
      ext x
      simp only [mem_inter,mem_erase]
      exact ⟨fun ⟨hx,hb⟩ => ⟨by rintro rfl; simp at hb,hx⟩,
        fun ⟨hne,hx⟩ => ⟨hx,(hl x hx).resolve_left hne⟩⟩
    have hs : (scan M w J W).erase e = scan M w J (W.erase e) := by
      ext x
      simp only [mem_erase,mem_scan]
      by_cases hx : x ≠ e ∧ x ∈ W
      · have hxe := (hl x hx.2).resolve_left hx.1
        have hnot : e ∉ before w x := by
          intro he'
          have h0 : e ∈ before w e := prefix_before w e x hxe he'
          simp at h0
        have hint : W.erase e ∩ before w x = W ∩ before w x := by
          ext y
          simp only [mem_inter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact hnot h.2,h.1⟩,h.2⟩⟩
        rw [hint, and_assoc]
      · simp only [← and_assoc, hx, false_and]
    have hi := ih (W.erase e) (erase_ssubset he)
    rw [← hs] at hi
    have hJ : J ∪ W = insert e (J ∪ W.erase e) := by rw [← union_insert,insert_erase he]
    rw [hJ]
    by_cases hk : e ∈ scan M w J W
    · obtain ⟨_,hj⟩ := mem_scan.mp hk
      rw [hl'] at hj
      have hu := M.unit (J ∪ W.erase e) e
      have hc := card_erase_add_one hk
      unfold Jump at hj
      omega
    · have hj : ¬Jump M (J ∪ W.erase e) e := by
        intro hj
        apply hk
        rw [mem_scan,hl']
        exact ⟨he,hj⟩
      rwa [flat_eq hj, ← erase_eq_of_notMem hk] 

/-- An unordered basis of a set of labels already fixes part of the rank
of every new prefix, regardless of the number of changed priorities. -/
theorem residual_prefix (M : Rank α) (w : α → ℤ) (A Q : Finset α)
    (hA : M.Indep A) (hQ : IsPrefix w Q) :
    M.r Q - M.r (A ∩ Q) ≤ (greedy M w \ A).card := by
  rw [(greedy_prefix M w Q hQ).2, hA.subset (inter_subset_left (s₂ := Q))]
  have hs : greedy M w ∩ Q ⊆ (A ∩ Q) ∪ (greedy M w \ A) := by
    intro e he
    obtain ⟨hg,hq⟩ := mem_inter.mp he
    by_cases ha : e ∈ A
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hq⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hg,ha⟩))
  have h := (card_le_card hs).trans (card_union_le _ _)
  omega


theorem first_uncovered (w : α → ℤ) {U : Finset α} (h : U.Nonempty) :
    ∃ e ∈ U, ∀ x ∈ U, x ∉ before w e := by
  obtain ⟨a,ha,hmin⟩ := U.exists_min_image w h
  let T := U.filter (fun x => w x = w a)
  have hT : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let e := T.min' hT
  obtain ⟨he,hw⟩ := mem_filter.mp (show e ∈ T from min'_mem T hT)
  refine ⟨e,he,?_⟩
  intro x hx hb
  rw [mem_before,hw] at hb
  rcases hb with hh | ⟨hh,hxe⟩
  · exact (not_lt_of_ge (hmin x hx)) hh
  exact (not_lt_of_ge (show e ≤ x from min'_le T x (mem_filter.mpr ⟨hx,hh⟩))) hxe

/-- Spanning by earlier elements of an order is transitive. -/
theorem ordered_flat (M : Rank α) (w : α → ℤ) (C U : Finset α)
    (h : ∀ x ∈ U, ¬Jump M (C ∪ (U ∩ before w x)) x) :
    ∀ x ∈ U, ¬Jump M C x := by
  intro x hx hj
  let T := U.filter (Jump M C)
  obtain ⟨e,he,ho⟩ := first_uncovered w (show T.Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,hj⟩⟩)
  obtain ⟨hu,hj'⟩ := mem_filter.mp he
  apply h e hu
  apply jump_spanned hj'
  intro y hy
  rcases mem_union.mp hy with ha|hb
  · exact fun hz => hz.out ha
  exact fun hz => ho y (mem_filter.mpr ⟨(mem_inter.mp hb).1,hz⟩) (mem_inter.mp hb).2

theorem greedy_covers (M : Rank α) (v : α → ℤ) (x : α) :
    ¬Jump M (greedy M v ∩ insert x (before v x)) x := by
  have h := (greedy_prefix M v _ (prefix_insert_before v x)).2
  intro hj
  unfold Jump at hj
  have hu : insert x (greedy M v ∩ insert x (before v x)) ⊆ insert x (before v x) :=
    insert_subset (mem_insert_self _ _) inter_subset_right
  exact (Nat.not_lt_of_le (M.mono hu)) ((h.trans
    (greedy_prefix M v _ (prefix_insert_before v x)).1.symm) ▸ hj)

theorem greedy_size (M : Rank α) (v : α → ℤ) :
    (greedy M v).card = M.r univ := by
  simpa using (greedy_prefix M v univ (fun _ _ => subset_univ _)).2.symm

/-- X taken in the realized order can keep at most |R|-|H| members of R.
H is any set of low rejected predictions. V consists of high outsiders. -/
theorem displaced (M : Rank α) (w v : α → ℤ) (R V H : Finset α)
    (hH : H ⊆ R) (hV : Disjoint V R)
    (hs : ∀ x ∈ H, ¬Jump M ((R \ H) ∪ ((H ∪ V) ∩ before w x)) x)
    (hcross : ∀ x ∈ H, ∀ y ∈ V, x ∈ before v y → x ∈ before w y) :
    H.card ≤ (R \ greedy M v).card := by
  let X := greedy M v
  let C := (R \ H) ∪ (X \ R)
  have hC : X ⊆ C ∪ H := by
    intro e he
    by_cases hx : e ∈ H
    · exact mem_union.mpr (.inr hx)
    apply mem_union_left
    by_cases hr : e ∈ R
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hr,hx⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨he,hr⟩))
  have flat : ∀ x ∈ H ∪ V, ¬Jump M C x := by
    apply ordered_flat M w
    intro x hx hj
    rcases mem_union.mp hx with hh|hv
    · exact hs x hh (hj.sub (union_subset_union (subset_union_left) Subset.rfl))
    apply greedy_covers M v x
    apply hj.sub
    intro y hy
    obtain ⟨hyx,hb⟩ := mem_inter.mp hy
    rcases mem_union.mp (hC hyx) with hc|hyh
    · exact mem_union.mpr (.inl hc)
    have hne : y ≠ x := by
      rintro rfl
      exact disjoint_left.mp hV hv (hH hyh)
    exact mem_union.mpr (.inr (mem_inter.mpr ⟨mem_union_left _ hyh,
      hcross y hyh x hv ((mem_insert.mp hb).resolve_left hne)⟩))
  have h₁ := flat_union (M := M) (S := C) (T := H) (fun x hx => flat x (mem_union_left _ hx))
  have h₂ := M.mono hC
  have h₃ := rank_le_card M C
  have h₄ : C.card ≤ (R \ H).card + (X \ R).card := card_union_le _ _
  have h₅ := card_sdiff_add_card_eq_card hH
  have h₆ := card_sdiff_add_card_inter X R
  have h₇ := card_sdiff_add_card_inter R X
  rw [inter_comm] at h₇
  have hi : M.r X = X.card := greedy_indep M v
  change H.card ≤ (R \ X).card
  omega


/-- Rejected unwanted predictions when only high outsiders are retained. -/
def dropped (M : Rank α) (w : α → ℤ) (W R V : Finset α) :=
  (R ∩ W) \ scan M w (R \ W) ((R ∩ W) ∪ V)

theorem dropped_sub (M : Rank α) (w : α → ℤ) (W R V : Finset α) :
    dropped M w W R V ⊆ R ∩ W := sdiff_subset

theorem dropped_high (M : Rank α) (w v : α → ℤ) (T W R V : Finset α)
    (hR : R ⊆ T ∪ W) (hV : V ⊆ W \ R) :
    (scan M w T W ∩ V).card ≤ (dropped M w W R V).card + (greedy M v \ R).card := by
  let J := R \ W
  let U := R ∩ W
  let S := scan M w J (U ∪ V)
  have h₁ : J ⊆ T := fun _ hy => (mem_union.mp (hR (mem_sdiff.mp hy).1)).resolve_right
    (mem_sdiff.mp hy).2
  have h₂ : U ∪ V ⊆ W := union_subset inter_subset_right (hV.trans sdiff_subset)
  have hp : scan M w T W ∩ V ⊆ S := by
    apply Subset.trans _ (keep_earlier h₁ h₂)
    exact inter_subset_inter Subset.rfl subset_union_right
  have hd : Disjoint (scan M w T W ∩ V) (U ∩ S) := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp (hV (mem_inter.mp hx).2)).2
      (mem_inter.mp (mem_inter.mp hy).1).1
  have hc := card_le_card (union_subset hp (inter_subset_right (s₁ := U)))
  rw [card_union_of_disjoint hd] at hc
  have h₃ : M.r J + S.card ≤ M.r univ :=
    (scan_rank M w J (U ∪ V)).trans_le (M.mono (subset_univ _))
  have h₄ : M.r R ≤ M.r J + U.card := by
    have h : R ⊆ J ∪ U := by
      intro e he
      by_cases hw : e ∈ W
      · exact mem_union_right _ (mem_inter.mpr ⟨he,hw⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨he,hw⟩)
    exact (M.mono h).trans (add_rank_le _ _ _)
  have h₅ := rank_le_sdiff M R (greedy M v)
  rw [show M.r (greedy M v) = M.r univ from
    (greedy_indep M v).trans (greedy_size M v)] at h₅
  have h₆ := card_sdiff_add_card_inter U S
  change _ ≤ (U \ S).card + _
  omega

theorem dropped_low (M : Rank α) (w v : α → ℤ) (W R V D : Finset α)
    (hV : V ⊆ W \ R)
    (hcross : ∀ x ∈ D, ∀ y ∈ V, x ∈ before v y → x ∈ before w y) :
    (dropped M w W R V ∩ D).card ≤ (R \ greedy M v).card := by
  let H := dropped M w W R V ∩ D
  have hH : H ⊆ R ∩ W := inter_subset_left.trans (dropped_sub _ _ _ _ _)
  have hd : Disjoint V R := by
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hV hx)).2)
  apply displaced M w v _ V _ (hH.trans inter_subset_left) hd _
    (fun x hx => hcross x (mem_inter.mp hx).2)
  intro x hx hj
  have hh := mem_sdiff.mp (mem_inter.mp hx).1
  apply hh.2
  apply mem_scan.mpr
  refine ⟨mem_union_left _ hh.1,hj.sub ?_⟩
  intro e he
  rcases mem_union.mp he with h | h
  · obtain ⟨hr,hn⟩ := mem_sdiff.mp h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hr,fun hm => hn (mem_inter.mp (hH hm)).2⟩)
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  rcases mem_union.mp ha with hu|hv
  · by_cases hh' : e ∈ H
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ hh',hb⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp hu).1,hh'⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ hv,hb⟩)

theorem recovery_gap (M : Rank α) (w v : α → ℤ) (T W R : Finset α)
    (hR : R ⊆ T ∪ W) :
    M.r univ ≤ M.r T + (scan M w T W).card + (greedy M v \ R).card := by
  rw [scan_rank]
  have h := rank_le_sdiff M R (greedy M v)
  rw [show M.r (greedy M v) = M.r univ from
    (greedy_indep M v).trans (greedy_size M v)] at h
  exact h.trans (Nat.add_le_add_right (M.mono hR) _)


/-- Probability weights on finite ordering and score-comparison patterns. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ o, 0 ≤ mass o
  total : ∑ o, mass o = 1

namespace Law
variable {Ω : Type*} [Fintype Ω] (p : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ o, p.mass o * f o
def prob (P : Ω → Prop) : ℝ := p.mean fun o => flag (P o)
def count (A : Ω → Finset α) : ℝ := p.mean fun o => (A o).card

theorem mono {f g : Ω → ℝ} (h : ∀ o, f o ≤ g o) : p.mean f ≤ p.mean g :=
  sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (p.pos o)

theorem add (f g : Ω → ℝ) : p.mean (fun o => f o + g o) = p.mean f + p.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem const (c : ℝ) : p.mean (fun _ => c) = c := by rw [mean,← sum_mul,p.total,one_mul]

omit [Fintype α] [LinearOrder α] in
theorem count_nn (A : Ω → Finset α) : 0 ≤ p.count A :=
  sum_nonneg fun o _ => mul_nonneg (p.pos o) (Nat.cast_nonneg _)

omit [Fintype α] in
theorem part (S : Finset α) (A : Ω → Finset α) :
    p.count (fun o => S ∩ A o) = ∑ x ∈ S, p.prob (fun o => x ∈ A o) := by
  unfold count prob mean
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  rw [← mul_sum]
  congr 1
  have h : S ∩ A o = S.filter (fun i => i ∈ A o) := by ext; simp
  change ((S ∩ A o).card : ℝ) = ∑ i ∈ S, flag (i ∈ A o)
  rw [h, ← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A o <;> simp [hi]

theorem count_all (A : Ω → Finset α) :
    p.count A = ∑ x, p.prob (fun o => x ∈ A o) := by simpa using p.part univ A

end Law

/-- The realized sets and orders used in the rank comparison. -/
structure Outcome (α : Type*) where
  order : α → ℤ
  pred : Finset α
  high : Finset α
  low : Finset α

def errors {Ω : Type*} [Fintype Ω] (M : Rank α) (p : Law Ω) (F : Ω → Outcome α) :=
    p.count (fun o => (F o).pred \ greedy M (F o).order) +
    p.count (fun o => greedy M (F o).order \ (F o).pred)

/-- Repair rank for any fixed target. The hypotheses about probability
are local lower bounds. They allow arbitrary dependence across outcomes.
In the application, b = a/8. -/
theorem repair_rank {Ω : Type*} [Fintype Ω] (M : Rank α) (w : α → ℤ) (T W : Finset α)
    (p : Law Ω) (F : Ω → Outcome α)
    (hR : ∀ o, (F o).pred ⊆ T ∪ W) (hV : ∀ o, (F o).high ⊆ W \ (F o).pred)
    (hc : ∀ o, ∀ x ∈ (F o).low, ∀ y ∈ (F o).high, x ∈ before (F o).order y → x ∈ before w y)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (high : ∀ x ∈ W, b ≤ p.prob (fun o => x ∈ (F o).high))
    (low : ∀ x, a * p.prob (fun o => x ∈ dropped M w W (F o).pred (F o).high) ≤
      p.prob (fun o => x ∈ dropped M w W (F o).pred (F o).high ∩ (F o).low)) :
    a*b*((M.r univ : ℝ) - M.r T) ≤ 2 * errors M p F := by
  let P := scan M w T W
  let X := fun o => greedy M (F o).order
  let R := fun o => (F o).pred
  let H := fun o => dropped M w W (R o) (F o).high
  let A := p.count (fun o => R o \ X o)
  let B := p.count (fun o => X o \ R o)
  have hA : 0 ≤ A := p.count_nn _
  have hB : 0 ≤ B := p.count_nn _
  have L : a*p.count H ≤ A := by
    calc
      _ ≤ p.count (fun o => H o ∩ (F o).low) := by
        rw [p.count_all H, p.count_all, mul_sum]
        exact sum_le_sum (fun x _ => low x)
      _ ≤ A := by
        apply p.mono
        intro o
        exact_mod_cast dropped_low M w (F o).order W (R o) (F o).high (F o).low (hV o) (hc o)
  have U : b*P.card ≤ p.count H + B := by
    calc
      _ ≤ p.count (fun o => P ∩ (F o).high) := by
        rw [p.part P (fun o => (F o).high),mul_comm,← nsmul_eq_mul,← sum_const]
        exact sum_le_sum (fun x hx => high x (scan_sub _ _ _ _ hx))
      _ ≤ p.count H + B := by
        unfold B Law.count
        rw [← p.add]
        apply p.mono
        intro o
        exact_mod_cast dropped_high M w (F o).order T W (R o) (F o).high (hR o) (hV o)
  have Q : (M.r univ : ℝ) ≤ (M.r T : ℝ) + P.card + B := by
    calc
      _ = p.mean (fun _ => (M.r univ : ℝ)) := (p.const _).symm
      _ ≤ p.mean (fun o => (M.r T : ℝ) + P.card + (X o \ R o).card) := by
        apply p.mono
        intro o
        exact_mod_cast recovery_gap M w (F o).order T W (R o) (hR o)
      _ = _ := by rw [p.add,p.const]; rfl
  have h1 : a*b*(P.card : ℝ) ≤ A+B := by
    have t := mul_le_mul_of_nonneg_left U ha
    nlinarith [mul_le_mul_of_nonneg_right ha' hB]
  have h2 : a*b*B ≤ B := by
    have hab := mul_le_mul ha' hb' hb zero_le_one
    simpa using mul_le_mul_of_nonneg_right hab hB
  change _ ≤ 2*(A+B)
  nlinarith [mul_le_mul_of_nonneg_left Q (mul_nonneg ha hb)]

end BatchMI.Smooth

#print axioms BatchMI.Smooth.repair_rank
#print axioms BatchMI.Smooth.residual_prefix

