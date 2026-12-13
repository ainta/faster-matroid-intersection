import WorkFrequent

/-!
# Isolated rare votes

The upper bound on conflicts is computed before classification. It counts
any other vote of sufficiently small true frequency, including duplicates.
Consequently the same estimate works for every accurate classification,
even if it depends on all the votes.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical
variable {A α : Type*} {b : ℕ}

theorem pair_eval [Fintype A] [Nonempty A] {i j : Fin b} (h : i ≠ j)
    (E : A → A → Prop) :
    pr (fun z : Fin b → A => E (z i) (z j)) = avg (fun a => pr (E a)) := by
  have hp := pr_replace i (fun _ : A => True) (fun z => E (z i) (z j))
  simp only [true_and,Function.update_self,Function.update_of_ne h.symm] at hp
  rw [hp,pr_prod]
  exact avg_congr fun a => pr_eval j (E a)

variable [DecidableEq α] {f Z : A → Finset α} {R S : Finset α}

def rivals (u : Fin b → Finset α) (S : Finset α) (i : Fin b) :=
  S ∩ (univ.erase i).biUnion u

@[simp] theorem mem_rivals {u : Fin b → Finset α} {i : Fin b} {x : α} :
    x ∈ rivals u S i ↔ x ∈ S ∧ ∃ j, j ≠ i ∧ x ∈ u j := by simp [rivals]

def isolated (f Z : A → Finset α) (R S : Finset α) (z : Fin b → A) :=
  univ.filter fun i => Hits (f (z i)) R ∧ ¬Hits (Z (z i)) (rivals (f ∘ z) S i)

def Many (f Z : A → Finset α) (R S : Finset α) (z : Fin b → A) :=
  b ≤ 128*(isolated f Z R S z).card

variable [Fintype A] [Nonempty A] {p : ℝ}

theorem conflict_pair (hf : Thin f) (hp : 0 ≤ p) (hs : ∀ x ∈ S, pr (fun a => x ∈ Z a) ≤ p)
    (i j : Fin b) :
    pr (fun z : Fin b → A => j ≠ i ∧ Hits (Z (z i)) (S ∩ f (z j))) ≤ p := by
  by_cases h : j = i
  · simpa [h,pr,flag] using hp
  simp only [ne_eq,h,not_false_eq_true,true_and]
  rw [pair_eval h (fun a a' => Hits (Z a') (S ∩ f a))]
  apply avg_le
  intro a
  rcases (S ∩ f a).eq_empty_or_nonempty with he|he
  · simpa [he,Hits,pr,flag] using hp
  obtain ⟨x,hx⟩ := he
  obtain ⟨hx,hf'⟩ := mem_inter.mp hx
  apply le_trans _ (hs x hx)
  apply pr_mono
  rintro a' ⟨y,hy,hm⟩
  rwa [← card_le_one.mp (hf a) y (mem_inter.mp hm).2 x hf']

theorem conflict_rate (hf : Thin f)
    (hs : ∀ x ∈ S, pr (fun a => x ∈ Z a) ≤ 1/(512*(b:ℝ))) (i : Fin b) :
    pr (fun z : Fin b → A => Hits (Z (z i)) (rivals (f ∘ z) S i)) ≤ 1/512 := by
  have hb : (0:ℝ) < b := by exact_mod_cast i.pos
  have hu := pr_exists (P := fun (j : Fin b) (z : Fin b → A) =>
    j ≠ i ∧ Hits (Z (z i)) (S ∩ f (z j))) (fun j => conflict_pair hf (by positivity) hs i j)
  apply le_trans _ (hu.trans _)
  · apply pr_mono
    rintro z ⟨x,hx,hr⟩
    obtain ⟨hx',j,hj,hm⟩ := mem_rivals.mp hr
    exact ⟨j,hj,x,hx,mem_inter.mpr ⟨hx',hm⟩⟩
  · rw [Fintype.card_fin]
    field_simp
    norm_num

theorem rare_rate (hf : Thin f) (hr : 1/32 ≤ mass f R) (hb : 0 < b)
    (hs : ∀ x ∈ S, pr (fun a => x ∈ Z a) ≤ 1/(512*(b:ℝ))) :
    1/256 ≤ pr (fun z : Fin b → A => Many f Z R S z) := by
  let good (i : Fin b) (z : Fin b → A) :=
    Hits (f (z i)) R ∧ ¬Hits (Z (z i)) (rivals (f ∘ z) S i)
  have lower (i : Fin b) : 1/64 ≤ pr (good i) := by
    have h1 := conflict_rate hf hs i
    have h2 : pr (fun z : Fin b → A => Hits (f (z i)) R) ≤
        pr (good i) + pr (fun z => Hits (Z (z i)) (rivals (f ∘ z) S i)) :=
      pr_split fun z hz => or_iff_not_imp_right.mpr (fun hn => ⟨hz,hn⟩)
    rw [pr_eval i (fun a => Hits (f a) R)] at h2
    unfold mass at hr
    linarith
  let X (z : Fin b → A) : ℝ := (isolated f Z R S z).card
  have he : (b:ℝ)*(1/64) ≤ avg X := by
    have h := sum_le_sum (s := univ) fun i _ => lower i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← avg_card univ good] at h
    refine h.trans_eq (avg_congr fun z => ?_)
    unfold X isolated good
    rw [filter_congr_decidable]
  have hmax (z : Fin b → A) : X z ≤ b := by
    unfold X
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin b)
  have ht := avg_tail X (c := (b:ℝ)/128) (by positivity) hmax
  have hp : (0:ℝ) < b := by positivity
  have hcmp : pr (fun z => b/128 ≤ X z) ≤ pr (fun z : Fin b → A => Many f Z R S z) := by
    apply pr_mono
    intro z hz
    rw [div_le_iff₀ (by norm_num),mul_comm] at hz
    unfold Many
    unfold X at hz
    exact_mod_cast hz
  apply le_trans _ hcmp
  apply le_of_mul_le_mul_left _ hp
  linarith

end BatchMI.Efficient
#print axioms BatchMI.Efficient.rare_rate
