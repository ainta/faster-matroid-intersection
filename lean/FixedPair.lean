import PairThreshold
import BitStats

/-! # Applying the fixed-background dichotomy to a product law -/
noncomputable section
namespace BatchMI.Smooth.Scores
open Finset BatchMI.Finite Product Bits
open scoped Classical

variable {α S : Type*} [LinearOrder α] [Fintype α]
variable {i j : α}

theorem background_nest {u v : α → ℝ}
    (h : ∀ k, k ≠ i → k ≠ j → u k = v k) (x y : α) :
    bg (order u) i j x ⊆ bg (order v) i j y ∨
    bg (order v) i j y ⊆ bg (order u) i j x := by
  by_contra! hu
  obtain ⟨a,ha,hna⟩ := not_subset.mp hu.1
  obtain ⟨b,hb,hnb⟩ := not_subset.mp hu.2
  simp only [bg,mem_erase] at ha hb hna hnb
  have hn₁ : a ∉ before (order v) y := fun h => hna ⟨ha.1,ha.2.1,h⟩
  have hn₂ : b ∉ before (order u) x := fun h => hnb ⟨hb.1,hb.2.1,h⟩
  have hab : a ≠ b := fun e => hn₂ (e ▸ ha.2.2)
  rcases comparable_scores hab (order u) with h₁|h₂
  · have h₃ : a ∈ before (order u) b := mem_before.mpr h₁
    rw [higher,h a ha.2.1 ha.1,h b hb.2.1 hb.1] at h₃
    exact hn₁ (prefix_before (order v) y b hb.2.2 (higher.mpr h₃))
  exact hn₂ (prefix_before (order u) x a ha.2.2 (mem_before.mpr h₂))

theorem background_agree (u v : α → ℝ) (h : ∀ k, k ≠ j → u k = v k)
    (hij : i ≠ j) :
    bg (order u) i j i = bg (order v) i j i := by
  ext k
  simp only [bg_at,mem_erase,higher]
  exact and_congr_right fun hkj => by rw [h k hkj,h i hij]

def event (M : Rank α) (z : α → S → ℝ) (i : α) (o : α → S) :=
  i ∈ chosen M (independent_noise z o)
def beats (z : α → S → ℝ) (i j : α) (o : α → S) :=
  i ∈ before (order (independent_noise z o)) j

/-- Replace the scores of all outside elements by a single fixed realization. -/
def frozen (z : α → S → ℝ) (i j : α) (b : α → S) (o : α → S) :=
  independent_noise z (patch {i,j} b o)

omit [Fintype α] in
theorem frozen_coord (z : α → S → ℝ) (b : α → S) (o : α → S) :
    frozen z i j b o i = z i (o i) ∧ frozen z i j b o j = z j (o j) := by
  simp [frozen,independent_noise,patch]

omit [Fintype α] in
theorem frozen_outside (z : α → S → ℝ) (b o o' : α → S)
    (k : α) (hi : k ≠ i) (hj : k ≠ j) :
    frozen z i j b o k = frozen z i j b o' k := by
  simp [frozen,independent_noise,patch,hi,hj]

theorem frozen_order (z : α → S → ℝ) (b o : α → S) :
    i ∈ before (order (frozen z i j b o)) j ↔ beats z i j o := by
  obtain ⟨hi,hj⟩ := frozen_coord (i:=i) (j:=j) z b o
  rw [beats,higher,higher,hi,hj]
  rfl

def fixbit (M : Rank α) (z : α → S → ℝ) (i j : α) (b : α → S) (k : α)
    (o : α → S) := k ∈ chosen M (frozen z i j b o)

variable [Fintype S] [Nonempty S]

theorem frozen_dichotomy (M : Rank α) (z : α → S → ℝ) (b : α → S) (hne : i ≠ j) :
    let x := fixbit M z i j b i
    let y := fixbit M z i j b j
    (∀ o, (beats z i j o → y o → x o) ∧ (¬beats z i j o → x o → y o)) ∨
      pr (fun o => x o ∧ y o) = pr x*pr y := by
  intro x y
  let v := fun o => order (frozen z i j b o)
  have hh := pair_dichotomy M v (i:=i) (j:=j) (fun o t a c =>
    background_nest (frozen_outside z b o t) a c)
  rcases hh with hh|hh
  · left
    intro o
    rw [← frozen_order z b o]
    refine ⟨(hh o).1,fun h => (hh o).2 ?_⟩
    exact mem_before.mpr ((comparable_scores hne (v o)).resolve_left (mt mem_before.mpr h))
  right
  apply pr_separated {i}
  · intro f g he
    change i ∈ greedy M (v f) ↔ i ∈ greedy M (v g)
    rw [(hh f).1,(hh g).1]
    have h : ∀ k, k ≠ j → frozen z i j b f k = frozen z i j b g k := by
      intro k hk
      by_cases hki : k = i
      · subst k
        rw [(frozen_coord z b f).1,(frozen_coord z b g).1,he i (mem_singleton_self _)]
      exact frozen_outside z b f g k hki hk
    unfold v
    rw [background_agree _ _ h hne]
  intro f g he
  change j ∈ greedy M (v f) ↔ j ∈ greedy M (v g)
  rw [(hh f).2,(hh g).2,bg_symm (v f) i j,bg_symm (v g) i j]
  have h : ∀ k, k ≠ i → frozen z i j b f k = frozen z i j b g k := by
    intro k hk
    by_cases hkj : k = j
    · subst k
      rw [(frozen_coord z b f).2,(frozen_coord z b g).2,he j (by simp [hne.symm])]
    exact frozen_outside z b f g k hk hkj
  unfold v
  rw [background_agree _ _ h hne.symm]

end BatchMI.Smooth.Scores
#print axioms BatchMI.Smooth.Scores.frozen_dichotomy
