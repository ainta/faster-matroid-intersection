import Secant
import Coloring
import Frequency

/-! # Two matchings with a single complementary threshold

The estimates need only be complementary on pairs and exact on
fixed decisions. The deterministic existence argument gives factor two
and excludes every tie.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical
variable {α S : Type*} [Fintype α]

namespace Threshold

def orient (c : Prop) (x : ℝ) := if c then x else 1-x

theorem antitone_side (c : Prop) (t p q : ℝ)
    (hp : t ≠ orient c p) (hq : t ≠ orient c q) :
    |flag (t < orient c p) - flag (t < orient c q)| =
      |flag (orient c t < p) - flag (orient c t < q)| := by
  by_cases h : c
  · simp [orient,h]
  simp only [orient,if_neg h] at hp hq ⊢
  rw [show t < 1-p ↔ ¬1-t < p by constructor <;> intro <;> push Not at * <;> grind,
    show t < 1-q ↔ ¬1-t < q by constructor <;> intro <;> push Not at * <;> grind,
    flag_not,flag_not]
  rw [show 1-flag (1-t < p) - (1-flag (1-t < q)) =
    flag (1-t < q) - flag (1-t < p) by ring,abs_sub_comm]

theorem gap (c : α → Prop) (p q : α → ℝ) :
    ∃ t : ℝ, 1/4 < t ∧ t < 3/4 ∧
    (∀ i, orient (c i) t ≠ p i) ∧ (∀ i, orient (c i) t ≠ q i) ∧
      (∑ i, |flag (orient (c i) t < p i) - flag (orient (c i) t < q i)|) ≤
        2 * ∑ i, |p i - q i| := by
  obtain ⟨t,ht₁,ht₂,hp,hq,h⟩ := choose_point (fun i => orient (c i) (p i))
    (fun i => orient (c i) (q i))
  have hi (f : α → ℝ) (hf : ∀ i, t ≠ orient (c i) (f i)) (i : α) :
      orient (c i) t ≠ f i := by
    specialize hf i
    by_cases hc : c i
    · simpa [orient,hc] using hf
    simp only [orient,if_neg hc] at hf ⊢
    exact fun he => hf (by linarith)
  refine ⟨t,ht₁,ht₂,hi _ hp,hi _ hq,?_⟩
  have hs (i) : |orient (c i) (p i) - orient (c i) (q i)| = |p i - q i| := by
    by_cases hc : c i
    · simp [orient,hc]
    simp only [orient,if_neg hc]
    rw [show 1-p i - (1-q i) = q i - p i by ring,abs_sub_comm]
  simp only [hs,fun i => antitone_side _ _ _ _ (hp i) (hq i)] at h
  exact h

def picks (c : α → Prop) (t : ℝ) (p : α → ℝ) :=
  univ.filter (fun i => orient (c i) t < p i)

@[simp] theorem picks_iff {c : α → Prop} {t : ℝ} {p : α → ℝ} {i : α} :
    i ∈ picks c t p ↔ orient (c i) t < p i := by simp [picks]

theorem window (c : Prop) {t : ℝ} (hl : 1/4 < t) (hu : t < 3/4) :
    1/4 < orient c t ∧ orient c t < 3/4 := by
  unfold orient; split <;> constructor <;> linarith

omit [Fintype α] in
theorem flipped {c : α → Prop} {m : Partner α} (hc : m.proper c) (t : ℝ)
    {i : α} (hi : m.mate i ≠ i) : orient (c (m.mate i)) t = 1 - orient (c i) t := by
  rw [hc _ hi]
  by_cases h : c i <;> simp [orient,h]

end Threshold
namespace Rule
open Threshold

def profile (R : Rule α) (p : α → ℝ) :=
  (∀ i, R.pair.mate i = i → p i = flag (R.fixed i)) ∧
  (∀ i, R.pair.mate i ≠ i → p (R.pair.mate i) = 1-p i)

theorem by_rule {R : Rule α} {p : α → ℝ} (h : R.profile p)
    {c : α → Prop} (hc : R.pair.proper c) {t : ℝ}
    (hl : 1/4 < t) (hu : t < 3/4) (hp : ∀ i, orient (c i) t ≠ p i)
    : R.respects (picks c t p) := by
  constructor
  · intro i hi
    rw [picks_iff,h.1 i hi]
    obtain ⟨h₁,h₂⟩ := window (c i) hl hu
    by_cases hx : R.fixed i
    · simp [hx,show orient (c i) t < 1 by linarith]
    simp [hx,show ¬orient (c i) t < 0 by linarith]
  intro i hi
  rw [picks_iff,picks_iff,flipped hc t hi,h.2 i hi,not_lt]
  constructor
  · intro he; linarith
  intro he
  exact lt_of_le_of_ne (by linarith) (hp i)

variable [LinearOrder α] [Fintype S] [Nonempty S]
def accurate (R : Rule α) (z : α → S → ℝ) (p : α → ℝ) (ε : ℝ) :=
  ∀ i, |p i - pr (R.decision z i)| ≤ ε

omit [Nonempty S] in
theorem by_estimate {R : Rule α} {p : α → ℝ} {z : α → S → ℝ}
    {ε : ℝ} (he : ε ≤ 1/8) (ha : R.accurate z p ε)
    (c : α → Prop) {t : ℝ} (hl : 1/4 < t) (hu : t < 3/4) :
    R.frequent z (picks c t p) (1/8) := by
  intro i hi
  have hp := picks_iff.mp hi
  linarith [(abs_le.mp (ha i)).2,(window (c i) hl hu).1]

end Rule
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Threshold.gap
#print axioms BatchMI.Smooth.Rule.by_rule
#print axioms BatchMI.Smooth.Rule.by_estimate

