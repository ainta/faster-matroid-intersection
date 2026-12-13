import Guesses
import LasVegas

/-! # Parallel trials with checked answers and deterministic fallback -/
noncomputable section
namespace BatchMI.Smooth
open Finset BatchMI.Finite
open scoped Classical

variable {α A ι : Type*} [LinearOrder α] [Fintype α]
variable {O : Access (World α) (IQuery α) A} {B p d g : ℕ}

/-- The short trees only signal failure on a small fraction of seeds.
The depth of the deterministic fallback is charged separately. -/
def Verified (O : Access (World α) (IQuery α) A) (B p d : ℕ) :=
  ∃ s : ℕ, 0 < s ∧ (∃ G : Fin s → World α → Prop,
    (∀ x, B * (univ.filter (fun i => ¬G i x)).card ≤ s) ∧
    ∀ i, O.Solves p (checked (G i)) d (fun _ => True)) ∧
    O.Solves p (Near 0) (Fintype.card α+1) (fun _ => True)

def select (f : ι → Option (Finset α)) : Option (Finset α) :=
  if h : ∃ S, ∃ i, f i = some S then some h.choose else none

theorem select_ok {G : ι → World α → Prop} {x : World α}
    {f : ι → Option (Finset α)} (h : ∀ i, checked (G i) x (f i)) :
    checked (fun x => ∃ i, G i x) x (select f) := by
  unfold select
  split
  next he =>
    obtain ⟨i,hi⟩ := he.choose_spec
    have hh := h i
    rw [hi] at hh
    exact hh
  next he =>
    rintro ⟨i,hg⟩
    have hh := h i
    cases hi : f i with
    | none => rw [hi] at hh; exact hh hg
    | some S => exact he ⟨S,i,hi⟩

def verifyWidth (n B p : ℕ) :=
  (4*B * (n+1)) * (p + (2*((n+1)*n)+2))
def verifyDepth (d g : ℕ) := 1 + ((g+1)+d)

theorem verify_room (n p : ℕ) (hb : 0 < B) :
    2*((n+1)*n)+2 ≤ verifyWidth n B p :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem Approx.complete (h : Approx O p d g) (o : Ordinary O) (hb : 0 < B) :
    Verified O B (verifyWidth (Fintype.card α) B p) (verifyDepth d g) := by
  obtain ⟨s,hs,G,hg,ht⟩ := h
  let : NeZero s := ⟨hs.ne'⟩
  let n := Fintype.card α
  let S := Fin (4*B) → Fin s
  let I := Fin (4*B) × Fin (n+1)
  let F : S → I → World α → Prop :=
    fun z j x => Guess x j.2 ∧ G (z j.1) (cap j.2 x)
  let e := (Fintype.equivFin S).symm
  let W := p + (2*((n+1)*n)+2)
  refine ⟨_,Fintype.card_pos (α:=S),⟨fun z x => ∃ j, F (e z) j x,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,hr⟩ := correct_guess x
    have h₁ : (B:ℝ) ≤ ((4*B:ℕ):ℝ) * pr (fun i => G i (cap r x)) := by
      have hh := hg (cap r x) hr.1
      rw [pr_not] at hh
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) B]
    have h₂ : pr (fun z : Fin (Fintype.card S) => ¬∃ j, F (e z) j x) ≤ 1/(B:ℝ) := by
      rw [pr_equiv e (fun z => ¬∃ j, F z j x)]
      apply le_trans _ (miss_bound _ (by positivity) h₁)
      exact pr_mono fun z hz i hi => hz ⟨(i,r),hr,hi⟩
    rw [pr_def,Fintype.card_fin,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm] at h₂
    norm_cast at h₂
    convert h₂ using 4
  · intro z
    have all := Access.parallel (T:=fun j => checked (F (e z) j)) (p:=W)
      (fun j => o.finish (r:=j.2) (Nat.le_add_left _ _) (Nat.le_add_right _ _) (ht (e z j.1)))
    have eq : Fintype.card I * W = verifyWidth (Fintype.card α) B p := by
      simp only [I,Fintype.card_prod,Fintype.card_fin,W,n,verifyWidth]
    rw [eq] at all
    exact all.map select (fun _ _ _ hy => select_ok hy)
  · apply o.lift
    have hw := verify_room (Fintype.card α) p hb
    apply (finish_tree (S:=∅) (g:=Fintype.card α) (K:=fun _ : World α => True) _).mono
      (fun _ h => h) (by omega) le_rfl
    intro x _
    simp [Near,Rank.Indep,Rank.zero]
    exact fun J _ _ => card_le_univ J

theorem Verified.enlarge {w e : ℕ} (h : Verified O B p d) (hw : p ≤ w) (he : d ≤ e) :
    Verified O B w e := by
  obtain ⟨s,hs,⟨G,hg,ht⟩,hf⟩ := h
  exact ⟨s,hs,⟨G,hg,fun i => (ht i).mono (fun _ h => h) hw he⟩,
    hf.mono (fun _ h => h) hw le_rfl⟩

theorem Verified.independence (h : Verified (independenceAccess α) B p d)
    (hb : Fintype.card α + 1 ≤ B) :
    ∃ (s : ℕ) (alg : Fin s → OracleTree α), LasVegas B p d s alg := by
  obtain ⟨s,hs,⟨G,hg,ht⟩,hf⟩ := h
  have hp : 0 < B := by omega
  have cert : Certified α B s 1 p d := by
    refine ⟨⟨G,?_,ht⟩,hf⟩
    intro x
    have eq (i) : penalty B (G i x) = if ¬G i x then B else 0 := by
      by_cases h : G i x <;> simp [h,penalty]
    simp only [eq,← sum_filter,sum_const,smul_eq_mul,one_mul,mul_comm _ B]
    exact hg x
  obtain ⟨alg,ha⟩ := (raw_bound hs hp hp (by simp) le_rfl cert).to_algorithm hb
  exact ⟨s,alg,ha⟩

end BatchMI.Smooth
#print axioms BatchMI.Smooth.Approx.complete
#print axioms BatchMI.Smooth.Verified.independence
