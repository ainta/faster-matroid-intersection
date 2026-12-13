import WorkDeck

/-! Implement the geometric batches as actual trees. An over-budget run
returns the empty list. In particular it never invents a rejection. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite BatchMI.Efficient.Tree
open scoped Classical

variable {α A β : Type*} {K : Rank α → Prop} {d p j R : ℕ}

theorem Learns.cap {f : Rank α → β} {w : Rank α → ℕ} (y : β)
    (h : Learns K f (fun _ => d) w) (p : ℕ) :
    ∃ g, Learns K g (fun _ => d) (fun _ => p) ∧
      ∀ M, K M → (g M = f M ∨ g M = y) ∧ (w M ≤ p → g M = f M) := by
  obtain ⟨t,ht⟩ := h
  let out (M : Rank α) := ((run (bits M) (clip t d p)).out).getD y
  refine ⟨out,⟨Tree.map (fun b => b.getD y) (clip t d p),?_⟩,?_⟩
  · intro M _
    rw [run_map]
    exact ⟨rfl,(fits_clip t d p).bounds (bits M)⟩
  · intro M hM
    obtain ⟨he,hd,hp⟩ := ht M hM
    simp only [out,clip_out,hd,true_and,he]
    by_cases hw : (run (bits M) t).work ≤ p
    · simp [hw]
    · simp [hw,show ¬w M ≤ p from fun h => hw (hp.trans h)]

variable [DecidableEq α] {D X : Finset α}
  {F : Rank α → A → Finset α → Finset α}

def CanList (K : Rank α → Prop) (D : Finset α) (F : Rank α → A → Finset α → Finset α)
    (d p : ℕ) :=
  ∀ a X, X ⊆ D → Learns K (fun M => F M a X) (fun _ => d)
    (fun M => p*((F M a X).card+1))

omit [DecidableEq α] in
theorem parallel_lists {n : ℕ} (h : CanList K D F d p) (hx : X ⊆ D) (r : Fin n → A) :
    Learns K (fun M i => F M (r i) X) (fun _ => d) (fun M => p*cost (F M) X r) := by
  simp only [cost,mul_sum]
  exact learns_all (P := fun i M => p*((F M (r i) X).card+1))
    (f := fun i M => F M (r i) X) fun i => h _ _ hx

theorem collect_active (h : CanList K D F d p) (z : Deck A j) :
    Learns K (fun M => active (F M) D j z) (fun _ => j*d)
      (fun M => p*spent (F M) D j z) := by
  induction j with
  | zero => exact .pure D (fun _ _ => rfl)
  | succ j ih =>
    rw [Nat.succ_mul]
    refine (ih z.1).seq (D := fun _ _ => d) (P := fun X M => p*cost (F M) X z.2) ?_ ?_ ?_
    · intro X
      by_cases hx : X ⊆ D
      · apply (parallel_lists h hx z.2).change (fun y => X \ univ.biUnion y) (fun _ h => h.1)
        rintro M ⟨_,rfl⟩ _ rfl
        rfl
        all_goals intros; exact le_rfl
      · exact .pure ∅ fun M hM => (hx (hM.2 ▸ active_sub z.1)).elim
    · exact fun _ _ _ _ => le_rfl
    · rintro M _ _ rfl
      rw [spent,mul_add]

/-- Cap expressed in units of the cost of a single list of length one,
including the last batch of size 2^j. -/
def allowance (s j : ℕ) := (j+1)*(2*s+2^(j+1))

theorem overflow [Fintype A] [Nonempty A] {f : A → Finset α → Finset α}
    (h : Shrinking D f) (hr : 0 < R) (j : ℕ) :
    pr (fun z : Deck A (j+1) => R*allowance D.card j < spent f D (j+1) z) ≤ 1/(R:ℝ) := by
  let b := allowance D.card j
  have hb : (0:ℝ) < b := by unfold b allowance; positivity
  have hp : (0:ℝ) < R := by positivity
  have he : avg (fun z => (spent f D (j+1) z : ℝ)) ≤ b := by
    simpa only [b,allowance,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using spent_avg h (j+1)
  have hu := (avg_markov (X := fun z => (spent f D (j+1) z : ℝ))
    (fun _ => Nat.cast_nonneg _) (c := R*b)).trans he
  apply le_trans _ (show pr (fun z => (R:ℝ)*b ≤ spent f D (j+1) z) ≤ 1/(R:ℝ) from ?_)
  · exact pr_mono fun z hz => by exact_mod_cast hz.le
  · rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [hu]

def report (f : A → Finset α → Finset α) (D : Finset α) (j : ℕ) (z : Deck A (j+1)) :=
  D \ active f D (j+1) z

theorem harvest [Fintype A] [Nonempty A] (h : CanList K D F d p)
    (hs : ∀ M, K M → Shrinking D (F M)) (hr : 0 < R) (j : ℕ) :
    ∃ g : Deck A (j+1) → Rank α → Finset α,
      (∀ z, Learns K (g z) (fun _ => (j+1)*d) (fun _ => p*(R*allowance D.card j))) ∧
      ∀ M, K M →
      (∀ z, g z M = report (F M) D j z ∨ g z M = ∅) ∧
      pr (fun z => g z M ≠ report (F M) D j z) ≤ 1/(R:ℝ) := by
  have make (z : Deck A (j+1)) :
      Learns K (fun M => report (F M) D j z) (fun _ => (j+1)*d)
        (fun M => p*spent (F M) D (j+1) z) :=
    (collect_active h z).map (D \ ·) (by rintro M _ _ rfl; rfl)
  choose g hg hg' using fun z => (make z).cap ∅ (p*(R*allowance D.card j))
  refine ⟨g,hg,fun M hM => ⟨fun z => (hg' z M hM).1,?_⟩⟩
  refine le_trans (pr_mono ?_) (overflow (hs M hM) hr j)
  exact fun z hz => lt_of_not_ge fun hw => hz ((hg' z M hM).2 (Nat.mul_le_mul_left _ hw))

end BatchMI.Efficient
#print axioms BatchMI.Efficient.harvest
