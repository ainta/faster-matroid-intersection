import WorkRare
import WorkClassify

/-! One vote batch is useful with constant probability while the probability
of an uncovered circuit is large. This event involves only the vote seeds. -/
noncomputable section
namespace BatchMI.Efficient
open Finset BatchMI.Finite
open scoped Classical

abbrev Ticket (α : Type*) (q m : ℕ) := Ballot (Toss α q m) α
abbrev Panel (α : Type*) (q m : ℕ) := Fin (m^2) → Ticket α q m

variable {α : Type*} [LinearOrder α] [Fintype α] {M : Rank α} {C V G : Finset α}
  {q m : ℕ} [NeZero q]

def source (M : Rank α) (C V : Finset α) (z : Ticket α q m) := circuit M C V z.1
def ballot (M : Rank α) (C V G : Finset α) (z : Ticket α q m) :=
  vote (circuit M C V) G z

def stock (q m a : ℕ) [NeZero q] (M : Rank α) (C V : Finset α) :=
  univ.filter fun x => 1/(↑(a*m^2 : ℕ) : ℝ) ≤ freq q m M C V x

@[simp] theorem mem_stock {a : ℕ} {x : α} :
    x ∈ stock q m a M C V ↔ 1/(↑(a*m^2 : ℕ) : ℝ) ≤ freq q m M C V x := by
  simp [stock]

def Lucky (M : Rank α) (C V G : Finset α) (z : Panel α q m) :=
  uncovered q m M C V G ≤ 1/16 ∨
  Many (ballot M C V G) (source M C V) (stock q m 65536 M C V)ᶜ (stock q m 512 M C V)ᶜ z ∨
  Growth (ballot M C V G) (stock q m 65536 M C V) z

theorem ballot_thin : Thin (ballot (q := q) (m := m) M C V G) := vote_thin _ _

theorem ballot_source (a : Ticket α q m) : ballot M C V G a ⊆ source M C V a := vote_sub _ _ _

theorem ballot_sub (a : Ticket α q m) : ballot M C V G a ⊆ V :=
  (ballot_source a).trans circuit_sub

theorem observed_sub (z : Panel α q m) : observed (ballot M C V G) z ⊆ V :=
  biUnion_subset.mpr fun i _ => ballot_sub (z i)

variable [NeZero m]

theorem lucky_rate (M : Rank α) (C V G : Finset α) :
    1/256 ≤ pr (fun z : Panel α q m => Lucky M C V G z) := by
  by_cases hu : uncovered q m M C V G ≤ 1/16
  · have h (z : Panel α q m) : Lucky M C V G z := Or.inl hu
    rw [pr,avg_congr (fun z => flag_yes (h z)),avg_const]
    norm_num
  let f := ballot (q := q) (m := m) M C V G
  let F := stock q m 65536 M C V
  let S := (stock q m 512 M C V)ᶜ
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hf : 1/32 ≤ mass f F
  · exact (growth_rate ballot_thin hf (show 0 < m^2 by positivity)).trans
      (pr_mono fun _ hh => Or.inr (Or.inr hh))
  have hsum : uncovered q m M C V G ≤ mass f F + mass f Fᶜ := by
    change pr (fun a => ¬circuit M C V a ⊆ G) ≤ _
    rw [← vote_total (circuit (q := q) (m := m) M C V) G]
    apply pr_split
    rintro z ⟨x,hx,_⟩
    by_cases ht : x ∈ F
    · exact Or.inl ⟨x,hx,ht⟩
    · exact Or.inr ⟨x,hx,mem_compl.mpr ht⟩
  have hr : 1/32 ≤ mass f Fᶜ := by linarith
  have hs (x) (hx : x ∈ S) :
      pr (fun a : Ticket α q m => x ∈ source M C V a) ≤ 1/(512*(↑(m^2 : ℕ) : ℝ)) := by
    have h : freq q m M C V x ≤ 1/(↑(512*m^2 : ℕ) : ℝ) :=
      (lt_of_not_ge (mt mem_stock.mpr (mem_compl.mp hx))).le
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    exact (pr_fst (fun a : Toss α q m => x ∈ circuit M C V a)).le.trans h
  exact (rare_rate ballot_thin hr (show 0 < m^2 by positivity) hs).trans
    (pr_mono fun _ hh => Or.inr (Or.inl hh))

end BatchMI.Efficient
#print axioms BatchMI.Efficient.lucky_rate
