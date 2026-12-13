import Amplify

/-!
# A parallel rank oracle decision tree

The input to the interpreter is just a function from tagged subsets to
natural ranks. At each internal node the continuation sees only answers for members
of the chosen batch. A single tree can have leaves at different depths.
-/
namespace BatchMI
open Finset
universe u v

/-- Every leaf returns a set. The continuation argument has one natural number per
query in the displayed set and no access to the input. -/
inductive RankTree (α : Type u) : Type u where
  | leaf (answer : Finset α)
  | batch (Q : Finset (IQuery α)) (next : (Q → ℕ) → RankTree α)

namespace RankTree
variable {α : Type u}

abbrev Trace := OracleTree.Trace

def visit (size : ℕ) (r : Trace α) : Trace α :=
  ⟨r.answer, r.depth + 1, r.queries + size⟩

/-- The entire input dependence is the expression o q in the batch case. -/
def run (o : IQuery α → ℕ) : RankTree α → Trace α
  | leaf S => ⟨S, 0, 0⟩
  | batch Q k => visit Q.card (run o (k fun q => o q.val))

/-- Check width and worst-case depth, even on inconsistent answer strings. -/
def Fits (p : ℕ) (t : RankTree α) (d : ℕ) : Prop :=
  match t with
  | leaf _ => True
  | batch Q k => Q.card ≤ p ∧ 0 < d ∧ ∀ a, Fits p (k a) (d-1)

theorem run_cost {p d : ℕ} (o : IQuery α → ℕ) {t : RankTree α} (h : Fits p t d) :
    (run o t).depth ≤ d ∧ (run o t).queries ≤ p * (run o t).depth := by
  induction t generalizing d with
  | leaf S => simp [run]
  | batch Q k ih =>
    rw [Fits] at h
    have hh := ih (fun q => o q.val) (h.2.2 _)
    simp only [run,visit,Nat.mul_add,Nat.mul_one]
    exact ⟨by omega,Nat.add_le_add hh.2 h.1⟩

/-- The actual query is the ordinary rank of the supplied subset. -/
noncomputable def answers (x : Pair α) (q : IQuery α) : ℕ :=
  ((if q.1 then x.2 else x.1).eRk (q.2 : Set α)).toNat

variable [LinearOrder α]

def view (Q : Finset (IQuery α)) (x : World α) : Q → ℕ :=
  fun q => (rankAccess α).reply x q.val

theorem reply_eq {Q : Finset (IQuery α)} {x y : World α}
    (h : view Q x = view Q y) {q : IQuery α} (hq : q ∈ Q) :
    (rankAccess α).reply x q = (rankAccess α).reply y q := congrFun h ⟨q,hq⟩

/-- Compile the semantic tree with a fixed continuation for each output.
The resulting nodes make no tests other than the indicated oracle calls. -/
theorem realize {β : Type v} {p d e : ℕ} {R : World α → β → Prop} {K : World α → Prop}
    (solve : (rankAccess α).Solves p R d K)
    (cont : β → RankTree α) (hc : ∀ b, Fits p (cont b) e) :
    ∃ t : RankTree α, Fits p t (d+e) ∧
      ∀ x, K x → ∃ b, R x b ∧
        (run ((rankAccess α).reply x) t).answer = (run ((rankAccess α).reply x) (cont b)).answer ∧
        (run ((rankAccess α).reply x) t).depth ≤ d + (run ((rankAccess α).reply x) (cont b)).depth := by
  classical
  induction d generalizing K with
  | zero =>
    obtain ⟨b,hb⟩ := solve
    exact ⟨cont b,by simpa using hc b,fun x hx => ⟨b,hb x hx,rfl,by simp⟩⟩
  | succ d ih =>
    obtain ⟨Q,hsize,_,hnext⟩ := solve
    have make (a : Q → ℕ) :
        ∃ t : RankTree α, Fits p t (d+e) ∧
        ∀ x, K x → view Q x = a → ∃ b, R x b ∧
          (run ((rankAccess α).reply x) t).answer = (run ((rankAccess α).reply x) (cont b)).answer ∧
          (run ((rankAccess α).reply x) t).depth ≤ d + (run ((rankAccess α).reply x) (cont b)).depth := by
      by_cases possible : ∃ y, K y ∧ view Q y = a
      · obtain ⟨y,hy,ye⟩ := possible
        obtain ⟨t,hf,ht⟩ := ih (hnext y hy)
        exact ⟨t,hf,fun x hx xe => ht x ⟨hx,fun _ hq => reply_eq (xe.trans ye.symm) hq⟩⟩
      · exact ⟨leaf ∅,trivial,fun x hx xe => (possible ⟨x,hx,xe⟩).elim⟩
    choose k hk hrun using make
    refine ⟨batch Q k,?_,?_⟩
    · rw [Fits]
      exact ⟨hsize,by omega,fun a => by rw [show d+1+e-1=d+e by omega]; exact hk a⟩
    · intro x hx
      obtain ⟨b,hb,hv,ht⟩ := hrun (view Q x) x hx rfl
      refine ⟨b,hb,?_,?_⟩
      · rw [run]; exact hv
      · simp only [run,visit]
        unfold view at ht
        omega

end RankTree
end BatchMI
