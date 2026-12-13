import MainResult

/-!
# A literal yes/no oracle decision tree

The input to the interpreter is just a function from tagged subsets to
bits. At each internal node the continuation sees only bits for members
of the chosen batch. A single tree can have leaves at different depths.
-/
namespace BatchMI
open Finset
universe u v

/-- Every leaf returns a set. The continuation argument has one bit per
query in the displayed set and no access to the input. -/
inductive OracleTree (α : Type u) : Type u where
  | leaf (answer : Finset α)
  | batch (Q : Finset (IQuery α)) (next : (Q → Bool) → OracleTree α)

namespace OracleTree
variable {α : Type u}

structure Trace (α : Type u) where
  answer : Finset α
  depth : ℕ
  queries : ℕ

def visit (size : ℕ) (r : Trace α) : Trace α :=
  ⟨r.answer, r.depth + 1, r.queries + size⟩

/-- The entire input dependence is the expression o q in the batch case. -/
def run (o : IQuery α → Bool) : OracleTree α → Trace α
  | leaf S => ⟨S, 0, 0⟩
  | batch Q k => visit Q.card (run o (k fun q => o q.val))

/-- Check width and worst-case depth, even on inconsistent answer strings. -/
def Fits (p : ℕ) (t : OracleTree α) (d : ℕ) : Prop :=
  match t with
  | leaf _ => True
  | batch Q k => Q.card ≤ p ∧ 0 < d ∧ ∀ a, Fits p (k a) (d-1)

theorem run_cost {p d : ℕ} (o : IQuery α → Bool) {t : OracleTree α} (h : Fits p t d) :
    (run o t).depth ≤ d ∧ (run o t).queries ≤ p * (run o t).depth := by
  induction t generalizing d with
  | leaf S => simp [run]
  | batch Q k ih =>
    rw [Fits] at h
    have hh := ih (fun q => o q.val) (h.2.2 _)
    simp only [run,visit,Nat.mul_add,Nat.mul_one]
    exact ⟨by omega,Nat.add_le_add hh.2 h.1⟩

open scoped Classical in
noncomputable def bits (x : Pair α) (q : IQuery α) : Bool :=
  decide ((rawIO α).reply x q)

@[simp] theorem bits_true (x : Pair α) (q : IQuery α) :
    bits x q = true ↔ (if q.1 then x.2.Indep (q.2 : Set α) else x.1.Indep (q.2 : Set α)) := by
  classical
  unfold bits
  exact decide_eq_true_iff

noncomputable def view (Q : Finset (IQuery α)) (x : Pair α) : Q → Bool :=
  fun q => bits x q.val

theorem reply_eq {Q : Finset (IQuery α)} {x y : Pair α}
    (h : view Q x = view Q y) {q : IQuery α} (hq : q ∈ Q) :
    (rawIO α).reply x q = (rawIO α).reply y q := by
  have ht : bits x q = bits y q := congrFun h ⟨q,hq⟩
  apply propext
  simpa [bits] using (show bits x q = true ↔ bits y q = true by rw [ht])

/-- Compile the semantic tree with a fixed continuation for each output.
The resulting nodes make no tests other than the indicated oracle calls. -/
theorem realize {β : Type v} {p d e : ℕ} {R : Pair α → β → Prop} {K : Pair α → Prop}
    (solve : (rawIO α).Solves p R d K)
    (cont : β → OracleTree α) (hc : ∀ b, Fits p (cont b) e) :
    ∃ t : OracleTree α, Fits p t (d+e) ∧
      ∀ x, K x → ∃ b, R x b ∧
        (run (bits x) t).answer = (run (bits x) (cont b)).answer ∧
        (run (bits x) t).depth ≤ d + (run (bits x) (cont b)).depth := by
  classical
  induction d generalizing K with
  | zero =>
    obtain ⟨b,hb⟩ := solve
    exact ⟨cont b,by simpa using hc b,fun x hx => ⟨b,hb x hx,rfl,by simp⟩⟩
  | succ d ih =>
    obtain ⟨Q,hsize,_,hnext⟩ := solve
    have make (a : Q → Bool) :
        ∃ t : OracleTree α, Fits p t (d+e) ∧
        ∀ x, K x → view Q x = a → ∃ b, R x b ∧
          (run (bits x) t).answer = (run (bits x) (cont b)).answer ∧
          (run (bits x) t).depth ≤ d + (run (bits x) (cont b)).depth := by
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

end OracleTree
end BatchMI

