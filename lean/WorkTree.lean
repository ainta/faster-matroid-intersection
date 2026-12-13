import Batch

/-!
# Single-matroid decision trees with two resource counts

Each branch sees just the independence bits requested at that node. Parallel
composition takes the union of the current batches, so duplicated queries are
charged at most once. Clipping is defined on all paths, including impossible
answer strings.
-/
noncomputable section
namespace BatchMI.Efficient
open Finset
open scoped Classical
universe u v w z

inductive Tree (α : Type u) (β : Type v) : Type (max u v) where
  | leaf (answer : β)
  | ask (Q : Finset (Finset α)) (next : (Q → Bool) → Tree α β)

namespace Tree
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}

structure Trace (β : Type v) where
  out : β
  rounds : ℕ
  work : ℕ

def Trace.add (r : Trace β) (d p : ℕ) : Trace β := ⟨r.out, d + r.rounds, p + r.work⟩

def run (o : Finset α → Bool) : Tree α β → Trace β
  | leaf y => ⟨y, 0, 0⟩
  | ask Q k => (run o (k fun q => o q.val)).add 1 Q.card

def bits (M : Rank α) (X : Finset α) := decide (M.Indep X)

def bind (g : β → Tree α γ) : Tree α β → Tree α γ
  | leaf y => g y
  | ask Q k => ask Q fun a => bind g (k a)

theorem run_bind (o : Finset α → Bool) (g : β → Tree α γ) (t : Tree α β) :
    run o (bind g t) = (run o (g (run o t).out)).add (run o t).rounds (run o t).work := by
  induction t with
  | leaf y => simp [bind,run,Trace.add]
  | ask Q k ih => simp only [bind,run,ih,Trace.add,add_assoc]

def map (f : β → γ) := bind (α := α) (leaf ∘ f)

theorem run_map (o : Finset α → Bool) (f : β → γ) (t : Tree α β) :
    run o (map f t) = ⟨f (run o t).out,(run o t).rounds,(run o t).work⟩ := by
  simp [map,run_bind,run,Trace.add]

/-- The two children can require different numbers of rounds. -/
def zip (f : β → γ → δ) : Tree α β → Tree α γ → Tree α δ
  | leaf y, t => map (f y) t
  | s, leaf z => map (fun y => f y z) s
  | ask Q k, ask P l =>
      ask (Q ∪ P) fun a =>
        zip f (k fun q => a ⟨q.val,mem_union_left _ q.property⟩)
          (l fun p => a ⟨p.val,mem_union_right _ p.property⟩)

theorem run_zip (o : Finset α → Bool) (f : β → γ → δ) (s : Tree α β) (t : Tree α γ) :
    (run o (zip f s t)).out = f (run o s).out (run o t).out ∧
    (run o (zip f s t)).rounds = max (run o s).rounds (run o t).rounds ∧
    (run o (zip f s t)).work ≤ (run o s).work + (run o t).work := by
  induction s generalizing t with
  | leaf y => simp [zip,run_map,run]
  | ask Q k ih =>
    cases t with
    | leaf z => simp [zip,run_map,run,Trace.add]
    | ask P l =>
      specialize ih (fun q => o q.val) (l fun p => o p.val)
      simp only [zip,run,Trace.add]
      refine ⟨ih.1,?_,?_⟩
      · rw [ih.2.1, Nat.add_max_add_left]
      · have h := ih.2.2
        have := card_union_le Q P
        omega

def Fits : Tree α β → ℕ → ℕ → Prop
  | leaf _, _, _ => True
  | ask Q k, d, p => 0 < d ∧ Q.card ≤ p ∧ ∀ a, Fits (k a) (d-1) (p-Q.card)

theorem Fits.bounds {t : Tree α β} {d p : ℕ} (h : Fits t d p) (o : Finset α → Bool) :
    (run o t).rounds ≤ d ∧ (run o t).work ≤ p := by
  induction t generalizing d p with
  | leaf y => simp [run]
  | ask Q k ih =>
    rw [Fits] at h
    have := ih (fun q => o q.val) (h.2.2 _)
    simp only [run,Trace.add]
    omega

/-- If the next whole batch will not fit, report failure before making it. -/
def clip : Tree α β → ℕ → ℕ → Tree α (Option β)
  | leaf y, _, _ => leaf (some y)
  | ask Q k, d, p =>
      if 0 < d ∧ Q.card ≤ p then ask Q fun a => clip (k a) (d-1) (p-Q.card)
      else leaf none

theorem fits_clip (t : Tree α β) (d p : ℕ) : Fits (clip t d p) d p := by
  induction t generalizing d p with
  | leaf y => trivial
  | ask Q k ih =>
    rw [clip]
    split
    · rename_i h
      exact ⟨h.1,h.2,fun a => ih a _ _⟩
    · trivial

theorem clip_out (o : Finset α → Bool) (t : Tree α β) (d p : ℕ) :
    (run o (clip t d p)).out =
      if (run o t).rounds ≤ d ∧ (run o t).work ≤ p then some (run o t).out else none := by
  induction t generalizing d p with
  | leaf y => simp [clip,run]
  | ask Q k ih =>
    simp only [clip,run,Trace.add]
    split
    · simp only [run,Trace.add,ih]
      exact if_congr (by omega) rfl rfl
    · simp only [run]
      exact (if_neg (by omega)).symm

theorem fits_bind (g : β → Tree α γ) (s : Tree α β) {d e p q : ℕ}
    (hs : Fits s d p) (ht : ∀ y, Fits (g y) e q) : Fits (bind g s) (d+e) (p+q) := by
  induction s generalizing d p with
  | leaf y =>
    suffices h : ∀ (t : Tree α γ) (x y : ℕ), Fits t x y → Fits t (d+x) (p+y) from
      h _ _ _ (ht y)
    intro t
    induction t with
    | leaf _ => intros; trivial
    | ask Q k ih =>
      intro x y h
      rw [Fits] at h ⊢
      refine ⟨by omega,by omega,fun a => ?_⟩
      rw [show d+x-1=d+(x-1) by omega,show p+y-Q.card=p+(y-Q.card) by omega]
      exact ih a _ _ (h.2.2 a)
  | ask Q k ih =>
    rw [Fits] at hs
    rw [bind,Fits]
    refine ⟨by omega,by omega,fun a => ?_⟩
    rw [show d+e-1=d-1+e by omega,show p+q-Q.card=p-Q.card+q by omega]
    exact ih a (hs.2.2 _)

end Tree
end BatchMI.Efficient
