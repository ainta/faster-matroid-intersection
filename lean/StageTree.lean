import RunProbability

/-!
# Executing an accelerated stage with small basis requests

The store is the table of greedy bases for all remaining rows.
Its first row determines the next extrapolation. Dropping that row
leaves a valid store at the old prices for the next recursive call.
-/
noncomputable section
namespace BatchMI.Smooth
open Finset Logistic Scores
open scoped Classical

theorem batchWidth_mono {n r s l : ℕ} (h : r ≤ s) : batchWidth n r l ≤ batchWidth n s l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

namespace Stage
variable {α : Type*} [Fintype α] [LinearOrder α] (E : Stage α)
variable {M N T k l p : ℕ} {K : World α → Prop}

def priority (y : α → ℝ) (x : Rows α T M N) (j : Index T M) :=
  order (E.mark y j.1 + disturb N E.δ (x j.2.1 j.2.2))

def table (y : α → ℝ) (x : Rows α T M N) :=
  batch Prod.fst (E.priority y x)

def headRow (h : Index (T+1) M → Finset α) : Seen α M :=
  fun j => h (j.1,0,j.2)

def remaining (h : Index (T+1) M → Finset α) : Index T M → Finset α :=
  fun j => h (j.1,j.2.1.succ,j.2.2)

theorem table_head (q : State α) (x : Rows α (T+1) M N) (a : World α) :
    headRow (E.table (E.mix q) x a) = E.readRow (input a) q (x 0) := rfl

theorem table_tail (y : α → ℝ) (x : Rows α (T+1) M N) (a : World α) :
    remaining (E.table y x a) = E.table y (Fin.tail x) a := rfl

theorem can_update (q : State α) (old : α → ℝ) (x : Rows α T M N)
    (h : Index T M → Finset α) (hz : ∀ a, K a → E.table old x a = h)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (2*(T*M)) l ≤ p) :
    Can k l p K (E.table (E.mix q) x) (fun a => passes k (E.largest (input a) q old x)) := by
  have hw : batchWidth (Fintype.card α) (Fintype.card (Index T M)) l ≤ p := by
    simpa only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using hp
  apply can_dense Prod.fst (E.priority (E.mix q) x) h _ hk hn hw
  · intro a ha j
    rw [← hz a ha]
    exact greedy_indep _ _
  intro a ha j
  rw [← hz a ha]
  exact le_sup (f:=E.delta (input a) q old x) (mem_univ j)

theorem can_run (q : State α) (old : α → ℝ) (x : Rows α T M N)
    (h : Index T M → Finset α) (hz : ∀ a, K a → E.table old x a = h)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (2*(T*M)) l ≤ p) :
    Can k l p K (fun a => E.run (input a) q x)
      (fun a => E.effort (input a) k q old x) := by
  induction T generalizing K q old with
  | zero => exact Can.pure q fun a _ => by rw [run]
  | succ T ih =>
    have hw : batchWidth (Fintype.card α) (2*(T*M)) l ≤ p :=
      (batchWidth_mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))).trans hp
    let next (y : Index (T+1) M → Finset α) := E.advance q (headRow y)
    have hc := E.can_update q old x h hz hk hn hp
    simp only [run,effort]
    apply hc.bind (fun y a => E.run (input a) (next y) (Fin.tail x))
      (fun y a => E.effort (input a) k (next y) (E.mix q) (Fin.tail x))
    intro y
    apply ih (next y) (E.mix q) (Fin.tail x) (remaining y) _ hw
    exact fun a ha => congrArg remaining ha.2

theorem can_stage (x : Rows α T M N) (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (2*(T*M)) l ≤ p) :
    Can k l p K (fun a => E.result (input a) x) (fun a => E.time (input a) k x) := by
  have hw : batchWidth (Fintype.card α) (Fintype.card (Index T M)) l ≤ p := by
    simpa only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using hp
  have hc := can_initial (K:=K) Prod.fst (E.priority E.a x) hk hn hw
  have hh := hc.bind (fun _ a => E.run (input a) E.start x)
    (fun _ a => E.effort (input a) k E.start E.a x) fun y =>
      E.can_run _ _ x y (fun _ h => h.2) hk hn hp
  exact hh.map (fun _ hx => hx) (fun _ _ => le_rfl) Prod.fst (fun _ _ => rfl)

end Stage
end BatchMI.Smooth
#print axioms BatchMI.Smooth.Stage.can_stage
