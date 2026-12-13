import Adaptive
import Scores

/-!
# Updating a batch of greedy bases after arbitrary priority changes

For a fixed pass size k we need at most 1 + floor(b / k) passes
when b bounds the number of new elements in any output. The starting
sets need only be independent. This includes initialization at ∅.
-/

namespace BatchMI.Smooth
open Finset

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι]
variable {k l p : ℕ} {K : World α → Prop} {c : World α → ℕ}

def batchWidth (n m l : ℕ) := m * (n * 2) * 2^l
def batch (i : ι → Bool) (w : ι → α → ℤ) (x : World α) (j : ι) :=
  greedy (x (i j)).M (w j)

theorem can_batch (i : ι → Bool) (w : ι → α → ℤ) (A : ι → Finset α)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (Fintype.card ι) l ≤ p)
    (hc : ∀ x, K x → ∀ j, (x (i j)).M.Indep (A j))
    (hpos : ∀ x, K x → 0 < c x)
    (hr : ∀ x, K x → ∀ j, (batch i w x j \ A j).card < c x * k) :
    Can k l p K (batch i w) c := by
  let I := ι × α × Bool
  let Q (s : I) := if s.2.2 then insert s.2.1 (before (w s.1) s.2.1) else before (w s.1) s.2.1
  have pref (s) : IsPrefix (w s.1) (Q s) := by
    unfold Q
    split
    · exact prefix_insert_before _ _
    exact prefix_before _ _
  have hw : Fintype.card I * 2^l ≤ p := by
    simpa only [batchWidth,I,Fintype.card_prod,Fintype.card_bool] using hp
  have prog := can_ranks (K:=K) (fun s : I => i s.1) Q (fun s => A s.1 ∩ Q s)
    hk hn hw (fun _ => inter_subset_right)
    (fun x hx s => (hc x hx s.1).subset inter_subset_left) hpos (by
      intro x hx s
      have hh := residual_prefix (x (i s.1)).M (w s.1) (A s.1) (Q s) (hc x hx s.1) (pref s)
      rw [(hc x hx s.1).subset inter_subset_left] at hh
      have ht := hh.trans_lt (hr x hx s.1)
      exact (Nat.sub_lt_iff_lt_add (by
        rw [← (hc x hx s.1).subset inter_subset_left]
        exact (x (i s.1)).M.mono inter_subset_right)).mp ht |>.trans_eq (Nat.add_comm _ _))
  apply prog.map (fun _ h => h) (fun _ _ => le_rfl)
    (fun r j => univ.filter fun a => r (j,a,false) < r (j,a,true))
  intro x _
  funext j
  ext a
  simp [batch,Q]

def passes (k b : ℕ) := b / k + 1

theorem passes_pos (k b : ℕ) : 0 < passes k b := Nat.succ_pos _

theorem passes_spec (hk : 1 ≤ k) (b : ℕ) : b < passes k b * k := by
  have h := Nat.mod_lt b hk
  have h' := Nat.mod_add_div b k
  rw [passes,Nat.add_mul,one_mul,Nat.mul_comm]
  omega

theorem passes_le (k b : ℕ) : k * passes k b ≤ b + k := by
  rw [passes,Nat.mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le b k) _

theorem can_dense (i : ι → Bool) (w : ι → α → ℤ) (A : ι → Finset α) (b : World α → ℕ)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (Fintype.card ι) l ≤ p)
    (hc : ∀ x, K x → ∀ j, (x (i j)).M.Indep (A j))
    (hr : ∀ x, K x → ∀ j, (batch i w x j \ A j).card ≤ b x) :
    Can k l p K (batch i w) (fun x => passes k (b x)) :=
  can_batch i w A hk hn hp hc (fun _ _ => passes_pos _ _)
    (fun x hx j => (hr x hx j).trans_lt (passes_spec hk _))

theorem can_initial (i : ι → Bool) (w : ι → α → ℤ)
    (hk : 1 ≤ k) (hn : Fintype.card α ≤ 2^l)
    (hp : batchWidth (Fintype.card α) (Fintype.card ι) l ≤ p) :
    Can k l p K (batch i w) (fun _ => passes k (Fintype.card α)) :=
  can_dense i w (fun _ => ∅) _ hk hn hp
    (fun x _ j => by simp [Rank.Indep,(x (i j)).M.zero]) (fun _ _ _ => card_le_univ _)

/-- Initialization also provides ordinary bases of restrictions. -/
def first (T : Finset α) (a : α) : ℤ := if a ∈ T then 0 else 1

theorem first_prefix (T : Finset α) : IsPrefix (first T) T := by
  intro i hi j hj
  by_contra hn
  simp [first,hi,hn] at hj

theorem first_basis (M : Rank α) (T : Finset α) :
    Residual M ∅ T (greedy M (first T) ∩ T) := by
  obtain ⟨ha,hb⟩ := greedy_prefix M (first T) T (first_prefix T)
  exact ⟨inter_subset_right,by simpa,by simpa only [empty_union,hb] using (show M.r _ = _ from ha)⟩

end BatchMI.Smooth
#print axioms BatchMI.Smooth.can_dense
#print axioms BatchMI.Smooth.can_initial
#print axioms BatchMI.Smooth.first_basis
