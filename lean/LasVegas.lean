import OracleTree

/-!
# Zero-error decision trees with a bound on the sum of actual run lengths

On a fixed input, every one of the uniformly chosen seeds must output
an optimum. Neither the return type nor the specification permits failure.
-/
namespace BatchMI
open Finset OracleTree

variable {α : Type*} [Fintype α]

/-- A finite uniform distribution of actual decision trees.
All counts are natural numbers, including the expectation numerator. -/
structure LasVegas (B p d s : ℕ) (alg : Fin s → OracleTree α) : Prop where
  seed_pos : 0 < s
  confidence_pos : 0 < B
  all_branches : ∀ i, Fits p (alg i) (d + (Fintype.card α + 1))
  correct : ∀ x i, Optimal x (run (bits x) (alg i)).answer
  high_probability : ∀ x,
    B * (univ.filter (fun i => d < (run (bits x) (alg i)).depth)).card ≤ s
  mean_rounds : ∀ x,
    (∑ i, (run (bits x) (alg i)).depth) ≤ s * (d + 1)
  total_queries : ∀ x i,
    (run (bits x) (alg i)).queries ≤ p * (d + (Fintype.card α + 1))
  mean_queries : ∀ x,
    (∑ i, (run (bits x) (alg i)).queries) ≤ s * (p * (d + 1))

private theorem join_fallback {p d : ℕ} {G : Pair α → Prop}
    (h : (rawIO α).Solves p (Result G) d (fun _ => True))
    (hf : (rawIO α).Solves p Optimal (Fintype.card α+1) (fun _ => True)) :
    ∃ t : OracleTree α, Fits p t (d+(Fintype.card α+1)) ∧
       ∀ x, Optimal x (run (bits x) t).answer ∧ (G x → (run (bits x) t).depth ≤ d) := by
  obtain ⟨f,hf₁,hf₂⟩ := realize (e := 0) hf leaf (fun _ => trivial)
  let cont : Option (Finset α) → OracleTree α
    | none => f
    | some S => leaf S
  have hcont (b) : Fits p (cont b) (Fintype.card α + 1) := by
    cases b with
    | none => exact hf₁
    | some S => exact trivial
  obtain ⟨t,ht,hr⟩ := realize h cont hcont
  refine ⟨t,ht,fun x => ?_⟩
  obtain ⟨ans,ha,he,hd⟩ := hr x trivial
  rw [he]
  cases ans with
  | none =>
    have hn : ¬ G x := ha
    obtain ⟨S,hS,heq,_⟩ := hf₂ x trivial
    refine ⟨?_,fun hg => (hn hg).elim⟩
    change Optimal x (run (bits x) f).answer
    rw [heq]
    exact hS
  | some S =>
    exact ⟨ha,fun _ => hd⟩

theorem ZeroError.to_algorithm {B s p d : ℕ} (hz : ZeroError α B s p d)
    (hb : Fintype.card α + 1 ≤ B) :
    ∃ alg : Fin s → OracleTree α, LasVegas B p d s alg := by
  classical
  obtain ⟨hs,hB,⟨G,hg,hsolve⟩,hf⟩ := hz
  choose alg hfit hexec using (fun i => join_fallback (hsolve i) hf)
  have budget (x : Pair α) (i : Fin s) := run_cost (bits x) (hfit i)
  have tail (x : Pair α) : B *
      (univ.filter (fun i => d < (run (bits x) (alg i)).depth)).card ≤ s := by
    apply le_trans _ (hg x)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun ok => (not_lt_of_ge ((hexec i x).2 ok))
      (mem_filter.mp hi).2⟩
  have average (x : Pair α) :
      (∑ i, (run (bits x) (alg i)).depth) ≤ s * (d+1) := by
    let T (i : Fin s) := (run (bits x) (alg i)).depth
    have ht : (∑ i, T i) ≤ ∑ i, (d + if d < T i then B else 0) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact (budget x i).1.trans (Nat.add_le_add_left hb d)
      · omega
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,smul_eq_mul] at ht
    have hh : (univ.filter (fun i => d < T i)).card * B ≤ s :=
      (Nat.mul_comm _ B).trans_le (tail x)
    exact ht.trans ((Nat.add_le_add_left hh _).trans_eq (by ring))
  refine ⟨alg, hs,hB,hfit,fun x i => (hexec i x).1,tail,average,?_,?_⟩
  · intro x i
    exact (budget x i).2.trans (Nat.mul_le_mul_left _ (budget x i).1)
  · intro x
    calc
      _ ≤ ∑ i, p * (run (bits x) (alg i)).depth := sum_le_sum (fun i _ => (budget x i).2)
      _ = p * ∑ i, (run (bits x) (alg i)).depth := (mul_sum _ _ _).symm
      _ ≤ p * (s*(d+1)) := Nat.mul_le_mul_left _ (average x)
      _ = _ := by ring

set_option exponentiation.threshold 320 in
/-- A total always-correct algorithm for arbitrary finite Mathlib matroid
pairs, with explicit width, tail, average and worst-case cost bounds. -/
theorem las_vegas_intersection (α : Type*) [Fintype α] (c : ℕ) (hc : 0 < c) :
    ∃ (s : ℕ) (alg : Fin s → OracleTree α),
      LasVegas ((Fintype.card α+1)^c) (widthLimit (Fintype.card α) c)
        (rounds (Fintype.card α) c) s alg ∧
      (rounds (Fintype.card α) c)^4 ≤
        (16*(Fintype.card α+1))^3 * (logFactor (Fintype.card α) c)^4 := by
  obtain ⟨s,h,ht⟩ := exact_three_quarters α c hc
  obtain ⟨alg,ha⟩ := h.to_algorithm (Nat.le_self_pow hc.ne' _)
  exact ⟨s,alg,ha,ht⟩

end BatchMI
#print axioms BatchMI.las_vegas_intersection

