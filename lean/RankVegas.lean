import RankTree

/-!
# Zero-error decision trees with a bound on the sum of actual run lengths

On a fixed input, every one of the uniformly chosen seeds must output
an optimum. Neither the return type nor the specification permits failure.
-/
namespace BatchMI
open Finset RankTree

variable {α : Type*} [Fintype α]

/-- A finite uniform distribution of actual decision trees.
All counts are natural numbers, including the expectation numerator. -/
structure RankLasVegas (B p d s : ℕ) (alg : Fin s → RankTree α) : Prop where
  seed_pos : 0 < s
  confidence_pos : 0 < B
  all_branches : ∀ i, Fits p (alg i) (d + (Fintype.card α + 1))
  correct : ∀ x i, Optimal x (run (answers x) (alg i)).answer
  high_probability : ∀ x,
    B * (univ.filter (fun i => d < (run (answers x) (alg i)).depth)).card ≤ s
  mean_rounds : ∀ x,
    (∑ i, (run (answers x) (alg i)).depth) ≤ s * (d + 1)
  total_queries : ∀ x i,
    (run (answers x) (alg i)).queries ≤ p * (d + (Fintype.card α + 1))
  mean_queries : ∀ x,
    (∑ i, (run (answers x) (alg i)).queries) ≤ s * (p * (d + 1))

variable [LinearOrder α]

private theorem rank_fallback {p d : ℕ} {G : World α → Prop}
    (h : (rankAccess α).Solves p (checked G) d (fun _ => True))
    (hf : (rankAccess α).Solves p (Near 0) (Fintype.card α+1) (fun _ => True)) :
    ∃ t : RankTree α, Fits p t (d+(Fintype.card α+1)) ∧
       ∀ x, Near 0 x (run ((rankAccess α).reply x) t).answer ∧ (G x → (run ((rankAccess α).reply x) t).depth ≤ d) := by
  obtain ⟨f,hf₁,hf₂⟩ := realize (e := 0) hf leaf (fun _ => trivial)
  let cont : Option (Finset α) → RankTree α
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
    change Near 0 x (run ((rankAccess α).reply x) f).answer
    rw [heq]
    exact hS
  | some S =>
    exact ⟨ha,fun _ => hd⟩

namespace Smooth

theorem Verified.rank {B p d : ℕ} (hz : Verified (rankAccess α) B p d)
    (hb : Fintype.card α + 1 ≤ B) :
    ∃ (s : ℕ) (alg : Fin s → RankTree α), RankLasVegas B p d s alg := by
  classical
  obtain ⟨s,hs,⟨G,hg,hsolve⟩,hf⟩ := hz
  have hB : 0 < B := by omega
  choose alg hfit hexec using (fun i => rank_fallback (hsolve i) hf)
  let f : Pair α → World α := fun x i => standard (toRank (if i then x.2 else x.1))
  have reply (x) : answers x = (rankAccess α).reply (f x) :=
    funext fun _ => rfl
  have valid (x : Pair α) (S : Finset α) : Near 0 (f x) S → Optimal x S := by
    simp [Near,Optimal,f,standard,toRank_iff]
  have correct (x) (i) : Optimal x (run (answers x) (alg i)).answer := by
    rw [reply]
    exact valid x _ (hexec i (f x)).1
  have budget (x : Pair α) (i : Fin s) := run_cost (answers x) (hfit i)
  have tail (x : Pair α) : B *
      (univ.filter (fun i => d < (run (answers x) (alg i)).depth)).card ≤ s := by
    apply le_trans _ (hg (f x))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun ok => ?_⟩
    have h := (mem_filter.mp hi).2
    rw [reply] at h
    exact (not_lt_of_ge ((hexec i (f x)).2 ok)) h
  have average (x : Pair α) :
      (∑ i, (run (answers x) (alg i)).depth) ≤ s * (d+1) := by
    let T (i : Fin s) := (run (answers x) (alg i)).depth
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
  refine ⟨s,alg,hs,hB,hfit,correct,tail,average,?_,?_⟩
  · intro x i
    exact (budget x i).2.trans (Nat.mul_le_mul_left _ (budget x i).1)
  · intro x
    calc
      _ ≤ ∑ i, p * (run (answers x) (alg i)).depth := sum_le_sum (fun i _ => (budget x i).2)
      _ = p * ∑ i, (run (answers x) (alg i)).depth := (mul_sum _ _ _).symm
      _ ≤ p * (s*(d+1)) := Nat.mul_le_mul_left _ (average x)
      _ = _ := by ring

end Smooth
end BatchMI
#print axioms BatchMI.Smooth.Verified.rank
