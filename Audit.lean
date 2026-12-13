import Main
import Lean.Util.CollectAxioms

/-!
# Checks on the exported theorems

Run from the Lean project directory after building Main. Check that every
proof module in the distribution is imported, including private helpers.
Then use the main theorems with the actual Mathlib oracle functions. These
statements deliberately expand the optimality and run-length predicates.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let here := ((System.FilePath.mk (← getFileName)).parent.getD ".")
  let manifest ← IO.FS.readFile (here / "modules.txt")
  for line in manifest.splitOn "\n" do
    let path := line
    unless path.startsWith "./lean/" && path.endsWith ".lean" do continue
    let name := ((System.FilePath.mk path).fileStem.getD "").toName
    if name == `Main then continue
    let some idx := env.getModuleIdx? name
      | throwError "Missing module {name} in Main"
    modules := modules + 1
    for c in env.header.moduleData[idx.toNat]!.constNames do
      decls := decls + 1
      for ax in ← collectAxioms c do
        unless allowed.contains ax do
          throwError "Declaration {c} of module {name} uses unexpected axiom {ax}"
  if modules == 0 || decls == 0 then
    throwError "No local proof declarations found"
  logInfo m!"Axiom check passed for {decls} declarations in {modules} proof modules."

namespace ProofChecks
open BatchMI Finset Filter Asymptotics
open scoped Classical
universe u

variable (c : ℕ) (hc : 0 < c)
include hc

-- Uniformly for every pair of independence oracles.
example :
    ∃ p : Polynomial ℕ, ∀ (α : Type u) [Fintype α],
    ∃ (s : ℕ) (alg : Fin s → OracleTree α), 0 < s ∧
    ∀ M N : Matroid α,
      let run := fun i => OracleTree.run (fun q => decide (if q.1 then
        N.Indep (q.2 : Set α) else M.Indep (q.2 : Set α))) (alg i)
      let n := Fintype.card α
      ((∀ i, M.Indep ((run i).answer : Set α) ∧ N.Indep ((run i).answer : Set α) ∧
       (∀ J : Finset α, M.Indep (J : Set α) → N.Indep (J : Set α) → J.card ≤ (run i).answer.card) ∧
       (run i).queries ≤ p.eval n) ∧
       (n+1)^c * (univ.filter (fun i => sevenRounds n < (run i).depth)).card ≤ s ∧
       ∑ i, (run i).depth ≤ s*(sevenRounds n+1)) := by
  obtain ⟨h,_,⟨p,hp⟩,_⟩ := parallel_seven_eleven.{u} c hc
  refine ⟨p,fun α _ => ?_⟩
  obtain ⟨s,t,r⟩ := h α
  refine ⟨s,t,r.seed_pos,fun M N => ?_⟩
  have hbits : OracleTree.bits (M,N) = fun q => decide (if q.1 then
        N.Indep (q.2 : Set α) else M.Indep (q.2 : Set α)) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp
  rw [← hbits]
  refine ⟨fun i => ?_,r.high_probability (M,N),r.mean_rounds (M,N)⟩
  obtain ⟨a,b,j⟩ := r.correct (M,N) i
  exact ⟨a,b,j,(r.total_queries (M,N) i).trans (hp _)⟩

-- The analogous bound with one rank per tagged subset.
example :
    ∃ p : Polynomial ℕ, ∀ (α : Type u) [Fintype α],
    ∃ (s : ℕ) (alg : Fin s → RankTree α), 0 < s ∧
    ∀ M N : Matroid α,
      let run := fun i => RankTree.run (fun q =>
        ((if q.1 then N else M).eRk (q.2 : Set α)).toNat) (alg i)
      let n := Fintype.card α
      ((∀ i, M.Indep ((run i).answer : Set α) ∧ N.Indep ((run i).answer : Set α) ∧
       (∀ J : Finset α, M.Indep (J : Set α) → N.Indep (J : Set α) → J.card ≤ (run i).answer.card) ∧
       (run i).queries ≤ p.eval n) ∧
       (n+1)^c * (univ.filter (fun i => rankRounds n < (run i).depth)).card ≤ s ∧
       ∑ i, (run i).depth ≤ s*(rankRounds n+1)) := by
  obtain ⟨h,_,⟨p,hp⟩,_⟩ := parallel_rank_half.{u} c hc
  refine ⟨p,fun α _ => ?_⟩
  obtain ⟨s,t,r⟩ := h α
  refine ⟨s,t,r.seed_pos,fun M N => ⟨fun i => ?_,r.high_probability (M,N),r.mean_rounds (M,N)⟩⟩
  obtain ⟨a,b,j⟩ := r.correct (M,N) i
  exact ⟨a,b,j,(r.total_queries (M,N) i).trans (hp _)⟩

-- Both budgets belong to a single family of basis trees.
example (α : Type u) [Fintype α] :
    ∃ (s : ℕ) (alg : Fin s → BasisTree α), 0 < s ∧
    ∀ M : Matroid α,
      let run := fun i => Efficient.Tree.run (fun q => decide (M.Indep (q : Set α))) (alg i)
      let n := Fintype.card α
      ((∀ i, M.IsBase ((run i).out : Set α) ∧ (run i).work ≤ greedyQueries c n) ∧
       (n+1)^c * (univ.filter (fun i => greedyRounds c n < (run i).rounds)).card ≤ s ∧
       ∑ i, (run i).rounds ≤ s*(greedyRounds c n+1)) := by
  obtain ⟨s,t,r⟩ := (parallel_basis c hc).1 α
  exact ⟨s,t,r.seed_pos,fun M =>
    ⟨fun i => ⟨r.correct M i,r.total_queries M i⟩,r.high_probability M,r.mean_rounds M⟩⟩

-- With constant priorities the exact answer must follow the given order.
example (α : Type u) [Fintype α] [LinearOrder α] :
    ∃ (s : ℕ) (alg : Fin s → BasisTree α), 0 < s ∧
    ∀ M : Matroid α, ∀ i,
      let run := Efficient.Tree.run (fun q => decide (M.Indep (q : Set α))) (alg i)
      M.IsBase (run.out : Set α) ∧ run.work ≤ greedyQueries c (Fintype.card α) ∧
      ∀ e : α, e ∈ run.out ↔
        (M.eRk (↑(univ.filter fun x => x < e) : Set α)).toNat <
          (M.eRk (↑(insert e (univ.filter fun x => x < e)) : Set α)).toNat := by
  obtain ⟨s,t,r⟩ := (parallel_greedy c hc).1 α 0
  refine ⟨s,t,r.seed_pos,fun M i => ⟨r.correct M i,r.total_queries M i,fun e => ?_⟩⟩
  change e ∈ (Efficient.Tree.run (independenceBits M) (t i)).out ↔ _
  rw [r.prescribed,mem_greedy]
  have he : before (0 : α → ℤ) e = univ.filter (· < e) := by ext x; simp
  rw [he]
  rfl

-- Extract the four real Big-O claims without any asymptotic assumptions.
example : sevenMean =O[atTop] fun n : ℕ => (n : ℝ) ^ ((7 : ℝ)/11) * (Real.log n)^8 :=
  (parallel_seven_eleven.{0} c hc).2.2.2
example : rankMean =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ)/2) * (Real.log n)^5 :=
  (parallel_rank_half.{0} c hc).2.2.2
example : (greedyMean c =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ)/3) * (Real.log n)^9) ∧
    (greedyWork c =O[atTop] fun n : ℕ => (n : ℝ) * (Real.log n)^15) :=
  (parallel_basis.{0} c hc).2

end ProofChecks
