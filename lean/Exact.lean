import Certified

/-!
# End-to-end finite bound for two Mathlib matroids

The conclusions refer directly to two ordinary yes/no independence
oracles. There is no selector or basis oracle in the output model.
The sole algorithmic premises are the two size bounds for basis finding.
-/
namespace BatchMI
open Finset
universe u v w z t'

theorem Access.Solves.pullback {Ω : Type u} {Ω' : Type t'} {Q : Type v}
    {A : Type w} {β : Type z} {O : Access Ω Q A} {O' : Access Ω' Q A}
    {p d : ℕ} {R : Ω → β → Prop} {K : Ω → Prop} {K' : Ω' → Prop}
    (h : O.Solves p R d K) (f : Ω' → Ω)
    (hl : ∀ x q, O'.legal x q) (he : ∀ x q, O'.reply x q = O.reply (f x) q)
    (hk : ∀ x, K' x → K (f x)) :
    O'.Solves p (fun x => R (f x)) d K' := by
  induction d generalizing K K' with
  | zero =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun x hx => hb (f x) (hk x hx)⟩
  | succ d ih =>
    obtain ⟨F,hf,_,ht⟩ := h
    refine ⟨F,hf,fun x _ q _ => hl x q,?_⟩
    intro x hx
    apply ih (ht (f x) (hk x hx))
    exact fun y hy => ⟨hk y hy.1,fun q hq =>
      (he y q).symm.trans ((hy.2 q hq).trans (he x q))⟩

abbrev Pair (α : Type*) := Matroid α × Matroid α

def rawIO (α : Type*) : Access (Pair α) (IQuery α) Prop where
  legal _ _ := True
  reply x q := if q.1 then x.2.Indep (q.2 : Set α) else x.1.Indep (q.2 : Set α)

variable {α : Type*} [LinearOrder α] [Fintype α]

def Optimal (x : Pair α) (S : Finset α) : Prop :=
  x.1.Indep (S : Set α) ∧ x.2.Indep (S : Set α) ∧
    ∀ J : Finset α, x.1.Indep (J : Set α) → x.2.Indep (J : Set α) → J.card ≤ S.card

def Result (G : Pair α → Prop) (x : Pair α) (ans : Option (Finset α)) : Prop :=
  match ans with
  | some S => Optimal x S
  | none => ¬G x

open scoped Classical in
/-- For each fixed input, at most a 1/B fraction of the uniform seeds
can require fallback. Every other seed returns an optimum directly.
A fallback solves the same problem from scratch in another n+1 rounds. -/

def ZeroError (α : Type*) [Fintype α] (B seeds p d : ℕ) : Prop :=
  0 < seeds ∧ 0 < B ∧
  (∃ G : Fin seeds → Pair α → Prop,
    (∀ x, B * (univ.filter (fun i => ¬G i x)).card ≤ seeds) ∧
    ∀ i, (rawIO α).Solves p (Result (G i)) d (fun _ => True)) ∧
  (rawIO α).Solves p Optimal (Fintype.card α+1) (fun _ => True)

theorem raw_bound {D s c p d e B : ℕ} (hs : 0 < s) (hB : 0 < B)
    (hD : 0 < D) (hbudget : c*B ≤ D) (hd : d ≤ e)
    (h : Certified α D s c p d) : ZeroError α B s p e := by
  classical
  obtain ⟨⟨G,hg,ht⟩,fallback⟩ := h
  have dev : ∀ M : Matroid α, ∃ z : Device α, z.M = toRank M :=
    fun M => device_exists (toRank M)
  choose fd hfd using dev
  let f : Pair α → World α := fun x i => if i then fd x.2 else fd x.1
  have he : ∀ x q, (rawIO α).reply x q = (independenceAccess α).reply (f x) q := by
    rintro x ⟨i,S⟩
    cases i <;> simp [rawIO,independenceAccess,f,hfd,toRank_iff]
  have valid : ∀ x S, Near 0 (f x) S → Optimal x S := by
    intro x S
    simp [Near,Optimal,f,hfd,toRank_iff]
  refine ⟨hs,hB,⟨fun i x => G i (f x),?_,?_⟩,?_⟩
  · intro x
    let Z := univ.filter (fun i => ¬G i (f x))
    have hsum : (∑ i, penalty D (G i (f x))) = Z.card * D := by
      have eq : ∀ i, penalty D (G i (f x)) = if ¬G i (f x) then D else 0 := by
        intro i
        by_cases hx : G i (f x) <;> simp [penalty,hx]
      simp only [eq,← sum_filter,sum_const,smul_eq_mul,Z]
    change B * Z.card ≤ s
    have bound := hg (f x)
    rw [hsum] at bound
    apply le_of_mul_le_mul_left _ hD
    calc
      D*(B*Z.card) = (Z.card*D)*B := by ring
      _ ≤ (c*s)*B := Nat.mul_le_mul_right _ bound
      _ = (c*B)*s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  · intro i
    have sol := (ht i).pullback (O' := rawIO α) (K' := fun _ => True) f
      (fun _ _ => trivial) he (fun _ _ => trivial)
    apply (sol.mono (fun _ h => h) le_rfl hd).map id
    intro x _ r hr
    cases r with
    | none => exact hr
    | some S => exact valid x S hr
  · have sol := fallback.pullback (O' := rawIO α) (K' := fun _ => True) f
      (fun _ _ => trivial) he (fun _ _ => trivial)
    exact sol.map id (fun x _ S h => valid x S h)

/-- Conditional only on the external basis-finding guarantee. With
m = ceil(n^(1/4)), l = ceil(log_2 n) and polylogarithmic L, the displayed
depth is tilde O(n^(3/4)). The parameter B controls the fallback rate.
The width is explicit and polynomial whenever the basis widths are. -/
theorem exact_parallel_mathlib {m l L D B s t a b u v : ℕ}
    (hm : 0 < m) (hn : Fintype.card α ≤ m^4) (hl : Fintype.card α ≤ 2^l)
    (hL : 0 < L) (ha : a ≤ L*m^2) (hb : b ≤ L*m)
    (hs : 0 < s) (ht : 0 < t) (hB : 0 < B) (hD : 0 < D)
    (hc : calls (Fintype.card α) m l * B ≤ D)
    (init : BasisRoutine α (Fintype.card α) D s u a)
    (small : BasisRoutine α (m^3) D t v b) :
    ZeroError α B (s*t^batches m l) (width (Fintype.card α) l u v)
      (7*L*m^3*(l+1)) :=
  raw_bound (Nat.mul_pos hs (pow_pos ht _)) hB hD hc (depth_bound hm hL ha hb)
    (certified_intersection hm hn hl init small)

end BatchMI
#print axioms BatchMI.raw_bound
#print axioms BatchMI.exact_parallel_mathlib
