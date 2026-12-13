import Simulation

/-!
# A zero-error randomized independence-query reduction

The hypothesis is an ordinary finite-seed basis routine at the two
required input sizes. We count its work and depth directly, including
adaptive calls. The short trial always returns an optimum or reports
failure. Only then does the deterministic fallback need to run.
-/
namespace BatchMI
open Finset

variable {α : Type*} [LinearOrder α] [Fintype α]
variable {m l D s t u v a b p d err : ℕ}

def inspect (S : Finset α) : Finset (IQuery α) :=
  insert (false,S) (insert (true,S) (exchangeBatch S))

theorem inspect_card (S : Finset α) :
    (inspect S).card ≤ 2*((Fintype.card α+1)*Fintype.card α)+2 := by
  have h := exchange_card S
  have l := card_insert_le (true,S) (exchangeBatch S)
  have r := card_insert_le (false,S) (insert (true,S) (exchangeBatch S))
  unfold inspect
  omega

theorem inspect_valid {x z : World α} {S : Finset α}
    (h : Near 0 x S)
    (he : ∀ q ∈ inspect S, (independenceAccess α).reply z q =
      (independenceAccess α).reply x q) : Near 0 z S := by
  classical
  have hz : Near (Fintype.card α) z S := by
    refine ⟨?_,?_,fun J _ _ => (card_le_univ J).trans (Nat.le_add_left _ _)⟩
    · have hi : (z false).M.Indep S = (x false).M.Indep S :=
        he (false,S) (mem_insert_self _ _)
      exact hi.mpr h.1
    · have hi : (z true).M.Indep S = (x true).M.Indep S :=
        he (true,S) (mem_insert_of_mem (mem_insert_self _ _))
      exact hi.mpr h.2.1
  have hx : Near (Fintype.card α) x S :=
    ⟨h.1,h.2.1,fun J _ _ => (card_le_univ J).trans (Nat.le_add_left _ _)⟩
  have hg := exchange_graph hx hz (fun q hq =>
    he q (mem_insert_of_mem (mem_insert_of_mem hq)))
  have none : ∀ j, ¬ReachesSink (z false).M (z true).M S j := by
    intro j hj
    have hex : ∃ i, ReachesSink (x false).M (x true).M S i := ⟨j,hg.symm.reach hj⟩
    obtain ⟨y,V,hw,hy⟩ := Nat.find_spec hex
    obtain ⟨hi,hj',hc⟩ := shortest_augment h.1 h.2.1 hw hy (fun _ hi => Nat.find_min hex hi)
    have := h.2.2 _ hi hj'
    omega
  exact ⟨hz.1,hz.2.1,fun J hi hj => no_path_optimal hz.1 hz.2.1 none hi hj⟩

def checked (G : World α → Prop) (x : World α) (ans : Option (Finset α)) : Prop :=
  match ans with
  | some S => Near 0 x S
  | none => ¬G x

theorem certify {G : World α → Prop}
    (h : (independenceAccess α).Solves p (Near 0) d G)
    (hw : 2*((Fintype.card α+1)*Fintype.card α)+2 ≤ p) :
    (independenceAccess α).Solves p (checked G) (1+d) (fun _ => True) := by
  classical
  apply (h.extend (fun _ _ => trivial)).bind
  intro S
  refine ⟨inspect S,(inspect_card S).trans hw,fun _ _ _ _ => trivial,?_⟩
  intro a ha
  let K := (independenceAccess α).after
    (fun x => True ∧ (G x → Near 0 x S)) (inspect S) a
  by_cases ex : ∃ x, K x ∧ Near 0 x S
  · obtain ⟨x,hx,hv⟩ := ex
    refine ⟨some S,?_⟩
    intro z hz
    exact inspect_valid hv (fun q hq => (hz.2 q hq).trans (hx.2 q hq).symm)
  · exact ⟨none,fun x hx hg => ex ⟨x,hx,hx.1.2 hg⟩⟩

/-- A uniform choice among s short trees. Every returned set is optimal.
The failure frequency is at most err / D on every fixed input. In case of
failure a further deterministic tree of depth n+1 always suffices. -/
def Certified (α : Type*) [LinearOrder α] [Fintype α] (D s err p d : ℕ) :=
  (∃ G : Fin s → World α → Prop,
    (∀ x, ∑ i, penalty D (G i x) ≤ err*s) ∧
    ∀ i, (independenceAccess α).Solves p (checked (G i)) d (fun _ => True)) ∧
  (independenceAccess α).Solves p (Near 0) (Fintype.card α+1) (fun _ => True)

theorem trial_certified
    (h : (independenceAccess α).Trial D s err p d (Near 0) (fun _ => True))
    (hw : 2*((Fintype.card α+1)*Fintype.card α)+2 ≤ p) :
    Certified α D s err p (1+d) := by
  obtain ⟨G,hg,ht⟩ := h
  refine ⟨⟨G,fun x => hg x trivial,?_⟩,?_⟩
  · exact fun i => certify ((ht i).restrict (fun _ h => ⟨trivial,h⟩)) hw
  · have emp : ∀ x : World α, True → Near (Fintype.card α) x ∅ := by
      intro x _
      refine ⟨by simp [Rank.Indep,(x false).M.zero],
        by simp [Rank.Indep,(x true).M.zero],?_⟩
      intro J _ _
      simpa using card_le_univ J
    exact (finish_tree emp).mono (fun _ h => h) (by omega) le_rfl

def batches (m l : ℕ) := 2*m^2*(l+1)
def calls (n m l : ℕ) := 4*n + (4*n*2^l)*batches m l
def width (n l u v : ℕ) := 4*n*u + 4*n*2^l*v + (2*((n+1)*n)+2)
def depth (m l a b : ℕ) := 1 + ((2*m^3+1) + (b*batches m l + a))

/-- Main finite-parameter bound. Only the basis routines are external.
They are used at the two different sizes, with fresh seeds by layer. -/
theorem certified_intersection
    (hm : 0 < m) (hn : Fintype.card α ≤ m^4) (hl : Fintype.card α ≤ 2^l)
    (init : BasisRoutine α (Fintype.card α) D s u a)
    (small : BasisRoutine α (m^3) D t v b) :
    Certified α D (s*t^batches m l) (calls (Fintype.card α) m l)
      (width (Fintype.card α) l u v) (depth m l a b) := by
  classical
  let n := Fintype.card α
  let P := width n l u v
  let Z : α → ℕ := fun _ => 0
  have hP : 2*((n+1)*n)+2 ≤ P := by unfold P width; omega
  obtain ⟨f,g,h⟩ := parallel_reduction hm hn hl
  have zstable : ∀ x z : World α, sameInputs x z → ∀ B, bothGoal Z x B → bothGoal Z z B := by
    intro x z hs B hx
    unfold bothGoal
    rw [← hs false,← hs true]
    exact hx
  have init' : (independenceAccess α).Trial D s (4*n) P a (bothGoal Z) (fun _ => True) := by
    have hist : History (fun _ : World α => True) ∅ :=
      ⟨by simp,fun _ _ _ _ _ => trivial⟩
    have first := simulate_tree init hist zstable f
    simp only [pow_one,mul_one] at first
    have eq : projected (fun _ : World α => True) = (fun _ => True) :=
      funext fun x => propext ⟨fun _ => trivial,fun _ => ⟨x,trivial,sameInputs.refl x⟩⟩
    rw [eq] at first
    exact first.weaken (by unfold P width n; omega) le_rfl
  have next : ∀ AB, (independenceAccess α).Trial D (t^batches m l)
      ((4*n*2^l)*batches m l) P (b*batches m l) (Near (2*m^3))
        (fun x => True ∧ bothGoal Z x AB) := by
    intro AB
    have hist : History (fun x : World α => bothGoal Z x AB) ∅ :=
      ⟨by simp,fun x hx z hs _ => zstable x z hs AB hx⟩
    have ns : ∀ x z : World α, sameInputs x z → ∀ S,
        Near (2*m^3) x S → Near (2*m^3) z S := by
      intro x z hs S hx
      unfold Near
      rw [← hs false,← hs true]
      exact hx
    have second := simulate_tree small hist ns (g AB)
    have eq : projected (fun x : World α => bothGoal Z x AB) =
        (fun x => True ∧ bothGoal Z x AB) := by
      ext x
      constructor
      · rintro ⟨z,hz,hs⟩
        exact ⟨trivial,zstable z x hs AB hz⟩
      · exact fun hx => ⟨x,hx.2,sameInputs.refl x⟩
    rw [eq] at second
    exact second.weaken (by unfold P width n; omega) le_rfl
  let start : World α → Finset α × Finset α :=
    fun x => (leftB (x false).M Z, rightB (x true).M Z)
  have uniq : ∀ x y, bothGoal Z x y ↔ y = start x := by
    rintro x ⟨A,B⟩
    simp [bothGoal,start,eq_comm]
  have approx := init'.chain start uniq next
  apply trial_certified _ hP
  apply approx.finish
  intro S
  exact (h S).mono (fun _ h => h.2) (by unfold n at hP; omega) le_rfl

/-- Explicit exponent calculation. Initialization may cost up to L*m^2
rounds and each small call up to L*m rounds. For m near n^(1/4) this
gives O(n^(3/4) L (l+1)) total rounds before the rare fallback. -/
theorem depth_bound {L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (ha : a ≤ L*m^2) (hb : b ≤ L*m) :
    depth m l a b ≤ 7*L*m^3*(l+1) := by
  have h1 : 1 ≤ m^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne')
  have h2 : m^3 ≤ L*m^3*(l+1) := by
    calc
      m^3 ≤ L*m^3 := Nat.le_mul_of_pos_left _ hL
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : a ≤ L*m^3*(l+1) := by
    calc
      a ≤ L*m^2 := ha
      _ ≤ (L*m^2)*m := Nat.le_mul_of_pos_right _ hm
      _ = L*m^3 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : b*batches m l ≤ 2*(L*m^3*(l+1)) := by
    apply (Nat.mul_le_mul_right _ hb).trans
    unfold batches
    exact le_of_eq (by ring)
  unfold depth
  rw [show 7*L*m^3*(l+1)=7*(L*m^3*(l+1)) by ring]
  omega

end BatchMI
#print axioms BatchMI.certify
#print axioms BatchMI.certified_intersection
#print axioms BatchMI.depth_bound
