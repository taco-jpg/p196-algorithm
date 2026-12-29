import P196.DeletionRank

/-! Consumer for finite deletion certificates. Concrete state decoding,
complete successor coverage, every rank check, and the rank-zero cover are
separate proof obligations. No saved graph, SCC computation, or hash is
accepted as a theorem by this module. -/
namespace P196.FiniteRankCertificate

universe u v
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

/-- Both directions retain strict positivity of the neighbor. -/
def edgeCheck {n : Nat} (rank : Fin n → Nat) (out : Fin n → Bool)
    (i j : Fin n) : Bool :=
  decide ((0<rank i → out i=true → 0<rank j ∧ rank j<rank i) ∧
    (0<rank j → out j=false → 0<rank i ∧ rank i<rank j))

/-- Successors may overapproximate, but must include every relation edge
between two states in this exact candidate domain. -/
structure CheckedGraph (V : Type u) (Rel : V → V → Prop) where
  count : Nat
  vertex : Fin count → V
  successors : Fin count → List (Fin count)
  rank : Fin count → Nat
  out : Fin count → Bool
  complete : ∀ i j, Rel (vertex i) (vertex j) → j∈successors i
  checked : ∀ i, (successors i).all (edgeCheck rank out i)=true

/-- Reuse the accepted rank argument without a finiteness assumption. -/
theorem rank_zero_on_indexed_walk {V : Type u} {Rel : V → V → Prop}
    (C : CheckedGraph V Rel) {T : Type v}
    (next prev : T → T) (hprev : ∀ t, next (prev t)=t)
    (index : T → Fin C.count)
    (hstep : ∀ t, Rel (C.vertex (index t)) (C.vertex (index (next t)))) :
    ∀ t, C.rank (index t)=0 := by
  apply DeletionRank.rank_zero_of_bidirectional_decrease next prev hprev
    (fun t => C.rank (index t)) (fun t => C.out (index t))
  intro t
  have hm := C.complete (index t) (index (next t)) (hstep t)
  have hc := List.all_eq_true.mp (C.checked (index t)) (index (next t)) hm
  simpa only [edgeCheck,decide_eq_true_eq] using hc

/-- Full domain cover prevents absent lookups from discarding actual rows.
The separate zero cover supplies the parent of the next refinement. -/
theorem covered_walk_in_kept {V : Type u} {Rel : V → V → Prop}
    (C : CheckedGraph V Rel) (k : Nat) (kept : Fin k → Fin C.count)
    (hzero : ∀ i, C.rank i=0 → ∃ j, kept j=i)
    {T : Type v} (next prev : T → T) (hprev : ∀ t, next (prev t)=t)
    (path : T → V)
    (hcover : ∀ t, ∃ i, C.vertex i=path t)
    (hstep : ∀ t, Rel (path t) (path (next t))) :
    ∀ t, ∃ j, C.vertex (kept j)=path t := by
  classical
  let index : T → Fin C.count := fun t => Classical.choose (hcover t)
  have hindex : ∀ t, C.vertex (index t)=path t := by
    intro t
    exact Classical.choose_spec (hcover t)
  have hrel : ∀ t, Rel (C.vertex (index t)) (C.vertex (index (next t))) := by
    intro t
    rw [hindex t,hindex (next t)]
    exact hstep t
  have hz := rank_zero_on_indexed_walk C next prev hprev index hrel
  intro t
  obtain ⟨j,hj⟩ := hzero (index t) (hz t)
  exact ⟨j,by rw [hj]; exact hindex t⟩

/-- Apply a separately checked property of the retained exact states. -/
theorem property_on_covered_walk {V : Type u} {Rel : V → V → Prop}
    (C : CheckedGraph V Rel) (k : Nat) (kept : Fin k → Fin C.count)
    (hzero : ∀ i, C.rank i=0 → ∃ j, kept j=i)
    (Good : V → Prop) (hgood : ∀ j, Good (C.vertex (kept j)))
    {T : Type v} (next prev : T → T) (hprev : ∀ t, next (prev t)=t)
    (path : T → V)
    (hcover : ∀ t, ∃ i, C.vertex i=path t)
    (hstep : ∀ t, Rel (path t) (path (next t))) :
    ∀ t, Good (path t) := by
  intro t
  obtain ⟨j,hj⟩ := covered_walk_in_kept C k kept hzero next prev hprev
    path hcover hstep t
  rw [←hj]
  exact hgood j

/-- Canonical nineteen-element fiber over the actual reverse carry. -/
def fiberCell (b : Fin 2) (e : Fin 19) : Nat := (19*b.val+e.val)/2

def fiberBit (b : Fin 2) (e : Fin 19) : Nat := (19*b.val+e.val)%2

theorem carry_fiber_sound (b : Fin 2) (e : Fin 19) :
    fiberCell b e≤18 ∧ fiberBit b e≤1 ∧
      (fiberCell b e+fiberBit b e)/10=b.val := by
  have hb := b.isLt
  have he := e.isLt
  dsimp only [fiberCell,fiberBit]
  omega

/-- Every bounded coefficient/bit pair with this quotient is included. -/
theorem carry_fiber_complete (b : Fin 2) (z d : Nat)
    (hz : z≤18) (hd : d≤1) (hc : (z+d)/10=b.val) :
    ∃ e : Fin 19, fiberCell b e=z ∧ fiberBit b e=d := by
  have hb := b.isLt
  have hlo : 19*b.val≤2*z+d := by omega
  have he : 2*z+d-19*b.val<19 := by omega
  refine ⟨⟨2*z+d-19*b.val,he⟩,?_,?_⟩
  · dsimp only [fiberCell]
    omega
  · dsimp only [fiberBit]
    omega

#print axioms rank_zero_on_indexed_walk
#print axioms covered_walk_in_kept
#print axioms property_on_covered_walk
#print axioms carry_fiber_sound
#print axioms carry_fiber_complete

end P196.FiniteRankCertificate
