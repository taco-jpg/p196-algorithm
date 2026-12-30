import P196.CarryPreimageTransducers.Repeated101100Exterior.Ports

/-! The literal rooted source graph, positive first column, and exact
restoration of its omitted digits and mismatch flags to existing TStep. -/
namespace P196.PaperRepeated101100Exterior

open MultiCounterJunction
open PaperRepeated101100
open PaperAdjacentOnes (Walk ReachableCycle)

abbrev PositionState (p : Nat) := Fin p → Port

def canonicalState (p : Nat) (g : Nat → Bool) : PositionState p :=
  fun t => canonicalPort (g t.val)

def ValidState (b p : Nat) (g : Nat → Bool) (s : PositionState p) : Prop :=
  ∀ t : Fin p, validPort b (g t.val) (s t)

structure PositionColumn (b p : Nat) (g : Nat → Bool) (s o : PositionState p) where
  coefficient : Nat → Nat
  carry : Nat → Bool
  bounded : ∀ t, t ≤ p → coefficient t ≤ 2*b-2
  closed : coefficient p=coefficient 0
  steps : ∀ t, ∀ ht : t < p, SourceStep b (g t) (s ⟨t,ht⟩)
    (coefficient t) (carry t) (coefficient (t+1)) (o ⟨t,ht⟩)
  source_valid : ValidState b p g s
  target_valid : ValidState b p g o
  positive_root : s=canonicalState p g → 0 < coefficient 0

def PositionEdge (b p : Nat) (g : Nat → Bool) (s o : PositionState p) : Prop :=
  Nonempty (PositionColumn b p g s o)

structure SourcePrefix (b p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  port : Nat → Nat → Port
  carry : Nat → Nat → Bool
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 2*b-2
  closed : ∀ i, i < width → coefficient i p=coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p → SourceStep b (g t) (port i t)
    (coefficient i t) (carry i t) (coefficient i (t+1)) (port (i+1) t)
  canonical : ∀ t, t < p → port 0 t=canonicalPort (g t)
  positive_first : 0 < width → 0 < coefficient 0 0

structure ActualPrefix (b p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  state : Nat → Nat → TState
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 2*b-2
  closed : ∀ i, i < width → coefficient i p=coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p → TStep b (bit (g t))
    (coefficient i t) (coefficient i (t+1)) (state i t) (state (i+1) t)
  canonical : ∀ t, t < p → state 0 t=PaperRootRun.rootState (g t)
  positive_first : 0 < width → 0 < coefficient 0 0

def ActualPrefix.carry {b p width : Nat} {g : Nat → Bool} (P : ActualPrefix b p width g)
    (i t : Nat) : Bool := decide ((P.state (i+1) t).h=1)

/-- Conversely, an arbitrary actual TStep prefix supplies the exact source
port prefix. Its high carries are read from the given outgoing states. -/
def ActualPrefix.toSource {b p width : Nat} {g : Nat → Bool}
    (P : ActualPrefix b p width g) : SourcePrefix b p width g where
  coefficient := P.coefficient
  port := fun i t => quotientPort (g t) (P.state i t)
  carry := P.carry
  bounded := P.bounded
  closed := P.closed
  steps := by
    intro i hi t ht
    obtain ⟨c,hs,he⟩ := source_step_of_tstep (P.bounded i hi t (by omega))
      (P.bounded i hi (t+1) (by omega)) (P.steps i hi t ht)
    have hc : P.carry i t=c := by
      unfold carry
      rw [he]
      cases c <;> rfl
    simpa only [hc] using hs
  canonical := by
    intro t ht
    rw [P.canonical t ht]
    cases g t <;> rfl
  positive_first := P.positive_first

theorem ActualPrefix.source_carry {b p width : Nat} {g : Nat → Bool}
    (P : ActualPrefix b p width g) (i t : Nat) (hi : i < width) (ht : t < p) :
    (P.state (i+1) t).h=bit (P.toSource.carry i t) :=
  congrArg PaperAdjacentOnes.Port.high (P.toSource.steps i hi t ht).2

def SourcePrefix.restorePort {b p width : Nat} {g : Nat → Bool} (P : SourcePrefix b p width g) :
    Nat → Nat → Port
  | 0,t => P.port 0 t
  | i+1,t => ⟨(P.port (i+1) t).low,(P.port (i+1) t).high,
      if g t then (P.port (i+1) t).digit else (P.coefficient i t+bit (P.carry i t))%b⟩

theorem SourcePrefix.restore_low {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (i t : Nat) : (P.restorePort i t).low=(P.port i t).low := by
  cases i <;> rfl

theorem SourcePrefix.restore_high {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (i t : Nat) : (P.restorePort i t).high=(P.port i t).high := by
  cases i <;> rfl

theorem SourcePrefix.restore_used {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (i t : Nat) (hg : g t=true) :
    (P.restorePort i t).digit=(P.port i t).digit := by
  cases i <;> simp [restorePort,hg]

theorem SourcePrefix.restore_output {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (i t : Nat) (hi : i < width) (ht : t < p) :
    (P.restorePort (i+1) t).digit=(P.coefficient i t+bit (P.carry i t))%b := by
  have he := congrArg PaperAdjacentOnes.Port.digit (P.steps i hi t ht).2
  cases hg : g t
  · simp [restorePort,hg]
  · simpa [restorePort,outputPort,hg] using he

def SourcePrefix.flag {b p width : Nat} {g : Nat → Bool} (P : SourcePrefix b p width g) :
    Nat → Nat → Bool
  | 0,_ => false
  | i+1,t => P.flag i t || decide ((P.coefficient i t+(P.port i t).low)%b ≠
      if g t then (P.restorePort i t).digit else (P.coefficient i t+bit (P.carry i t))%b)

/-- Exact reconstruction of all flags and previously omitted partner digits.
The coefficient function and every high carry remain the original ones. -/
def SourcePrefix.toActual {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) : ActualPrefix b p width g where
  coefficient := P.coefficient
  state := fun i t => (P.restorePort i t).state (P.flag i t)
  bounded := P.bounded
  closed := P.closed
  steps := by
    intro i hi t ht
    have h := source_step_lift_exact (P.steps i hi t ht) (P.restorePort i t).digit
      (P.restore_used i t) (P.flag i t)
    simpa only [PaperAdjacentOnes.Port.state,P.restore_low,P.restore_high,
      P.restore_output i t hi ht,flag] using h
  canonical := by
    intro t ht
    change (P.port 0 t).state false=PaperRootRun.rootState (g t)
    rw [P.canonical t ht]
    cases g t <;> rfl
  positive_first := P.positive_first

theorem SourcePrefix.actual_carry {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (i t : Nat) (hi : i < width) (ht : t < p) :
    (P.toActual.state (i+1) t).h=bit (P.carry i t) := by
  change (P.restorePort (i+1) t).high=bit (P.carry i t)
  rw [P.restore_high]
  have he := congrArg PaperAdjacentOnes.Port.high (P.steps i hi t ht).2
  exact he

theorem SourcePrefix.root_column {b p width : Nat} {g : Nat → Bool}
    (P : SourcePrefix b p width g) (hp : 0 < p) (hw : 0 < width) :
    PaperRootRun.CanonicalRootColumn b p g (P.coefficient 0) := by
  refine ⟨hp,?_,P.closed 0 hw,?_⟩
  · intro t ht
    exact P.bounded 0 hw t (by omega)
  · intro t ht
    have hs := (P.steps 0 hw t ht).1
    rw [P.canonical t ht] at hs
    exact carry_step_root ((root_local_iff _ _ _ _ _).mp hs)

/-- Every exact graph walk gives the original source prefix. No finite
transfer table or prescribed coefficient itinerary is an input here. -/
noncomputable def prefixOfWalk {b p n : Nat} {g : Nat → Bool} {q : PositionState p}
    (h : Walk (PositionEdge b p g) n (canonicalState p g) q) : SourcePrefix b p n g := by
  classical
  let v := Classical.choose h.vertices
  have h0 : v 0=canonicalState p g := (Classical.choose_spec h.vertices).1
  have hv : ∀ i, i < n → PositionEdge b p g (v i) (v (i+1)) :=
    (Classical.choose_spec h.vertices).2.2
  let col (i : Nat) (hi : i < n) := Classical.choice (hv i hi)
  let x : Nat → Nat → Nat := fun i => if hi : i < n then (col i hi).coefficient else fun _ => 0
  let c : Nat → Nat → Bool := fun i => if hi : i < n then (col i hi).carry else fun _ => false
  let s : Nat → Nat → Port := fun i t => if ht : t < p then v i ⟨t,ht⟩ else ⟨0,0,0⟩
  refine ⟨x,s,c,?_,?_,?_,?_,?_⟩
  · intro i hi t ht
    simpa only [x,dif_pos hi] using (col i hi).bounded t ht
  · intro i hi
    simpa only [x,dif_pos hi] using (col i hi).closed
  · intro i hi t ht
    simpa only [x,c,s,dif_pos hi,dif_pos ht] using (col i hi).steps t ht
  · intro t ht
    simp only [s,dif_pos ht,h0,canonicalState]
  · intro hn
    simpa only [x,dif_pos hn] using (col 0 hn).positive_root h0

end P196.PaperRepeated101100Exterior
