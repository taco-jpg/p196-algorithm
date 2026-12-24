import P196.X07AdaptiveZeros.ExceptionalFifthFinite

/-! A small obstruction for two adjacent zeros in the seventh overflowing
predecessor. The accepted fifth-level Route automaton is reused.
All new finite certificates check complete carry ports and physical centres. -/
namespace X07AdaptiveZeros.ExceptionalSeventhZeroPair
open N152CarrySeparation.NeutralRunInverse
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def C (a c : Nat) : Nat := (a+c)/10
def D (a c : Nat) : Nat := (a+c)%10

structure FifthEdge where
  before : ExceptionalFifth.State
  coefficient : Nat
  after : ExceptionalFifth.State
  deriving DecidableEq, Repr

def lowEdges : List FifthEdge := [
  ⟨⟨1,1,0,0,1,9,1,0⟩,2,⟨1,0,0,1,0,2,0,0⟩⟩,
  ⟨⟨1,1,0,0,1,9,1,0⟩,2,⟨1,0,0,1,0,2,0,1⟩⟩,
  ⟨⟨1,0,0,1,0,2,0,0⟩,1,⟨2,0,0,0,0,1,0,0⟩⟩,
  ⟨⟨2,0,0,0,0,1,0,0⟩,2,⟨3,0,0,0,1,2,0,1⟩⟩,
  ⟨⟨2,0,0,0,0,10,1,0⟩,2,⟨3,0,0,0,1,2,0,1⟩⟩,
  ⟨⟨3,0,1,0,0,14,1,0⟩,2,⟨3,1,1,0,0,2,0,1⟩⟩,
  ⟨⟨1,0,1,0,0,14,1,0⟩,2,⟨1,1,1,0,0,2,0,0⟩⟩,
  ⟨⟨1,0,1,0,0,14,1,0⟩,2,⟨1,1,1,0,0,2,0,1⟩⟩,
  ⟨⟨2,1,1,0,0,6,0,0⟩,2,⟨3,1,1,0,0,2,0,1⟩⟩,
  ⟨⟨2,1,1,0,0,15,1,0⟩,2,⟨3,1,1,0,0,2,0,1⟩⟩]

def beforeLowEdges : List FifthEdge := [
  ⟨⟨1,1,0,0,0,14,1,0⟩,9,⟨1,1,0,0,1,9,1,0⟩⟩,
  ⟨⟨1,1,0,0,1,9,1,0⟩,9,⟨1,1,0,0,1,9,1,0⟩⟩,
  ⟨⟨1,1,0,0,1,9,1,0⟩,2,⟨1,0,0,1,0,2,0,0⟩⟩,
  ⟨⟨1,0,0,1,0,2,0,0⟩,1,⟨2,0,0,0,0,1,0,0⟩⟩,
  ⟨⟨1,0,0,1,0,2,0,1⟩,10,⟨2,0,0,0,0,10,1,0⟩⟩,
  ⟨⟨3,0,1,1,0,9,0,1⟩,14,⟨3,0,1,0,0,14,1,0⟩⟩,
  ⟨⟨1,0,1,1,0,9,0,1⟩,14,⟨1,0,1,0,0,14,1,0⟩⟩,
  ⟨⟨0,0,1,1,0,15,1,0⟩,9,⟨1,1,0,0,1,9,1,0⟩⟩,
  ⟨⟨1,1,1,0,0,2,0,0⟩,6,⟨2,1,1,0,0,6,0,0⟩⟩,
  ⟨⟨1,1,1,0,0,2,0,1⟩,15,⟨2,1,1,0,0,15,1,0⟩⟩,
  ⟨⟨1,1,1,0,0,11,1,0⟩,6,⟨2,1,1,0,0,6,0,0⟩⟩,
  ⟨⟨1,1,1,0,0,11,1,1⟩,15,⟨2,1,1,0,0,15,1,0⟩⟩,
  ⟨⟨1,1,1,1,0,16,1,0⟩,9,⟨1,1,0,0,1,9,1,0⟩⟩]

def lowStarts : List ExceptionalFifth.State := [
  ⟨1,1,0,0,1,9,1,0⟩,
  ⟨1,0,0,1,0,2,0,0⟩,
  ⟨2,0,0,0,0,1,0,0⟩,
  ⟨2,0,0,0,0,10,1,0⟩,
  ⟨3,0,1,0,0,14,1,0⟩,
  ⟨1,0,1,0,0,14,1,0⟩,
  ⟨2,1,1,0,0,6,0,0⟩,
  ⟨2,1,1,0,0,15,1,0⟩]

def entryBases : List ExceptionalFifth.State := [⟨1,0,0,1,0,2,0,0⟩,⟨1,0,0,1,0,2,0,1⟩,⟨2,0,0,0,0,1,0,0⟩]

def chosenPhase (z : ExceptionalFifth.State) (move : Bool) : Nat :=
  if move then tick z.phase else z.phase

def chosenOutput (z : ExceptionalFifth.State) (move : Bool) : Nat :=
  if move then tile z.phase else 9

def FifthStep (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat) (move : Bool) : Prop :=
  (move=true ∨ canHold z.phase) ∧
    ExceptionalFifth.Cell z a j3 j4 j5 (chosenOutput z move)

instance (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat) (move : Bool) :
    Decidable (FifthStep z a j3 j4 j5 move) := by
  unfold FifthStep canHold
  infer_instance

def edge (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat) (move : Bool) : FifthEdge :=
  ⟨z,a,ExceptionalFifth.next z a j3 j4 j5 (chosenPhase z move)⟩

theorem fifth_step_reach (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat)
    (move : Bool) (hz : ExceptionalFifth.Reach z) (ha : a≤18)
    (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (hc : FifthStep z a j3 j4 j5 move) :
    ExceptionalFifth.Reach (edge z a j3 j4 j5 move).after ∧
      (ExceptionalFifth.Good (edge z a j3 j4 j5 move).after →
        ExceptionalFifth.Good z ∧ 0<a) := by
  cases move with
  | false =>
    have hcan : canHold z.phase := by simpa using hc.1
    have hf := ExceptionalFifth.hold z a j3 j4 j5 hz ha h3 h4 h5 hcan
      (by simpa [chosenOutput] using hc.2)
    simpa [edge,chosenPhase] using hf
  | true =>
    have hf := ExceptionalFifth.move z a j3 j4 j5 hz ha h3 h4 h5
      (by simpa [chosenOutput] using hc.2)
    simpa [edge,chosenPhase] using hf

private theorem low_finite :
    ∀ z∈ExceptionalFifth.states, ∀ a : Fin 3, ∀ j3 j4 j5 : Fin 2, ∀ move : Bool,
    FifthStep z a.val j3.val j4.val j5.val move →
    ExceptionalFifth.Good (edge z a.val j3.val j4.val j5.val move).after →
      edge z a.val j3.val j4.val j5.val move∈lowEdges := by
  decide +kernel

private theorem before_low_finite :
    ∀ z∈ExceptionalFifth.states, ∀ a : Fin 19, ∀ j3 j4 j5 : Fin 2, ∀ move : Bool,
    FifthStep z a.val j3.val j4.val j5.val move →
    (edge z a.val j3.val j4.val j5.val move).after∈lowStarts →
      edge z a.val j3.val j4.val j5.val move∈beforeLowEdges := by
  decide +kernel

theorem low_step (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat) (move : Bool)
    (hz : ExceptionalFifth.Reach z) (ha : a≤2) (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (hc : FifthStep z a j3 j4 j5 move)
    (hg : ExceptionalFifth.Good (edge z a j3 j4 j5 move).after) :
    edge z a j3 j4 j5 move∈lowEdges :=
  low_finite z hz ⟨a,by omega⟩ ⟨j3,by omega⟩
    ⟨j4,by omega⟩ ⟨j5,by omega⟩ move hc hg

theorem low_source (e : FifthEdge) (he : e∈lowEdges) :
    e.before∈lowStarts := by
  have hf : ∀ e∈lowEdges, e.before∈lowStarts := by decide +kernel
  exact hf e he

theorem before_low_step (z : ExceptionalFifth.State) (a j3 j4 j5 : Nat) (move : Bool)
    (hz : ExceptionalFifth.Reach z) (ha : a≤18) (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (hc : FifthStep z a j3 j4 j5 move)
    (hn : (edge z a j3 j4 j5 move).after∈lowStarts) :
    edge z a j3 j4 j5 move∈beforeLowEdges :=
  before_low_finite z hz ⟨a,by omega⟩ ⟨j3,by omega⟩
    ⟨j4,by omega⟩ ⟨j5,by omega⟩ move hc hn

structure LocalProfile where
  previous5 : Nat
  low5 : Nat
  high5 : Nat
  first5 : Nat
  second5 : Nat
  deriving DecidableEq, Repr

/-- Exact local profile forced by source coefficients zero, zero.
Here t,p are the two preceding source coefficients; e7,e6,e5 are
the corresponding actual low carry ports, and j6 is the deeper high port. -/
def zeroProfile (t p e7 e6 e5 j6 : Nat) : LocalProfile :=
  let lp := C t e7
  let l := C p lp
  let previous6 := D p lp+D t (C p 0)
  let first6 := l+D p 0
  let low6 := C previous6 e6
  let previous5 := D previous6 e6+D previous6 (C first6 0)
  let low5 := C previous5 e5
  let first5 := D first6 low6+D first6 0
  let second5 := C first6 low6+j6
  ⟨previous5,low5,C first5 0,first5,second5⟩

def Matches (v : LocalProfile) (e f : FifthEdge) : Prop :=
  e.before.previous5=v.previous5 ∧ e.before.low5=v.low5 ∧
    e.before.high5=v.high5 ∧ e.coefficient=v.first5 ∧
      f.coefficient=v.second5

instance (v : LocalProfile) (e f : FifthEdge) : Decidable (Matches v e f) := by
  unfold Matches
  infer_instance

private theorem zero_profile_finite :
    ∀ e∈beforeLowEdges, ∀ f∈lowEdges, e.after=f.before →
    ∀ t p : Fin 19, ∀ e7 e6 e5 j6 : Fin 2,
      Matches (zeroProfile t.val p.val e7.val e6.val e5.val j6.val) e f →
        j6.val=1 ∧ f.after∈entryBases := by
  decide +kernel

theorem zero_profile_entry (e f : FifthEdge)
    (he : e∈beforeLowEdges) (hf : f∈lowEdges) (hef : e.after=f.before)
    (t p e7 e6 e5 j6 : Nat) (ht : t≤18) (hp : p≤18)
    (h7 : e7≤1) (h6 : e6≤1) (h5 : e5≤1) (hj : j6≤1)
    (hm : Matches (zeroProfile t p e7 e6 e5 j6) e f) :
    j6=1 ∧ f.after∈entryBases :=
  zero_profile_finite e he f hf hef ⟨t,by omega⟩ ⟨p,by omega⟩
    ⟨e7,by omega⟩ ⟨e6,by omega⟩ ⟨e5,by omega⟩ ⟨j6,by omega⟩ hm

structure State where
  base : ExceptionalFifth.State
  low6 : Nat
  high6 : Nat
  previous7 : Nat
  low7 : Nat
  high7 : Nat
  deriving DecidableEq, Repr

def sixth (z : State) (a : Nat) : Nat := D a z.low7+D z.previous7 z.high7
def fifth (z : State) (a j6 : Nat) : Nat :=
  D (sixth z a) z.low6+D (sixth z a) j6

def next (z : State) (a j3 j4 j5 j6 j7 : Nat) (move : Bool) : State :=
  ⟨ExceptionalFifth.next z.base (fifth z a j6) j3 j4 j5 (chosenPhase z.base move),
    C (sixth z a) z.low6,j6,a,C a z.low7,j7⟩

def Cell (z : State) (a j3 j4 j5 j6 j7 : Nat) (move : Bool) : Prop :=
  z.high7=C a j7 ∧ z.high6=C (sixth z a) j6 ∧
    FifthStep z.base (fifth z a j6) j3 j4 j5 move

instance (z : State) (a j3 j4 j5 j6 j7 : Nat) (move : Bool) :
    Decidable (Cell z a j3 j4 j5 j6 j7 move) := by
  unfold Cell
  infer_instance

def badStates : List State := [
  ⟨⟨1,0,0,1,0,2,0,0⟩,0,1,0,0,0⟩,
  ⟨⟨1,0,0,1,0,2,0,0⟩,0,1,0,0,1⟩,
  ⟨⟨1,0,0,1,0,2,0,1⟩,0,1,0,0,0⟩,
  ⟨⟨1,0,0,1,0,2,0,1⟩,0,1,0,0,1⟩,
  ⟨⟨2,0,0,0,0,1,0,0⟩,0,1,0,0,0⟩,
  ⟨⟨2,0,0,0,0,1,0,0⟩,0,1,0,0,1⟩,
  ⟨⟨2,0,0,0,0,1,0,0⟩,1,1,9,0,1⟩]

abbrev Bad (z : State) : Prop := z∈badStates

theorem entry_bad (z : ExceptionalFifth.State) (hz : z∈entryBases) (h : Nat) (hh : h≤1) :
    Bad ⟨z,0,1,0,0,h⟩ := by
  have hf : ∀ z∈entryBases, ∀ h : Fin 2, Bad ⟨z,0,1,0,0,h.val⟩ := by
    decide +kernel
  exact hf z hz ⟨h,by omega⟩

theorem bad_base_reach (z : State) (hz : Bad z) : ExceptionalFifth.Reach z.base := by
  have hf : ∀ z∈badStates, ExceptionalFifth.Reach z.base := by decide +kernel
  exact hf z hz

private theorem bad_step_finite :
    ∀ z∈badStates, ∀ a : Fin 19, ∀ j3 j4 j5 j6 j7 : Fin 2, ∀ move : Bool,
      Cell z a.val j3.val j4.val j5.val j6.val j7.val move →
      ExceptionalFifth.Good (next z a.val j3.val j4.val j5.val j6.val j7.val move).base →
        Bad (next z a.val j3.val j4.val j5.val j6.val j7.val move) := by
  decide +kernel

theorem bad_step (z : State) (a j3 j4 j5 j6 j7 : Nat) (move : Bool)
    (hz : Bad z) (ha : a≤18) (h3 : j3≤1) (h4 : j4≤1) (h5 : j5≤1)
    (h6 : j6≤1) (h7 : j7≤1)
    (hc : Cell z a j3 j4 j5 j6 j7 move)
    (hg : ExceptionalFifth.Good (next z a j3 j4 j5 j6 j7 move).base) :
    Bad (next z a j3 j4 j5 j6 j7 move) :=
  bad_step_finite z hz ⟨a,by omega⟩ ⟨j3,by omega⟩ ⟨j4,by omega⟩
    ⟨j5,by omega⟩ ⟨j6,by omega⟩ ⟨j7,by omega⟩ move hc hg

/-- The seventh row is odd; the sixth and fifth rows are even.
The middle source coefficient is even, and both closing ports are actual. -/
def Centre (z : State) (a : Nat) : Prop :=
  a%2=0 ∧ z.high7=C a z.low7 ∧
    z.high6=C (sixth z a) (C (sixth z a) z.low6) ∧
      ExceptionalFifth.Centre z.base (fifth z a (C (sixth z a) z.low6))

instance (z : State) (a : Nat) : Decidable (Centre z a) := by
  unfold Centre
  infer_instance

theorem bad_centre (z : State) (a : Nat) (hz : Bad z) (ha : a≤18)
    (hc : Centre z a) : False := by
  have hf : ∀ z∈badStates, ∀ a : Fin 19, Centre z a.val → False := by
    decide +kernel
  exact hf z hz ⟨a,by omega⟩ hc

#print axioms fifth_step_reach
#print axioms low_step
#print axioms low_source
#print axioms before_low_step
#print axioms zero_profile_entry
#print axioms entry_bad
#print axioms bad_base_reach
#print axioms bad_step
#print axioms bad_centre
end X07AdaptiveZeros.ExceptionalSeventhZeroPair
