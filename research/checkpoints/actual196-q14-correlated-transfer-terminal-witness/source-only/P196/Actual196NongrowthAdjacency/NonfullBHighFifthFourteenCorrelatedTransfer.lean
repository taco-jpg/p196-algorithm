import Lean

/-!
SOURCE_ONLY_UNCOMPILED.
Exact scalar transfer for the fixed Q -> A -> F -> E -> V -> U -> G -> f
pipeline. The three growing maps retain their previous source coordinate.
All ordinary/reflected bits belong to the same row and adjacent cut.
Actual-row attachment and original-language correspondence remain open.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenCorrelatedTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
inductive Grammar where
  | s00 | s01 | s11 | s10 | tail2 | tail12 | done
  deriving DecidableEq, BEq, Repr
structure Cut where
  low : Nat
  high : Nat
  deriving DecidableEq, BEq, Repr
structure State where
  prevQ : Nat
  prevV : Nat
  prevU : Nat
  q : Cut
  a : Cut
  f : Cut
  e : Cut
  v : Cut
  u : Cut
  g : Cut
  grammar : Grammar
  deriving DecidableEq, BEq, Repr
def grammarNext : Grammar → Nat → List Grammar
  | .s00, x => if x=4 then [.s01] else if x=7 then [.tail12] else []
  | .s01, x => if x=9 then [.s01] else if x=14 then [.s11]
      else if x=17 then [.tail12] else []
  | .s11, x => if x=14 then [.s10] else if x=17 then [.tail2] else []
  | .s10, x => if x=4 then [.s00] else if x=9 then [.s10]
      else if x=7 then [.tail2] else []
  | .tail2, x => if x=2 then [.done] else []
  | .tail12, x => if x=12 then [.done] else []
  | .done, _ => []
def cutNext (x : Nat) (c : Cut) : List Cut :=
  ([0,1] : List Nat).filterMap fun reflected =>
    if x≤18 ∧ c.low≤1 ∧ c.high≤1 ∧ c.high=(x+reflected)/10 then
      some ⟨(x+c.low)/10,reflected⟩
    else none
def growing (x previous : Nat) (c : Cut) : Nat :=
  (x+c.low)%10+(previous+c.high)%10
def flatNext (x : Nat) (c next : Cut) : Option Nat :=
  let total := 2*x+c.low+next.high
  let taken := 10*(next.low+c.high)
  if taken≤total ∧ total-taken≤18 then some (total-taken) else none
def flatTargets (x : Nat) (c next : Cut) : List Nat :=
  (flatNext x c next).toList
def steps (s : State) : List State := do
  let Q ← List.range 19
  let q ← cutNext Q s.q
  let A := growing Q s.prevQ s.q
  let a ← cutNext A s.a
  let F ← flatTargets A s.a a
  let f ← cutNext F s.f
  let E ← flatTargets F s.f f
  let e ← cutNext E s.e
  let V ← flatTargets E s.e e
  let v ← cutNext V s.v
  let U := growing V s.prevV s.v
  let u ← cutNext U s.u
  let G := growing U s.prevU s.u
  let g ← cutNext G s.g
  let emitted ← flatTargets G s.g g
  let grammar ← grammarNext s.grammar emitted
  pure ⟨Q,V,U,q,a,f,e,v,u,g,grammar⟩
def initial : List State := do
  let previous ← ([0,9] : List Nat)
  let qHigh ← if previous=9 then [1] else [0,1]
  let vHigh ← ([0,1] : List Nat)
  let uHigh ← ([0,1] : List Nat)
  pure ⟨previous,10,4,⟨if previous=9 then 1 else 0,qHigh⟩,
    ⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨1,vHigh⟩,⟨0,uHigh⟩,⟨1,1⟩,.s10⟩
def firstAllowed (before after : State) : Prop :=
  after.grammar=.s10 ∧
    ((before.prevQ=0 ∧
      (after.prevQ=3 ∨ after.prevQ=4 ∨ after.prevQ=12 ∨ after.prevQ=13)) ∨
     (before.prevQ=9 ∧ (after.prevQ=12 ∨ after.prevQ=13)))
instance (before after : State) : Decidable (firstAllowed before after) :=
  inferInstanceAs (Decidable (after.grammar=.s10 ∧
    ((before.prevQ=0 ∧
      (after.prevQ=3 ∨ after.prevQ=4 ∨ after.prevQ=12 ∨ after.prevQ=13)) ∨
     (before.prevQ=9 ∧ (after.prevQ=12 ∨ after.prevQ=13)))))
def starts : List State :=
  initial.flatMap fun before =>
    (steps before).filter fun after => decide (firstAllowed before after)
def traceCheck : State → List State → Bool
  | _, [] => true
  | s, t::rest => (steps s).contains t && traceCheck t rest

def witness9 : State := ⟨3,8,9,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,1⟩,⟨0,1⟩,⟨0,1⟩,⟨1,0⟩,.s10⟩

def witness10 : State := ⟨1,15,14,⟨0,0⟩,⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩,⟨1,0⟩,⟨0,0⟩,.s10⟩

def witness11 : State := ⟨5,12,9,⟨0,0⟩,⟨0,0⟩,⟨1,1⟩,⟨0,1⟩,⟨1,0⟩,⟨1,0⟩,⟨0,1⟩,.s10⟩

def witness12 : State := ⟨2,0,3,⟨0,0⟩,⟨0,0⟩,⟨1,1⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,1⟩,.tail2⟩

def witness13 : State := ⟨3,7,7,⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,1⟩,.done⟩

theorem scalar_terminal_witness :
    starts.contains witness9=true ∧
    traceCheck witness9 [witness10,witness11,witness12,witness13]=true ∧
    witness13.grammar=.done := by
  decide

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenCorrelatedTransfer.scalar_terminal_witness

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenCorrelatedTransfer
