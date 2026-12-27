import P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle

/-!
SOURCE_ONLY_UNCOMPILED.
The five-row local cycle extends through K/J/C/B/F/A/E/D with clocks
[0,0,0,0,1,1,1]. All thirteen rows satisfy their local coefficient
bounds and both carry recurrences. No finite symmetric word,
center closure, actual196 occurrence or P196 return cycle is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace P196.Direct196Nongrowth.GroupThreeFullNineLocalCycle
open P196.Direct196Nongrowth.GroupThreeUpperNineLocalCycle

structure FullState where
  upper : State
  k : Port
  j : Port
  c : Port
  b : Port
  f : Port
  a : Port
  e : Port
  d : Port
  deriving DecidableEq

def DownstreamStep (previous current : FullState) : Prop :=
  PortStep previous.k current.k ∧
  PortStep previous.j current.j ∧
  PortStep previous.c current.c ∧
  PortStep previous.b current.b ∧
  PortStep previous.f current.f ∧
  PortStep previous.a current.a ∧
  PortStep previous.e current.e ∧
  PortStep previous.d current.d ∧
  nongrowingEmission previous.k current.k = current.j.q ∧
  nongrowingEmission previous.j current.j = current.c.q ∧
  nongrowingEmission previous.c current.c = current.b.q ∧
  nongrowingEmission previous.b current.b = current.f.q ∧
  growingEmission previous.f current.f = current.a.q ∧
  growingEmission previous.a current.a = current.e.q ∧
  growingEmission previous.e current.e = current.d.q

instance (previous current : FullState) :
    Decidable (DownstreamStep previous current) := by
  unfold DownstreamStep
  infer_instance

def FullStep (previous current : FullState) : Prop :=
  Step previous.upper current.upper ∧
  current.k.q = 9 ∧ DownstreamStep previous current

instance (previous current : FullState) :
    Decidable (FullStep previous current) := by
  unfold FullStep
  infer_instance

def atSeven (upper : State) : FullState :=
  ⟨upper,⟨9,1,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨9,0,1⟩,
    ⟨9,0,0⟩,⟨18,1,1⟩,⟨15,1,1⟩,⟨8,0,1⟩⟩

def atEight (upper : State) : FullState :=
  ⟨upper,⟨9,1,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨9,0,1⟩,
    ⟨9,0,0⟩,⟨18,1,1⟩,⟨18,1,1⟩,⟨15,1,1⟩⟩

def steady (upper : State) : FullState :=
  ⟨upper,⟨9,1,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨9,0,1⟩,
    ⟨9,0,0⟩,⟨18,1,1⟩,⟨18,1,1⟩,⟨18,1,1⟩⟩

def liftAt : Nat → State → FullState
  | 0, upper => atSeven upper
  | 1, upper => atEight upper
  | _+2, upper => steady upper

theorem full_lift_step (n : Nat) (previous current : State)
    (h : Step previous current) :
    FullStep (liftAt n previous) (liftAt (n+1) current) := by
  cases n with
  | zero =>
      simp [liftAt,atSeven,atEight,FullStep,DownstreamStep,
        PortStep,Bounded,growingEmission,nongrowingEmission,h]
  | succ n =>
      cases n with
      | zero =>
          simp [liftAt,atEight,steady,FullStep,DownstreamStep,
            PortStep,Bounded,growingEmission,nongrowingEmission,h]
      | succ n =>
          simp [liftAt,steady,FullStep,DownstreamStep,
            PortStep,Bounded,growingEmission,nongrowingEmission,h]

def initialSix : FullState :=
  ⟨⟨⟨13,1,0⟩,⟨3,0,0⟩,⟨7,0,1⟩,⟨15,1,1⟩,⟨12,1,1⟩⟩,
    ⟨9,1,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨9,0,1⟩,
    ⟨9,0,0⟩,⟨15,1,1⟩,⟨11,1,1⟩,⟨1,0,0⟩⟩

theorem full_seed6_to_seed7 : FullStep initialSix (atSeven seed) := by
  decide

theorem full_seed7_has_infinite_local_run :
    ∃ run : Nat → FullState, run 0 = atSeven seed ∧
      (∀ n, FullStep (run n) (run (n+1))) ∧
      (∀ n, 2 ≤ n → (run n).d.q = 18) := by
  obtain ⟨upper,hZero,hUpper⟩ := seed_has_infinite_local_run
  refine ⟨fun n => liftAt n (upper n), ?_, ?_, ?_⟩
  · simpa only [liftAt,hZero]
  · exact fun n => full_lift_step n (upper n) (upper (n+1)) (hUpper n)
  · intro n hTwo
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => rfl

theorem full_seed6_has_infinite_local_run :
    ∃ run : Nat → FullState, run 0 = initialSix ∧
      ∀ n, FullStep (run n) (run (n+1)) := by
  obtain ⟨tail,hZero,hTail,_hEighteen⟩ :=
    full_seed7_has_infinite_local_run
  refine ⟨(fun n => match n with | 0 => initialSix | k+1 => tail k),
    rfl, ?_⟩
  intro n
  cases n with
  | zero => simpa only [hZero] using full_seed6_to_seed7
  | succ n => exact hTail n

#print axioms full_lift_step
#print axioms full_seed6_to_seed7
#print axioms full_seed7_has_infinite_local_run
#print axioms full_seed6_has_infinite_local_run
end P196.Direct196Nongrowth.GroupThreeFullNineLocalCycle
