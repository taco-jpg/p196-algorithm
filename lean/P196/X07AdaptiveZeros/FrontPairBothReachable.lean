import P196.X07AdaptiveZeros.FrontPairOptimal

/-! An exact seven-edge entry from the phase-sixteen two-front data into
the diagonal copy of the existing 27-edge critical cycle. The two front
pairs share one outer input and one growth bit. Their farther inputs are
independent binary ports. This is reachability in the stated finite
relaxation, not an ordinary decimal realization. In particular, this entry
does not impose the extra actual initial-carry information. -/

namespace X07AdaptiveZeros.FrontPairBothReachable

abbrev State := Nat × (Nat × Nat) × (Nat × Nat)
abbrev Input := Fin 2 × Fin 2 × Fin 2

def initial : State := (8,(3,8),(5,13))

def diagonal (s : Nat × Nat × Nat) : State :=
  (s.1,(s.2.1,s.2.2),(s.2.1,s.2.2))

def step (s : State) (u : Input) : State :=
  let g := frontPairOuterCarry s.1 u.1.val
  (frontPairOuterNext s.1 u.1.val,
    frontPairStep g s.2.1.1 s.2.1.2 u.2.1.val,
    frontPairStep g s.2.2.1 s.2.2.2 u.2.2.val)

def growth (s : State) (u : Input) : Nat :=
  frontPairOuterCarry s.1 u.1.val

def erosion (s : State) (u : Input) : Nat :=
  let g := growth s u
  (frontPairErosion g s.2.1.1 s.2.1.2 u.2.1.val +
    frontPairErosion g s.2.2.1 s.2.2.2 u.2.2.val)/2

def run : State → List Input → State
  | s, [] => s
  | s, u :: us => run (step s u) us

def growthCount : State → List Input → Nat
  | _, [] => 0
  | s, u :: us => growth s u + growthCount (step s u) us

def erosionCount : State → List Input → Nat
  | _, [] => 0
  | s, u :: us => erosion s u + erosionCount (step s u) us

def valid (s : State) : Bool :=
  decide (0<s.1 ∧ s.1≤18 ∧ s.2.1.1≤18 ∧ s.2.1.2≤18 ∧
    s.2.2.1≤18 ∧ s.2.2.2≤18)

def validTrace : State → List Input → Bool
  | s, [] => valid s
  | s, u :: us => valid s && validTrace (step s u) us

def entryStates : List State :=
  [(8,(3,8),(5,13)),(16,(6,16),(11,6)),(7,(6,13),(2,8)),
   (14,(13,6),(4,16)),(5,(4,10),(4,11)),(10,(9,0),(9,2)),
   (1,(9,9),(9,11)),(2,(1,9),(1,9))]

def entryInputs : List Input :=
  [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,0)]

def entryGrowths : List Nat := [0,1,0,1,0,1,0]
def entryErosions : List Nat := [0,1,0,1,0,1,2]

def entryStateAt (i : Nat) : State := entryStates.getD i initial
def entryInputAt (i : Nat) : Input := entryInputs.getD i (0,0,0)

theorem phase16_entry_domains : ∀ i : Fin 8,
    valid (entryStateAt i.val)=true := by decide

theorem phase16_entry_edges : ∀ i : Fin 7,
    let s := entryStateAt i.val
    let u := entryInputAt i.val
    step s u=entryStateAt (i.val+1) ∧
      growth s u=entryGrowths.getD i.val 0 ∧
      erosion s u=entryErosions.getD i.val 0 := by decide

/-- The reachable diagonal vertex is index five of the existing critical
cycle, namely outer 2 with both front pairs equal to (1,9). -/
theorem phase16_reaches_diagonal_critical :
    run initial entryInputs=diagonal (FrontPairOptimal.stateAt 5) := by decide

theorem phase16_entry_totals :
    entryInputs.length=7 ∧ entryStates.length=8 ∧
      growthCount initial entryInputs=3 ∧
      erosionCount initial entryInputs=5 ∧
      validTrace initial entryInputs=true := by decide

#print axioms phase16_entry_domains
#print axioms phase16_entry_edges
#print axioms phase16_reaches_diagonal_critical
#print axioms phase16_entry_totals
end X07AdaptiveZeros.FrontPairBothReachable
