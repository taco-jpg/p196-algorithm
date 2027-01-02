import P196.Agent104P620Witness.PrefixInverse

/-!
SOURCE_ONLY_UNCOMPILED.
Linked local-column diagnostic for the SAME seven-row chronology Q,A,F,E,V,U,G.
All arithmetic uses the original SevenColumn.carry and SevenColumn.lowDigit.
The state retains the previous seven values and every next ordinary/reflected cut.
This module does not assert a whole admissible row, an actual196 realization,
a global invariant, or equivalence of this diagnostic grammar view with an actual history.
-/
namespace P196.Actual196NongrowthAdjacency.CoupledLinkedCutGraph
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

structure LocalState where
  previous : List Nat
  ordinary : List Nat
  reflected : List Nat
  grammar : Nat
  deriving DecidableEq, Repr

def value (xs : List Nat) (r : Nat) : Nat := xs.getD r 0

def emittedValues (s : LocalState) (q : Nat) (nextReflected : List Nat) : List Nat :=
  let a := lowDigit q (value s.ordinary 0) +
    lowDigit (value s.previous 0) (value s.reflected 0)
  let f := lowDigit a (value s.ordinary 1) + lowDigit a (value nextReflected 1)
  let e := lowDigit f (value s.ordinary 2) + lowDigit f (value nextReflected 2)
  let v := lowDigit e (value s.ordinary 3) + lowDigit e (value nextReflected 3)
  let u := lowDigit v (value s.ordinary 4) +
    lowDigit (value s.previous 4) (value s.reflected 4)
  let g := lowDigit u (value s.ordinary 5) +
    lowDigit (value s.previous 5) (value s.reflected 5)
  [q,a,f,e,v,u,g]

def ColumnChecks (s : LocalState) (xs bs : List Nat) (y : Nat) : Prop :=
  s.previous.length=7 ∧ s.ordinary.length=7 ∧ s.reflected.length=7 ∧
  xs.length=7 ∧ bs.length=7 ∧
  (∀ r : Fin 7, value xs r.val<19 ∧ value bs r.val<2 ∧
    value s.ordinary r.val<2 ∧ value s.reflected r.val<2 ∧
    carry (value xs r.val) (value bs r.val)=value s.reflected r.val) ∧
  value xs 1=lowDigit (value xs 0) (value s.ordinary 0)+
    lowDigit (value s.previous 0) (value s.reflected 0) ∧
  value xs 2=lowDigit (value xs 1) (value s.ordinary 1)+lowDigit (value xs 1) (value bs 1) ∧
  value xs 3=lowDigit (value xs 2) (value s.ordinary 2)+lowDigit (value xs 2) (value bs 2) ∧
  value xs 4=lowDigit (value xs 3) (value s.ordinary 3)+lowDigit (value xs 3) (value bs 3) ∧
  value xs 5=lowDigit (value xs 4) (value s.ordinary 4)+
    lowDigit (value s.previous 4) (value s.reflected 4) ∧
  value xs 6=lowDigit (value xs 5) (value s.ordinary 5)+
    lowDigit (value s.previous 5) (value s.reflected 5) ∧
  y=lowDigit (value xs 6) (value s.ordinary 6)+lowDigit (value xs 6) (value bs 6)

instance columnDecidable (s : LocalState) (xs bs : List Nat) (y : Nat) :
    Decidable (ColumnChecks s xs bs y) := by
  unfold ColumnChecks
  infer_instance

def nextState (s : LocalState) (xs bs : List Nat) : LocalState :=
  ⟨xs,(List.range 7).map (fun r => carry (value xs r) (value s.ordinary r)),bs,s.grammar⟩

def bitVectors : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (bitVectors n).flatMap (fun xs => [0::xs,1::xs])

def physicalSuccessors (s : LocalState) : List (Nat × LocalState) :=
  (List.range 19).flatMap fun q =>
    (bitVectors 7).flatMap fun bs =>
      let xs := emittedValues s q bs
      let y := lowDigit (value xs 6) (value s.ordinary 6)+lowDigit (value xs 6) (value bs 6)
      if ColumnChecks s xs bs y then [(y,nextState s xs bs)] else []

/-- Codes0,1,2,3 are the diagnostic views of original s00,s01,s11,s10. -/
def grammarEdges : Nat → List (Nat × Nat)
  | 0 => [(4,1)]
  | 1 => [(9,1),(14,2)]
  | 2 => [(14,3)]
  | 3 => [(4,0),(9,3)]
  | _ => []

def grammarTerminal : Nat → List Nat
  | 0 => [7,12]
  | 1 => [17,12]
  | 2 => [17,2]
  | 3 => [7,2]
  | _ => []

/-- The four published actual15 profiles are retained, including the excluded third
profile as a regression input. Unspecified following reflected bits remain free. -/
def baseProfiles : List LocalState :=
  [⟨[5,12,6,13,8,9,9],[0,1,0,1,0,0,1],[0,1,0,1,0,1,0],3⟩,
   ⟨[6,13,8,18,17,9,9],[0,1,0,1,1,0,1],[0,1,1,0,0,1,0],3⟩,
   ⟨[7,15,11,3,8,9,9],[0,1,1,0,0,0,1],[0,0,0,1,0,1,0],3⟩,
   ⟨[8,16,13,8,17,9,9],[0,1,1,0,1,0,1],[0,0,1,0,0,1,0],3⟩]

end P196.Actual196NongrowthAdjacency.CoupledLinkedCutGraph
