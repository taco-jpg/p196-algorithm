import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSeventhWitness
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A finite prefix witness only. These lists are not a capsB witness,
a complete periodic orbit, or an entry from decimal196. -/
def prefixes : List (List Nat) :=
  [[13,8,11,3,12,9,5,4],
   [12,10,5,6,2,15,9],
   [5,1,11,12,5,10,9],
   [7,6,3,5,8,6,0],
   [14,12,6,10,16,12,1],
   [8,9,7,8,10,4],
   [16,18,14,17,0,9],
   [15,16,14,13,8,9],
   [11,14,10,7,18,9],
   [7,6,8,16,9],
   [15,12,17,13,0],
   [7,9,11,12,4],
   [15,9,3,5,9],
   [5,13,8,14]]

def inlets : List Nat := [0,0,0,1,0,0,0,1,1,1,0,0,0,1]

/-- The new outgoing prefix checks leave at least this literal path.
Thus those checks alone cannot establish a contradiction. -/
theorem finite_prefix_witness :
    Terminal53IncomingBounds.Source52 8 11 ∧
    (List.range 13).all (fun i =>
      decide (step (52+i) (prefixes.getD i []) (inlets.getD i 0) =
        prefixes.getD (i+1) []))=true ∧
    (prefixes.getD 4 []).take 6=[14,12,6,10,16,12] ∧
    (prefixes.getD 9 []).take 5=[7,6,8,16,9] ∧
    Terminal65ThirteenFourthPorts.Port 8 14 1 := by
  unfold Terminal53IncomingBounds.Source52 Terminal65ThirteenFourthPorts.Port
  decide +kernel

/-- The same literal late rows meet the already accepted high61
gate's actual arithmetic premises, including both dual obstructions. -/
theorem high61_premise_witness :
    Terminal61EightHighFifth.CutTwo [7,9,11,12,4] 0=1 ∧
    Terminal61EightHighFifth.CutTwo [15,9,3,5,9] 0=0 ∧
    Terminal61EightHighFifth.NoDual 62 [15,12,17,13,0] 0 0 ∧
    Terminal61EightHighFifth.NoDual 64 [15,9,3,5,9] 0 1 := by
  unfold Terminal61EightHighFifth.NoDual
  decide +kernel

#print axioms finite_prefix_witness
#print axioms high61_premise_witness
end W20ScalarT240.Terminal56SixSixteenTwelveSeventhWitness
