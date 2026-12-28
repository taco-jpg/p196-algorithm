import P196.Direct196Overflow.BFiveOddReturnProfile

/-!
SOURCE_ONLY_UNCOMPILED.
Refine the four retained odd return profiles at the actual odd centre.
Both complete surviving columns remain present. The following centre
inputs are correlated to the same prior V low bit. No width, canonical,
orbit, or existence conclusion is asserted by this finite module.
-/
namespace Direct196Overflow.BFiveOddElevenCentre

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BFiveOddReturnProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def oddElevenColumns : List (List State × (List Nat × List State)) :=
  [([⟨0,0,0,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,0,0,-1,true⟩,
      ⟨1,0,1,6,true⟩,⟨1,0,1,6,true⟩],
    ([5,12,6,10,14],
     [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩,
      ⟨1,1,1,1,true⟩,⟨1,1,0,4,true⟩])),
   ([⟨0,0,0,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,0,0,-1,true⟩,
      ⟨1,0,1,6,true⟩,⟨1,1,1,5,true⟩],
    ([5,12,6,10,14],
     [⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩,
      ⟨1,1,1,1,true⟩,⟨1,1,1,5,true⟩]))]

def OddElevenCentreProfile (s : List State) (xs : List Nat)
    (nextStates : List State) (centreXs : List Nat) : Prop :=
  (s,(xs,nextStates))∈oddElevenColumns ∧
  centreXs=[10,4,2,10,if (s.getD 4 (initial 1)).low=0 then 5 else 14]

def oddElevenColumnCheck : Bool :=
  oddReturnStates.all fun s =>
    (productStep s 11).all fun z =>
      decide ((oddCentreTest s=true ∧
        (z.2.getD 3 (initial 1)).low=(z.2.getD 3 (initial 1)).high ∧
        (z.2.getD 4 (initial 1)).high=(s.getD 4 (initial 1)).low) →
        (s,z)∈oddElevenColumns)

def oddElevenCentreInputCheck : Bool :=
  oddElevenColumns.all fun a =>
    (productStep a.2.2 0).all fun b =>
      decide (b.1=[10,4,2,10,if (a.1.getD 4 (initial 1)).low=0 then 5 else 14])

theorem finite_odd_eleven_centre_checks :
    oddElevenColumnCheck=true ∧ oddElevenCentreInputCheck=true := by
  constructor <;> decide +kernel

/-- The same supplied columns are retained. The two port equalities
come from their actual common-cut indices in the physical consumer. -/
theorem odd_eleven_centre_profile
    (s : List State) (xs : List Nat) (nextStates : List State)
    (centreXs : List Nat) (centreNext : List State)
    (hs : s∈oddReturnStates) (hc : oddCentreTest s=true)
    (hu : (nextStates.getD 3 (initial 1)).low=(nextStates.getD 3 (initial 1)).high)
    (hv : (nextStates.getD 4 (initial 1)).high=(s.getD 4 (initial 1)).low)
    (hstep : (xs,nextStates)∈productStep s 11)
    (hcentre : (centreXs,centreNext)∈productStep nextStates 0) :
    OddElevenCentreProfile s xs nextStates centreXs := by
  have first := (List.all_eq_true.mp finite_odd_eleven_centre_checks.1) s hs
  have column := (List.all_eq_true.mp first) (xs,nextStates) hstep
  have columnRule : (oddCentreTest s=true ∧
      (nextStates.getD 3 (initial 1)).low=(nextStates.getD 3 (initial 1)).high ∧
      (nextStates.getD 4 (initial 1)).high=(s.getD 4 (initial 1)).low) →
      (s,(xs,nextStates))∈oddElevenColumns := of_decide_eq_true column
  have chosen : (s,(xs,nextStates))∈oddElevenColumns := columnRule ⟨hc,hu,hv⟩
  have second :=
    (List.all_eq_true.mp finite_odd_eleven_centre_checks.2) (s,(xs,nextStates)) chosen
  have inputs := (List.all_eq_true.mp second) (centreXs,centreNext) hcentre
  exact ⟨chosen,of_decide_eq_true inputs⟩

#print axioms Direct196Overflow.BFiveOddElevenCentre.finite_odd_eleven_centre_checks
#print axioms Direct196Overflow.BFiveOddElevenCentre.odd_eleven_centre_profile
end Direct196Overflow.BFiveOddElevenCentre
