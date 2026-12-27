import P196.Direct196Overflow.BFiveOddElevenCentre

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BFiveOddReturnProfile
open Direct196Overflow.BFiveOddElevenCentre
set_option autoImplicit false
set_option Elab.async false

#check (finite_odd_eleven_centre_checks :
  oddElevenColumnCheck=true ∧ oddElevenCentreInputCheck=true)

#check (odd_eleven_centre_profile :
  ∀ (s : List State) (xs : List Nat) (nextStates : List State)
    (centreXs : List Nat) (centreNext : List State),
    s∈oddReturnStates → oddCentreTest s=true →
    (nextStates.getD 3 (initial 1)).low=(nextStates.getD 3 (initial 1)).high →
    (nextStates.getD 4 (initial 1)).high=(s.getD 4 (initial 1)).low →
    (xs,nextStates)∈productStep s 11 →
    (centreXs,centreNext)∈productStep nextStates 0 →
    OddElevenCentreProfile s xs nextStates centreXs)

#print axioms Direct196Overflow.BFiveOddElevenCentre.finite_odd_eleven_centre_checks
#print axioms Direct196Overflow.BFiveOddElevenCentre.odd_eleven_centre_profile
