import Candidate

/- Imported full types. Strict candidate compilation must precede this audit. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.all true

open Rec0Rotation.N64ReturnChoiceCandidate

example : Rec0Rotation.CompactArbitraryCycle.compactCycleCheck
    0 candidatePeriod candidateOrbit = true := witness
example (q : Nat) (hq : 80*candidatePeriod ≤ q) :
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore))) ∧
    P8UniversalPump.wordIter (80*candidatePeriod)
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore)) =
    P8UniversalPump.template 0 (q+candidatePeriod)
      (Rec0Rotation.replaceCore 0 Rec0Rotation.periodicDonor candidateCore) := seed q hq

#print Rec0Rotation.N64ReturnChoiceCandidate.witness
#print Rec0Rotation.N64ReturnChoiceCandidate.seed
#print axioms Rec0Rotation.N64ReturnChoiceCandidate.witness
#print axioms Rec0Rotation.N64ReturnChoiceCandidate.seed
