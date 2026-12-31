import CompactTwoLapCandidate
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactTwoLapCandidate

example (C D : List Nat) :
    twoLap48Check C D = true ↔
      C.length = 48 ∧ D.length = 48 ∧ C ≠ D ∧
      (compactRun 0 C 80).2 = true ∧
      (compactRun 0 C 80).1 = D ∧
      (compactRun 0 D 80).2 = true ∧
      (compactRun 0 D 80).1 = C :=
  twoLap48Check_iff C D

example {C D : List Nat} (h : twoLap48Check C D = true)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter 160 (template 0 q (replaceCore 0 periodicDonor C)) =
      template 0 (q+2) (replaceCore 0 periodicDonor C) :=
  twoLap48Check_return h q hq

example {C D : List Nat} (h : twoLap48Check C D = true)
    (q : Nat) (hq : 160 ≤ q) :
    0 < val 10 (template 0 q (replaceCore 0 periodicDonor C)) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor C))) ∧
      wordIter 160 (template 0 q (replaceCore 0 periodicDonor C)) =
        template 0 (q+2) (replaceCore 0 periodicDonor C) :=
  twoLap48Check_seed h q hq

#print axioms Rec0Rotation.CompactTwoLapCandidate.twoLap48Check_iff
#print axioms Rec0Rotation.CompactTwoLapCandidate.twoLap48Check_return
#print axioms Rec0Rotation.CompactTwoLapCandidate.twoLap48Check_seed
