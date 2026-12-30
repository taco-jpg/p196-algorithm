import CompactCompatibility

/-! Supplementary exact-type audit, not an added automatic Gate02 stage.
This text is native-unentered and declares no new theorem. -/
#check (@Rec0Rotation.compactRun_compatible_lap :
  ∀ {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : (Rec0Rotation.compactRun u C 80).2 = true),
    Rec0Rotation.Lap (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C)
      (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor
        (Rec0Rotation.compactRun u C 80).1))
#print axioms Rec0Rotation.compactRun_compatible_lap

#check (@Rec0Rotation.compactRun_actual_of_incoming_lap :
  ∀ {u : Nat} {C D : List Nat} (hu : u ≤ 19)
    (h : (Rec0Rotation.compactRun u C 80).2 = true)
    (hin : Rec0Rotation.Lap D
      (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C))
    (q : Nat) (hq : 1 ≤ q),
    P8UniversalPump.wordIter 80
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C)) =
    P8UniversalPump.template 0 (q+1)
      (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor
        (Rec0Rotation.compactRun u C 80).1))
#print axioms Rec0Rotation.compactRun_actual_of_incoming_lap
