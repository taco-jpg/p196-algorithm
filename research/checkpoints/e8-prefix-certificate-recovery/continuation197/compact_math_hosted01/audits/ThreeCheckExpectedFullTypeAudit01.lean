import CompactThreeCheck

/-! Supplementary exact-type audit, not an added automatic Gate02 stage.
This text is native-unentered and declares no new theorem. -/
#check (@Rec0Rotation.compactThreeCheck_trial :
  ∀ {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : Rec0Rotation.compactThreeCheck u C = true),
    Rec0Rotation.trial
      (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C) = true)
#print axioms Rec0Rotation.compactThreeCheck_trial

#check (@Rec0Rotation.compactThreeCheck_seed :
  ∀ {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : Rec0Rotation.compactThreeCheck u C = true)
    (q : Nat) (hq : 1 ≤ q),
    0 < Agent120.Neutral.val 10
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C)) ∧
    Agent120.Neutral.Lychrel 10
      (Agent120.Neutral.val 10
        (P8UniversalPump.template 0 q
          (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C))) ∧
    P8UniversalPump.wordIter 240
      (P8UniversalPump.template 0 q
        (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C)) =
    P8UniversalPump.template 0 (q+3)
      (Rec0Rotation.replaceCore u Rec0Rotation.periodicDonor C))
#print axioms Rec0Rotation.compactThreeCheck_seed
