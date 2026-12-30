import CompactHalfShift

#check (@Rec0Rotation.compactRun_zero_eighty_split :
  ∀ C : List Nat,
    Rec0Rotation.compactRun 0 C 80 =
      let a := Rec0Rotation.compactRun 0 C 40
      let b := Rec0Rotation.compactRun 10 a.1 40
      (b.1, a.2 && b.2))
#print axioms Rec0Rotation.compactRun_zero_eighty_split

#check (@Rec0Rotation.compactRun_ten_eighty_split :
  ∀ C : List Nat,
    Rec0Rotation.compactRun 10 C 80 =
      let a := Rec0Rotation.compactRun 10 C 40
      let b := Rec0Rotation.compactRun 0 a.1 40
      (b.1, a.2 && b.2))
#print axioms Rec0Rotation.compactRun_ten_eighty_split
