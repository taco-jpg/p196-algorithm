import CompactThreeTwelveAlias

#check (@Rec0Rotation.CompactThreeTwelveAlias.compact_zero_three_twelve_alias :
  ∀ (B : List Nat) (hB : ∀ b ∈ B, b ≤ 18)
    (hreset : B = [] ∨ B.head? ≠ some 9),
    Rec0Rotation.compactOK 0 (Rec0Rotation.donorPort 0 0)
      ([17,3] ++ B ++ [3,17]) = true ∧
    Rec0Rotation.compactOK 0 (Rec0Rotation.donorPort 0 0)
      ([17,12] ++ B ++ [12,17]) = true ∧
    Rec0Rotation.compactStep 0 (Rec0Rotation.donorPort 0 0)
      ([17,3] ++ B ++ [3,17]) =
      Rec0Rotation.compactStep 0 (Rec0Rotation.donorPort 0 0)
        ([17,12] ++ B ++ [12,17]))
#print axioms Rec0Rotation.CompactThreeTwelveAlias.compact_zero_three_twelve_alias

#check (@Rec0Rotation.CompactThreeTwelveAlias.compact_zero_three_twelve_runs :
  ∀ (B : List Nat) (hB : ∀ b ∈ B, b ≤ 18)
    (hreset : B = [] ∨ B.head? ≠ some 9) (t : Nat),
    Rec0Rotation.compactRun 0 ([17,3] ++ B ++ [3,17]) (t+1) =
      Rec0Rotation.compactRun 0 ([17,12] ++ B ++ [12,17]) (t+1))
#print axioms Rec0Rotation.CompactThreeTwelveAlias.compact_zero_three_twelve_runs
