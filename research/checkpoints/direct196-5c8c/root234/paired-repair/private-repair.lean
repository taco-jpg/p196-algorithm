/-!
SOURCE_ONLY_UNCOMPILED_PRIVATE_REPAIR.
Nat-only normalization for the two measured failed paired-source obligations.
Every premise is supplied by the unchanged existing physical proof.
-/

private theorem paired_source_here_nat
    (v x c low high nextHigh nextLow : Nat)
    (previous : v=2 ∨ v=11)
    (xBound : x≤18) (cBound : c≤1)
    (highBound : high≤1) (nextHighBound : nextHigh≤1)
    (before : low=(v+c)/10)
    (ordinary : nextLow=(x+low)/10)
    (reflected : high=(x+nextHigh)/10)
    (emitted : 9=(x+low)%10+(v+high)%10) :
    (x=7 ∧ nextLow=0 ∧ high=0) ∨
    (x=16 ∧ nextLow=1 ∧ high=1) := by
  have highCases : high=0 ∨ high=1 := by omega
  rcases previous with previousTwo | previousEleven
  · subst v
    have lowZero : low=0 := by omega
    rw [lowZero] at ordinary emitted
    simp only [Nat.add_zero] at ordinary emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega
  · subst v
    have lowOne : low=1 := by omega
    rw [lowOne] at ordinary emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega

private theorem paired_source_next_nat
    (x low oldHigh y high lastHigh : Nat)
    (sourceHere :
      (x=7 ∧ low=0 ∧ oldHigh=0) ∨
      (x=16 ∧ low=1 ∧ oldHigh=1))
    (yBound : y≤18) (highBound : high≤1) (lastHighBound : lastHigh≤1)
    (reflected : high=(y+lastHigh)/10)
    (emitted : 9=(y+low)%10+(x+high)%10) :
    y=2 ∨ y=11 := by
  have highCases : high=0 ∨ high=1 := by omega
  rcases sourceHere with firstCase | secondCase
  · rw [firstCase.1,firstCase.2.1] at emitted
    simp only [Nat.add_zero] at emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega
  · rw [secondCase.1,secondCase.2.1] at emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega
