import P196.Boundaries.Seam76.DeterministicSuccessor.WidthControl

namespace N76Construction.WidthFour

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Frame where
  lowIn : Nat
  highIn : Nat
  move : Nat
  lowHead0 : List Nat
  highLeft0 : List Nat
  highRight0 : List Nat
  prefix0 : Bool
  suffix0 : Bool
  lowHead1 : List Nat
  highLeft1 : List Nat
  highRight1 : List Nat
  prefix1 : Bool
  suffix1 : Bool
  targetLeft : List Nat
  targetRight : List Nat
  deriving DecidableEq, Repr

def actualFrame (t : Nat) : Frame :=
  {
    lowIn := lowInlet t
    highIn := highInlet t 0
    move := seamMove t
    lowHead0 := lowHead t 0
    highLeft0 := highLeft t 0
    highRight0 := highRight t 0
    prefix0 := decide (prefixMatches t 0)
    suffix0 := decide (suffixMatches t 0)
    lowHead1 := lowHead t 1
    highLeft1 := highLeft t 1
    highRight1 := highRight t 1
    prefix1 := decide (prefixMatches t 1)
    suffix1 := decide (suffixMatches t 1)
    targetLeft := targetLeft t
    targetRight := targetRight t
  }

def frames : List Frame := [
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [4], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [5], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := false, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 1, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [17], targetRight := [] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [6], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [7], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [2], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [3], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 1, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [3], targetRight := [] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [0], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [1], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 1, lowHead0 := [0], highLeft0 := [4], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [5], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [10], targetRight := [] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [9], highRight0 := [], prefix0 := false, suffix0 := true, lowHead1 := [1], highLeft1 := [0], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 1, lowHead0 := [0], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [6], targetRight := [] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 1, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [17], targetRight := [] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := false, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [4], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [5], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 1, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [16], targetRight := [] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [6], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [7], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [2], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [3], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 1, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [18], targetRight := [] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [8], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [9], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := false, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [4], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [5], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 1, lowHead0 := [0], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [5], targetRight := [] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [1], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [2], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := true, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := false, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [3], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [4], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := false, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [7], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [8], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 1, lowHead0 := [0], highLeft0 := [9], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [0], highRight1 := [], prefix1 := false, suffix1 := true, targetLeft := [17], targetRight := [] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := false, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [4] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [4], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [5], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 0, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 1, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [8], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [9], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [5] },
  { lowIn := 1, highIn := 0, move := 0, lowHead0 := [5], highLeft0 := [], highRight0 := [5], prefix0 := false, suffix0 := true, lowHead1 := [6], highLeft1 := [], highRight1 := [5], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [10] },
  { lowIn := 0, highIn := 1, move := 0, lowHead0 := [0], highLeft0 := [5], highRight0 := [], prefix0 := true, suffix0 := true, lowHead1 := [1], highLeft1 := [6], highRight1 := [], prefix1 := true, suffix1 := true, targetLeft := [], targetRight := [2] },
  { lowIn := 1, highIn := 0, move := 1, lowHead0 := [2], highLeft0 := [], highRight0 := [2], prefix0 := true, suffix0 := true, lowHead1 := [3], highLeft1 := [], highRight1 := [2], prefix1 := false, suffix1 := true, targetLeft := [13], targetRight := [] }
]

theorem frames_length : frames.length = 76 := by decide +kernel

/-- The numeric decisions are individual phase checks. The Boolean conjunction
    below only assembles their already checked results. -/
private def frameCheck (t : Nat) : Bool :=
  decide (actualFrame t = frames.getD t (actualFrame 0))

private theorem frameChecked00 : frameCheck 0 = true := by decide +kernel
#print axioms frameChecked00

private theorem frameChecked01 : frameCheck 1 = true := by decide +kernel
#print axioms frameChecked01

private theorem frameChecked02 : frameCheck 2 = true := by decide +kernel
#print axioms frameChecked02

private theorem frameChecked03 : frameCheck 3 = true := by decide +kernel
#print axioms frameChecked03

private theorem frameChecked04 : frameCheck 4 = true := by decide +kernel
#print axioms frameChecked04

private theorem frameChecked05 : frameCheck 5 = true := by decide +kernel
#print axioms frameChecked05

private theorem frameChecked06 : frameCheck 6 = true := by decide +kernel
#print axioms frameChecked06

private theorem frameChecked07 : frameCheck 7 = true := by decide +kernel
#print axioms frameChecked07

private theorem frameChecked08 : frameCheck 8 = true := by decide +kernel
#print axioms frameChecked08

private theorem frameChecked09 : frameCheck 9 = true := by decide +kernel
#print axioms frameChecked09

private theorem frameChecked10 : frameCheck 10 = true := by decide +kernel
#print axioms frameChecked10

private theorem frameChecked11 : frameCheck 11 = true := by decide +kernel
#print axioms frameChecked11

private theorem frameChecked12 : frameCheck 12 = true := by decide +kernel
#print axioms frameChecked12

private theorem frameChecked13 : frameCheck 13 = true := by decide +kernel
#print axioms frameChecked13

private theorem frameChecked14 : frameCheck 14 = true := by decide +kernel
#print axioms frameChecked14

private theorem frameChecked15 : frameCheck 15 = true := by decide +kernel
#print axioms frameChecked15

private theorem frameChecked16 : frameCheck 16 = true := by decide +kernel
#print axioms frameChecked16

private theorem frameChecked17 : frameCheck 17 = true := by decide +kernel
#print axioms frameChecked17

private theorem frameChecked18 : frameCheck 18 = true := by decide +kernel
#print axioms frameChecked18

private theorem frameChecked19 : frameCheck 19 = true := by decide +kernel
#print axioms frameChecked19

private theorem frameChecked20 : frameCheck 20 = true := by decide +kernel
#print axioms frameChecked20

private theorem frameChecked21 : frameCheck 21 = true := by decide +kernel
#print axioms frameChecked21

private theorem frameChecked22 : frameCheck 22 = true := by decide +kernel
#print axioms frameChecked22

private theorem frameChecked23 : frameCheck 23 = true := by decide +kernel
#print axioms frameChecked23

private theorem frameChecked24 : frameCheck 24 = true := by decide +kernel
#print axioms frameChecked24

private theorem frameChecked25 : frameCheck 25 = true := by decide +kernel
#print axioms frameChecked25

private theorem frameChecked26 : frameCheck 26 = true := by decide +kernel
#print axioms frameChecked26

private theorem frameChecked27 : frameCheck 27 = true := by decide +kernel
#print axioms frameChecked27

private theorem frameChecked28 : frameCheck 28 = true := by decide +kernel
#print axioms frameChecked28

private theorem frameChecked29 : frameCheck 29 = true := by decide +kernel
#print axioms frameChecked29

private theorem frameChecked30 : frameCheck 30 = true := by decide +kernel
#print axioms frameChecked30

private theorem frameChecked31 : frameCheck 31 = true := by decide +kernel
#print axioms frameChecked31

private theorem frameChecked32 : frameCheck 32 = true := by decide +kernel
#print axioms frameChecked32

private theorem frameChecked33 : frameCheck 33 = true := by decide +kernel
#print axioms frameChecked33

private theorem frameChecked34 : frameCheck 34 = true := by decide +kernel
#print axioms frameChecked34

private theorem frameChecked35 : frameCheck 35 = true := by decide +kernel
#print axioms frameChecked35

private theorem frameChecked36 : frameCheck 36 = true := by decide +kernel
#print axioms frameChecked36

private theorem frameChecked37 : frameCheck 37 = true := by decide +kernel
#print axioms frameChecked37

private theorem frameChecked38 : frameCheck 38 = true := by decide +kernel
#print axioms frameChecked38

private theorem frameChecked39 : frameCheck 39 = true := by decide +kernel
#print axioms frameChecked39

private theorem frameChecked40 : frameCheck 40 = true := by decide +kernel
#print axioms frameChecked40

private theorem frameChecked41 : frameCheck 41 = true := by decide +kernel
#print axioms frameChecked41

private theorem frameChecked42 : frameCheck 42 = true := by decide +kernel
#print axioms frameChecked42

private theorem frameChecked43 : frameCheck 43 = true := by decide +kernel
#print axioms frameChecked43

private theorem frameChecked44 : frameCheck 44 = true := by decide +kernel
#print axioms frameChecked44

private theorem frameChecked45 : frameCheck 45 = true := by decide +kernel
#print axioms frameChecked45

private theorem frameChecked46 : frameCheck 46 = true := by decide +kernel
#print axioms frameChecked46

private theorem frameChecked47 : frameCheck 47 = true := by decide +kernel
#print axioms frameChecked47

private theorem frameChecked48 : frameCheck 48 = true := by decide +kernel
#print axioms frameChecked48

private theorem frameChecked49 : frameCheck 49 = true := by decide +kernel
#print axioms frameChecked49

private theorem frameChecked50 : frameCheck 50 = true := by decide +kernel
#print axioms frameChecked50

private theorem frameChecked51 : frameCheck 51 = true := by decide +kernel
#print axioms frameChecked51

private theorem frameChecked52 : frameCheck 52 = true := by decide +kernel
#print axioms frameChecked52

private theorem frameChecked53 : frameCheck 53 = true := by decide +kernel
#print axioms frameChecked53

private theorem frameChecked54 : frameCheck 54 = true := by decide +kernel
#print axioms frameChecked54

private theorem frameChecked55 : frameCheck 55 = true := by decide +kernel
#print axioms frameChecked55

private theorem frameChecked56 : frameCheck 56 = true := by decide +kernel
#print axioms frameChecked56

private theorem frameChecked57 : frameCheck 57 = true := by decide +kernel
#print axioms frameChecked57

private theorem frameChecked58 : frameCheck 58 = true := by decide +kernel
#print axioms frameChecked58

private theorem frameChecked59 : frameCheck 59 = true := by decide +kernel
#print axioms frameChecked59

private theorem frameChecked60 : frameCheck 60 = true := by decide +kernel
#print axioms frameChecked60

private theorem frameChecked61 : frameCheck 61 = true := by decide +kernel
#print axioms frameChecked61

private theorem frameChecked62 : frameCheck 62 = true := by decide +kernel
#print axioms frameChecked62

private theorem frameChecked63 : frameCheck 63 = true := by decide +kernel
#print axioms frameChecked63

private theorem frameChecked64 : frameCheck 64 = true := by decide +kernel
#print axioms frameChecked64

private theorem frameChecked65 : frameCheck 65 = true := by decide +kernel
#print axioms frameChecked65

private theorem frameChecked66 : frameCheck 66 = true := by decide +kernel
#print axioms frameChecked66

private theorem frameChecked67 : frameCheck 67 = true := by decide +kernel
#print axioms frameChecked67

private theorem frameChecked68 : frameCheck 68 = true := by decide +kernel
#print axioms frameChecked68

private theorem frameChecked69 : frameCheck 69 = true := by decide +kernel
#print axioms frameChecked69

private theorem frameChecked70 : frameCheck 70 = true := by decide +kernel
#print axioms frameChecked70

private theorem frameChecked71 : frameCheck 71 = true := by decide +kernel
#print axioms frameChecked71

private theorem frameChecked72 : frameCheck 72 = true := by decide +kernel
#print axioms frameChecked72

private theorem frameChecked73 : frameCheck 73 = true := by decide +kernel
#print axioms frameChecked73

private theorem frameChecked74 : frameCheck 74 = true := by decide +kernel
#print axioms frameChecked74

private theorem frameChecked75 : frameCheck 75 = true := by decide +kernel
#print axioms frameChecked75

private theorem allFramesChecked : (List.range 76).all frameCheck = true := by
  simp only [List.range_succ, List.range_zero, List.all_append,
    List.all_cons, List.all_nil, Bool.true_and, Bool.and_true,
    frameChecked00, frameChecked01, frameChecked02, frameChecked03, frameChecked04,
    frameChecked05, frameChecked06, frameChecked07, frameChecked08, frameChecked09,
    frameChecked10, frameChecked11, frameChecked12, frameChecked13, frameChecked14,
    frameChecked15, frameChecked16, frameChecked17, frameChecked18, frameChecked19,
    frameChecked20, frameChecked21, frameChecked22, frameChecked23, frameChecked24,
    frameChecked25, frameChecked26, frameChecked27, frameChecked28, frameChecked29,
    frameChecked30, frameChecked31, frameChecked32, frameChecked33, frameChecked34,
    frameChecked35, frameChecked36, frameChecked37, frameChecked38, frameChecked39,
    frameChecked40, frameChecked41, frameChecked42, frameChecked43, frameChecked44,
    frameChecked45, frameChecked46, frameChecked47, frameChecked48, frameChecked49,
    frameChecked50, frameChecked51, frameChecked52, frameChecked53, frameChecked54,
    frameChecked55, frameChecked56, frameChecked57, frameChecked58, frameChecked59,
    frameChecked60, frameChecked61, frameChecked62, frameChecked63, frameChecked64,
    frameChecked65, frameChecked66, frameChecked67, frameChecked68, frameChecked69,
    frameChecked70, frameChecked71, frameChecked72, frameChecked73, frameChecked74,
    frameChecked75]

theorem frames_checked : ∀ t : Fin 76, actualFrame t.val = frames.getD t.val (actualFrame 0) := by
  intro t
  exact of_decide_eq_true (List.all_eq_true.mp allFramesChecked t.val
    (List.mem_range.mpr t.isLt))

#print axioms frames_length
#print axioms frames_checked

end N76Construction.WidthFour
