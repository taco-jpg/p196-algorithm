import P196.N76DeterministicSuccessor.WidthControl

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

theorem frames_checked : ∀ t : Fin 76, actualFrame t.val = frames.getD t.val (actualFrame 0) := by
  decide +kernel

#print axioms frames_length
#print axioms frames_checked

end N76Construction.WidthFour
