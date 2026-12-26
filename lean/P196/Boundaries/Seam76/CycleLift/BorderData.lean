import P196.Boundaries.Seam76.CycleLift.PhaseFacts

/-! Exact fixed borders surrounding the two normalized Q words. The central
window has one additional coefficient so that the overflow lag is retained. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def beforeLength (t : Nat) : Nat := (pieces t).U.length + (pieces t).left.length

def lowBefore (t : Nat) : List Nat :=
  let p := pieces t
  mwYU 10 p.B p.U ++ (norm 10 p.left (mwcU 10 p.B p.U)).1

def highBefore (t hi : Nat) : List Nat :=
  let p := pieces t
  let a := norm 10 p.left.reverse hi
  let b := norm 10 p.U.reverse a.2
  let c := norm 10 p.U.reverse b.2
  (c.1.take (growth t)).reverse ++ (b.1.reverse ++ a.1.reverse)

def lowAfter (t lo : Nat) : List Nat :=
  let p := pieces t
  let a := norm 10 p.right lo
  let b := norm 10 p.V a.2
  a.1 ++ b.1

def highAfter (t lo : Nat) : List Nat :=
  let p := pieces t
  let a := norm 10 p.right lo
  let b := norm 10 p.V a.2
  let c := norm 10 p.C b.2
  let d := norm 10 p.V.reverse c.2
  let e := norm 10 p.right.reverse d.2
  let f := norm 10 p.V.reverse d.2
  e.1.reverse ++ (f.1.drop (growth t)).reverse

def targetBefore (t : Nat) : List Nat :=
  rp (pieces (t + 1)).U (trims t).pJL ++ (pieces (t + 1)).left

def targetAfter (t : Nat) : List Nat :=
  (pieces (t + 1)).right ++ rp (pieces (t + 1)).V (trims t).pJR

def seamMove (t : Nat) : Nat := (targetBefore t).length - beforeLength t

def lowHead (t lo : Nat) : List Nat := (lowAfter t lo).take 1
def highLeft (t hi : Nat) : List Nat := (highBefore t hi).drop (beforeLength t)
def highRight (t lo : Nat) : List Nat := (highAfter t lo).take (1 - growth t)

def prefixOut (t hi : Nat) : List Nat :=
  List.zipWith (· + ·) (lowBefore t) ((highBefore t hi).take (beforeLength t))

def suffixOut (t lo : Nat) : List Nat :=
  List.zipWith (· + ·) ((lowAfter t lo).drop 1)
    ((highAfter t lo).drop (1 - growth t))

def targetPrefix (t : Nat) : List Nat := (targetBefore t).take (beforeLength t)
def targetLeft (t : Nat) : List Nat := (targetBefore t).drop (beforeLength t)
def targetRight (t : Nat) : List Nat := (targetAfter t).take (1 - seamMove t)
def targetSuffix (t : Nat) : List Nat := (targetAfter t).drop (1 - seamMove t)

def middleOut (t lo hi : Nat) (X Y : List Nat) : List Nat :=
  List.zipWith (· + ·) (X ++ lowHead t lo)
    (highLeft t hi ++ (Y.reverse ++ highRight t lo))

def targetMiddle (t : Nat) (Z : List Nat) : List Nat :=
  targetLeft t ++ (Z ++ targetRight t)

def prefixMatches (t hi : Nat) : Prop := prefixOut t hi = targetPrefix t
def suffixMatches (t lo : Nat) : Prop := suffixOut t lo = targetSuffix t

instance (t hi : Nat) : Decidable (prefixMatches t hi) := by
  unfold prefixMatches
  infer_instance

instance (t lo : Nat) : Decidable (suffixMatches t lo) := by
  unfold suffixMatches
  infer_instance

end N76CycleLift
