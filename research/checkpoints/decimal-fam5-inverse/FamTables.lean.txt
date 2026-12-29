import FamInverse

/-! Literal full-word inverse certificates. Machine state 1 is the initial
state and zero is the missing edge. Each row with source zero retains a
reachable partial parse that cannot lead to a valid center. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
namespace DecimalFam5
open Agent107.FoldedTransducer

def m2 : Machine where
  edge
    | 1, 2 => 2
    | 2, 12 => 3
    | 3, 9 => 3
    | _, _ => 0
  final
    | 3, none => true
    | _, _ => false

def m3 : Machine where
  edge
    | 1, 1 => 2
    | 2, 6 => 3
    | 3, 4 => 4
    | 4, 9 => 4
    | 4, 14 => 5
    | 5, 14 => 6
    | 6, 4 => 3
    | 6, 9 => 6
    | _, _ => 0
  final
    | 3, none => true
    | 5, none => true
    | _, _ => false

def cert3 : List Row :=
  [⟨⟨0, 0, 0, -1, false⟩, 1, 1⟩,
   ⟨⟨1, 0, 1, 1, false⟩, 1, 0⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 2, 2⟩,
   ⟨⟨1, 1, 0, 1, true⟩, 2, 0⟩,
   ⟨⟨1, 1, 1, 2, true⟩, 2, 0⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 3, 3⟩,
   ⟨⟨0, 0, 1, -1, true⟩, 3, 4⟩,
   ⟨⟨0, 1, 1, -1, true⟩, 3, 5⟩,
   ⟨⟨0, 1, 0, -1, true⟩, 3, 6⟩]

theorem check3 : checked m2 m3 cert3 = true := by decide +kernel
#print axioms check3

def m4 : Machine where
  edge
    | 1, 10 => 2
    | 2, 14 => 3
    | 3, 9 => 4
    | 4, 4 => 5
    | 4, 9 => 4
    | 5, 9 => 6
    | 6, 9 => 6
    | 6, 14 => 3
    | _, _ => 0
  final
    | 2, some 14 => true
    | 4, some 4 => true
    | 6, some 14 => true
    | _, _ => false

def cert4 : List Row :=
  [⟨⟨0, 0, 0, -1, false⟩, 1, 0⟩,
   ⟨⟨1, 0, 1, 1, false⟩, 1, 1⟩,
   ⟨⟨1, 1, 0, 0, true⟩, 2, 0⟩,
   ⟨⟨1, 1, 1, 1, true⟩, 2, 2⟩,
   ⟨⟨1, 0, 0, 5, true⟩, 3, 0⟩,
   ⟨⟨1, 0, 1, 6, true⟩, 3, 0⟩,
   ⟨⟨1, 1, 0, 4, true⟩, 3, 3⟩,
   ⟨⟨1, 1, 1, 5, true⟩, 3, 0⟩,
   ⟨⟨1, 1, 0, 9, true⟩, 4, 4⟩,
   ⟨⟨1, 0, 0, 4, true⟩, 5, 0⟩,
   ⟨⟨1, 0, 1, 5, true⟩, 5, 5⟩,
   ⟨⟨1, 0, 1, 0, true⟩, 6, 6⟩]

theorem check4 : checked m3 m4 cert4 = true := by decide +kernel
#print axioms check4

def m5 : Machine where
  edge
    | 1, 5 => 2
    | 2, 7 => 3
    | 3, 4 => 4
    | 4, 9 => 4
    | 4, 12 => 5
    | 4, 14 => 6
    | 5, 4 => 7
    | 5, 9 => 8
    | 6, 11 => 9
    | 6, 14 => 10
    | 7, 4 => 11
    | 7, 7 => 3
    | 8, 4 => 7
    | 8, 6 => 12
    | 8, 9 => 8
    | 9, 14 => 8
    | 10, 1 => 13
    | 10, 4 => 14
    | 10, 9 => 10
    | 11, 9 => 11
    | 11, 14 => 15
    | 11, 17 => 16
    | 12, 9 => 4
    | 12, 14 => 6
    | 13, 9 => 11
    | 13, 14 => 15
    | 14, 2 => 17
    | 14, 4 => 4
    | 15, 14 => 8
    | 15, 16 => 18
    | 16, 4 => 14
    | 16, 9 => 10
    | 17, 4 => 11
    | 18, 14 => 10
    | _, _ => 0
  final
    | 4, some 12 => true
    | 8, some 6 => true
    | 14, some 2 => true
    | 15, some 16 => true
    | _, _ => false

def cert5 : List Row :=
  [⟨⟨0, 0, 0, -1, false⟩, 1, 1⟩,
   ⟨⟨1, 0, 1, 1, false⟩, 1, 0⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 2, 2⟩,
   ⟨⟨1, 0, 1, 0, true⟩, 2, 0⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 3, 3⟩,
   ⟨⟨0, 0, 1, -1, true⟩, 4, 4⟩,
   ⟨⟨0, 1, 0, -1, true⟩, 5, 5⟩,
   ⟨⟨0, 1, 1, -1, true⟩, 4, 6⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 6, 7⟩,
   ⟨⟨0, 1, 0, -1, true⟩, 6, 8⟩,
   ⟨⟨0, 1, 1, -1, true⟩, 5, 9⟩,
   ⟨⟨0, 1, 0, -1, true⟩, 4, 10⟩,
   ⟨⟨0, 0, 1, -1, true⟩, 6, 11⟩,
   ⟨⟨0, 0, 1, -1, true⟩, 3, 12⟩,
   ⟨⟨0, 0, 1, -1, true⟩, 5, 13⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 4, 14⟩,
   ⟨⟨0, 1, 1, -1, true⟩, 6, 15⟩,
   ⟨⟨0, 1, 0, -1, true⟩, 3, 16⟩,
   ⟨⟨0, 0, 0, -1, true⟩, 5, 17⟩,
   ⟨⟨0, 1, 1, -1, true⟩, 3, 18⟩]

theorem check5 : checked m4 m5 cert5 = true := by decide +kernel
#print axioms check5

end DecimalFam5
