import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A fixed full F8/exit10 control with j=16, v=24 and target width48.
The earlier actual clocks are G/NG/NG; the target then has G/G/NG/NG/NG.
All nine pair words are literal, all eight joins are full-width, and every
canonical number and pair-word value is divisible by11. No occurrence in
the original196 orbit or incoming edge to the chosen seed is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightControl
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def qDigits : Nat → Nat
  | 0 => 2
  | 1 => 0
  | 2 => 0
  | 3 => 5
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 5
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 3
  | 24 => 5
  | 25 => 5
  | 26 => 7
  | 27 => 0
  | 28 => 1
  | 29 => 3
  | 30 => 1
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 4
  | 40 => 7
  | 41 => 4
  | 42 => 9
  | 43 => 9
  | 44 => 2
  | 45 => 5
  | 46 => 9
  | _ => 0

def qColumns : Nat → Nat
  | 0 => 11
  | 1 => 5
  | 2 => 2
  | 3 => 14
  | 4 => 9
  | 5 => 4
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 14
  | 16 => 1
  | 17 => 3
  | 18 => 1
  | 19 => 0
  | 20 => 7
  | 21 => 5
  | 22 => 5
  | 23 => 6
  | 24 => 5
  | 25 => 5
  | 26 => 7
  | 27 => 0
  | 28 => 1
  | 29 => 3
  | 30 => 1
  | 31 => 14
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 4
  | 40 => 7
  | 41 => 4
  | 42 => 9
  | 43 => 14
  | 44 => 2
  | 45 => 5
  | 46 => 11
  | _ => 0

def rDigits : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 2
  | 3 => 4
  | 4 => 0
  | 5 => 5
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 4
  | 16 => 2
  | 17 => 3
  | 18 => 1
  | 19 => 0
  | 20 => 7
  | 21 => 5
  | 22 => 5
  | 23 => 6
  | 24 => 5
  | 25 => 5
  | 26 => 7
  | 27 => 0
  | 28 => 1
  | 29 => 3
  | 30 => 1
  | 31 => 4
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 5
  | 40 => 7
  | 41 => 4
  | 42 => 9
  | 43 => 4
  | 44 => 3
  | 45 => 5
  | 46 => 1
  | 47 => 1
  | _ => 0

def rColumns : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 4
  | 5 => 14
  | 6 => 11
  | 7 => 11
  | 8 => 14
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 4
  | 16 => 6
  | 17 => 4
  | 18 => 4
  | 19 => 1
  | 20 => 7
  | 21 => 12
  | 22 => 10
  | 23 => 11
  | 24 => 11
  | 25 => 10
  | 26 => 12
  | 27 => 7
  | 28 => 1
  | 29 => 4
  | 30 => 4
  | 31 => 6
  | 32 => 4
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 14
  | 40 => 11
  | 41 => 11
  | 42 => 14
  | 43 => 4
  | 44 => 7
  | 45 => 7
  | 46 => 7
  | 47 => 2
  | _ => 0

def pDigits : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 4
  | 5 => 4
  | 6 => 2
  | 7 => 2
  | 8 => 5
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 5
  | 16 => 6
  | 17 => 4
  | 18 => 4
  | 19 => 1
  | 20 => 7
  | 21 => 2
  | 22 => 1
  | 23 => 2
  | 24 => 2
  | 25 => 1
  | 26 => 3
  | 27 => 8
  | 28 => 1
  | 29 => 4
  | 30 => 4
  | 31 => 6
  | 32 => 4
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 4
  | 40 => 2
  | 41 => 2
  | 42 => 5
  | 43 => 5
  | 44 => 7
  | 45 => 7
  | 46 => 7
  | 47 => 2
  | _ => 0

def pColumns : Nat → Nat
  | 0 => 4
  | 1 => 14
  | 2 => 14
  | 3 => 14
  | 4 => 9
  | 5 => 9
  | 6 => 4
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 12
  | 17 => 8
  | 18 => 8
  | 19 => 2
  | 20 => 15
  | 21 => 5
  | 22 => 2
  | 23 => 4
  | 24 => 4
  | 25 => 2
  | 26 => 5
  | 27 => 15
  | 28 => 2
  | 29 => 8
  | 30 => 8
  | 31 => 12
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 4
  | 41 => 4
  | 42 => 9
  | 43 => 9
  | 44 => 14
  | 45 => 14
  | 46 => 14
  | 47 => 4
  | _ => 0

def targetDigits : Nat → Nat
  | 0 => 4
  | 1 => 4
  | 2 => 5
  | 3 => 5
  | 4 => 0
  | 5 => 0
  | 6 => 5
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 2
  | 17 => 9
  | 18 => 8
  | 19 => 2
  | 20 => 5
  | 21 => 6
  | 22 => 2
  | 23 => 4
  | 24 => 4
  | 25 => 2
  | 26 => 5
  | 27 => 5
  | 28 => 3
  | 29 => 8
  | 30 => 8
  | 31 => 2
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 5
  | 41 => 4
  | 42 => 9
  | 43 => 9
  | 44 => 4
  | 45 => 5
  | 46 => 5
  | 47 => 5
  | _ => 0

def targetColumns : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 10
  | 3 => 9
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 4
  | 17 => 17
  | 18 => 16
  | 19 => 5
  | 20 => 10
  | 21 => 11
  | 22 => 4
  | 23 => 8
  | 24 => 8
  | 25 => 4
  | 26 => 11
  | 27 => 10
  | 28 => 5
  | 29 => 16
  | 30 => 17
  | 31 => 4
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 10
  | 46 => 9
  | 47 => 9
  | _ => 0

def growthDigits : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 5
  | 17 => 7
  | 18 => 7
  | 19 => 6
  | 20 => 0
  | 21 => 2
  | 22 => 5
  | 23 => 8
  | 24 => 8
  | 25 => 4
  | 26 => 1
  | 27 => 1
  | 28 => 6
  | 29 => 6
  | 30 => 8
  | 31 => 5
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 1
  | _ => 0

def growthColumns : Nat → Nat
  | 0 => 10
  | 1 => 9
  | 2 => 0
  | 3 => 0
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 14
  | 17 => 12
  | 18 => 15
  | 19 => 12
  | 20 => 6
  | 21 => 3
  | 22 => 6
  | 23 => 12
  | 24 => 16
  | 25 => 12
  | 26 => 6
  | 27 => 3
  | 28 => 6
  | 29 => 12
  | 30 => 15
  | 31 => 12
  | 32 => 14
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 0
  | 46 => 0
  | 47 => 9
  | 48 => 10
  | _ => 0

def eDigits : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 4
  | 17 => 3
  | 18 => 6
  | 19 => 3
  | 20 => 7
  | 21 => 3
  | 22 => 6
  | 23 => 2
  | 24 => 7
  | 25 => 3
  | 26 => 7
  | 27 => 3
  | 28 => 6
  | 29 => 2
  | 30 => 6
  | 31 => 3
  | 32 => 5
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 1
  | 46 => 0
  | 47 => 9
  | 48 => 0
  | 49 => 1
  | _ => 0

def eColumns : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 10
  | 3 => 0
  | 4 => 10
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 4
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 10
  | 25 => 10
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 8
  | 33 => 4
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 10
  | 46 => 0
  | 47 => 10
  | 48 => 0
  | 49 => 1
  | _ => 0

def hDigits : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 5
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 0
  | 25 => 1
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 9
  | 33 => 4
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 0
  | 46 => 1
  | 47 => 0
  | 48 => 1
  | 49 => 1
  | _ => 0

def hColumns : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 17
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 1
  | 25 => 1
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 17
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 0
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | _ => 0

def kDigits : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 7
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 2
  | 25 => 1
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 7
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 1
  | 46 => 2
  | 47 => 0
  | 48 => 1
  | 49 => 2
  | _ => 0

def kColumns : Nat → Nat
  | 0 => 4
  | 1 => 2
  | 2 => 0
  | 3 => 4
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 14
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 3
  | 25 => 3
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 14
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 1
  | 46 => 4
  | 47 => 0
  | 48 => 2
  | 49 => 4
  | _ => 0

def mDigits : Nat → Nat
  | 0 => 4
  | 1 => 2
  | 2 => 0
  | 3 => 4
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 4
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 4
  | 25 => 3
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 4
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 2
  | 46 => 4
  | 47 => 0
  | 48 => 2
  | 49 => 4
  | _ => 0

def mColumns : Nat → Nat
  | 0 => 8
  | 1 => 4
  | 2 => 0
  | 3 => 8
  | 4 => 3
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 7
  | 25 => 7
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 8
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 3
  | 46 => 8
  | 47 => 0
  | 48 => 4
  | 49 => 8
  | _ => 0

private theorem checked_q (i : Nat) (hi : i < 47) :
    qDigits i ≤ 9 ∧
    columnSum qDigits 47 i = qColumns i := by
  have ht : ((List.range 47).all fun i => decide (qDigits i ≤ 9 ∧
    columnSum qDigits 47 i = qColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_q

private theorem checked_r (i : Nat) (hi : i < 48) :
    rDigits i ≤ 9 ∧
    columnSum rDigits 48 i = rColumns i
    ∧ DecimalDigits.extended qColumns 47 i = rDigits i
    ∧ nextColumns qColumns 47 i = rColumns i := by
  have ht : ((List.range 48).all fun i => decide (rDigits i ≤ 9 ∧
    columnSum rDigits 48 i = rColumns i
    ∧ DecimalDigits.extended qColumns 47 i = rDigits i
    ∧ nextColumns qColumns 47 i = rColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_r

private theorem checked_p (i : Nat) (hi : i < 48) :
    pDigits i ≤ 9 ∧
    columnSum pDigits 48 i = pColumns i
    ∧ DecimalDigits.output rColumns i = pDigits i
    ∧ nextColumns rColumns 48 i = pColumns i := by
  have ht : ((List.range 48).all fun i => decide (pDigits i ≤ 9 ∧
    columnSum pDigits 48 i = pColumns i
    ∧ DecimalDigits.output rColumns i = pDigits i
    ∧ nextColumns rColumns 48 i = pColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_p

private theorem checked_target (i : Nat) (hi : i < 48) :
    targetDigits i ≤ 9 ∧
    columnSum targetDigits 48 i = targetColumns i
    ∧ DecimalDigits.output pColumns i = targetDigits i
    ∧ nextColumns pColumns 48 i = targetColumns i := by
  have ht : ((List.range 48).all fun i => decide (targetDigits i ≤ 9 ∧
    columnSum targetDigits 48 i = targetColumns i
    ∧ DecimalDigits.output pColumns i = targetDigits i
    ∧ nextColumns pColumns 48 i = targetColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_target

private theorem checked_growth (i : Nat) (hi : i < 49) :
    growthDigits i ≤ 9 ∧
    columnSum growthDigits 49 i = growthColumns i
    ∧ DecimalDigits.extended targetColumns 48 i = growthDigits i
    ∧ nextColumns targetColumns 48 i = growthColumns i := by
  have ht : ((List.range 49).all fun i => decide (growthDigits i ≤ 9 ∧
    columnSum growthDigits 49 i = growthColumns i
    ∧ DecimalDigits.extended targetColumns 48 i = growthDigits i
    ∧ nextColumns targetColumns 48 i = growthColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_growth

private theorem checked_e (i : Nat) (hi : i < 50) :
    eDigits i ≤ 9 ∧
    columnSum eDigits 50 i = eColumns i
    ∧ DecimalDigits.extended growthColumns 49 i = eDigits i
    ∧ nextColumns growthColumns 49 i = eColumns i := by
  have ht : ((List.range 50).all fun i => decide (eDigits i ≤ 9 ∧
    columnSum eDigits 50 i = eColumns i
    ∧ DecimalDigits.extended growthColumns 49 i = eDigits i
    ∧ nextColumns growthColumns 49 i = eColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_e

private theorem checked_h (i : Nat) (hi : i < 50) :
    hDigits i ≤ 9 ∧
    columnSum hDigits 50 i = hColumns i
    ∧ DecimalDigits.output eColumns i = hDigits i
    ∧ nextColumns eColumns 50 i = hColumns i := by
  have ht : ((List.range 50).all fun i => decide (hDigits i ≤ 9 ∧
    columnSum hDigits 50 i = hColumns i
    ∧ DecimalDigits.output eColumns i = hDigits i
    ∧ nextColumns eColumns 50 i = hColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_h

private theorem checked_k (i : Nat) (hi : i < 50) :
    kDigits i ≤ 9 ∧
    columnSum kDigits 50 i = kColumns i
    ∧ DecimalDigits.output hColumns i = kDigits i
    ∧ nextColumns hColumns 50 i = kColumns i := by
  have ht : ((List.range 50).all fun i => decide (kDigits i ≤ 9 ∧
    columnSum kDigits 50 i = kColumns i
    ∧ DecimalDigits.output hColumns i = kDigits i
    ∧ nextColumns hColumns 50 i = kColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_k

private theorem checked_m (i : Nat) (hi : i < 50) :
    mDigits i ≤ 9 ∧
    columnSum mDigits 50 i = mColumns i
    ∧ DecimalDigits.output kColumns i = mDigits i
    ∧ nextColumns kColumns 50 i = mColumns i := by
  have ht : ((List.range 50).all fun i => decide (mDigits i ≤ 9 ∧
    columnSum mDigits 50 i = mColumns i
    ∧ DecimalDigits.output kColumns i = mDigits i
    ∧ nextColumns kColumns 50 i = mColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

#check checked_m

private theorem canonical_q :
    Canonical 95299474999999991310755300000005000000000005002 qDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_q i hi).1, by decide, by decide⟩

private theorem admissible_q : Admissible 47 qColumns := by
  exact NormalizationBridge.admissible_congr 47
    (columnSum qDigits 47) qColumns
    (NormalizationBridge.canonical_admissible 95299474999999991310755300000005000000000005002
      qDigits 47 canonical_q)
    (fun i hi => (checked_q i hi).2)

private theorem numeric_q :
    Lychrel196.step 95299474999999991310755300000005000000000005002 = 115349475000000041310755655701324999999947504261 := by
  have h := FoldedDecimal.step_eq_word_value 95299474999999991310755300000005000000000005002
    qDigits qColumns 47 canonical_q
    (fun i hi => (checked_q i hi).2)
  exact h.trans (by decide)

private theorem canonical_r :
    Canonical 115349475000000041310755655701324999999947504261 rDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_r i hi).1, by decide, by decide⟩

private theorem admissible_r : Admissible 48 rColumns := by
  exact NormalizationBridge.admissible_congr 48
    (columnSum rDigits 48) rColumns
    (NormalizationBridge.canonical_admissible 115349475000000041310755655701324999999947504261
      rDigits 48 canonical_r)
    (fun i hi => (checked_r i hi).2.1)

private theorem numeric_r :
    Lychrel196.step 115349475000000041310755655701324999999947504261 = 277755224999999464418312212714465000000522447772 := by
  have h := FoldedDecimal.step_eq_word_value 115349475000000041310755655701324999999947504261
    rDigits rColumns 48 canonical_r
    (fun i hi => (checked_r i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_p :
    Canonical 277755224999999464418312212714465000000522447772 pDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_p i hi).1, by decide, by decide⟩

private theorem admissible_p : Admissible 48 pColumns := by
  exact NormalizationBridge.admissible_congr 48
    (columnSum pDigits 48) pColumns
    (NormalizationBridge.canonical_admissible 277755224999999464418312212714465000000522447772
      pDigits 48 canonical_p)
    (fun i hi => (checked_p i hi).2.1)

private theorem numeric_p :
    Lychrel196.step 277755224999999464418312212714465000000522447772 = 555499450000000028835524426528929999999945005544 := by
  have h := FoldedDecimal.step_eq_word_value 277755224999999464418312212714465000000522447772
    pDigits pColumns 48 canonical_p
    (fun i hi => (checked_p i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_target :
    Canonical 555499450000000028835524426528929999999945005544 targetDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_target i hi).1, by decide, by decide⟩

private theorem admissible_target : Admissible 48 targetColumns := by
  exact NormalizationBridge.admissible_congr 48
    (columnSum targetDigits 48) targetColumns
    (NormalizationBridge.canonical_admissible 555499450000000028835524426528929999999945005544
      targetDigits 48 canonical_target)
    (fun i hi => (checked_target i hi).2.1)

private theorem numeric_target :
    Lychrel196.step 555499450000000028835524426528929999999945005544 = 1000999999999999958661148852067750000000000000099 := by
  have h := FoldedDecimal.step_eq_word_value 555499450000000028835524426528929999999945005544
    targetDigits targetColumns 48 canonical_target
    (fun i hi => (checked_target i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_growth :
    Canonical 1000999999999999958661148852067750000000000000099 growthDigits 49 := by
  exact ⟨by decide, fun i hi => (checked_growth i hi).1, by decide, by decide⟩

private theorem admissible_growth : Admissible 49 growthColumns := by
  exact NormalizationBridge.admissible_congr 49
    (columnSum growthDigits 49) growthColumns
    (NormalizationBridge.canonical_admissible 1000999999999999958661148852067750000000000000099
      growthDigits 49 canonical_growth)
    (fun i hi => (checked_growth i hi).2.1)

private theorem numeric_growth :
    Lychrel196.step 1000999999999999958661148852067750000000000000099 = 10901000000000000536263737263736349999999999990100 := by
  have h := FoldedDecimal.step_eq_word_value 1000999999999999958661148852067750000000000000099
    growthDigits growthColumns 49 canonical_growth
    (fun i hi => (checked_growth i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_e :
    Canonical 10901000000000000536263737263736349999999999990100 eDigits 50 := by
  exact ⟨by decide, fun i hi => (checked_e i hi).1, by decide, by decide⟩

private theorem admissible_e : Admissible 50 eColumns := by
  exact NormalizationBridge.admissible_congr 50
    (columnSum eDigits 50) eColumns
    (NormalizationBridge.canonical_admissible 10901000000000000536263737263736349999999999990100
      eDigits 50 canonical_e)
    (fun i hi => (checked_e i hi).2.1)

private theorem numeric_e :
    Lychrel196.step 10901000000000000536263737263736349999999999990100 = 11010999999999994900000010999999850000000000001001 := by
  have h := FoldedDecimal.step_eq_word_value 10901000000000000536263737263736349999999999990100
    eDigits eColumns 50 canonical_e
    (fun i hi => (checked_e i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_h :
    Canonical 11010999999999994900000010999999850000000000001001 hDigits 50 := by
  exact ⟨by decide, fun i hi => (checked_h i hi).1, by decide, by decide⟩

private theorem admissible_h : Admissible 50 hColumns := by
  exact NormalizationBridge.admissible_congr 50
    (columnSum hDigits 50) hColumns
    (NormalizationBridge.canonical_admissible 11010999999999994900000010999999850000000000001001
      hDigits 50 canonical_h)
    (fun i hi => (checked_h i hi).2.1)

private theorem numeric_h :
    Lychrel196.step 11010999999999994900000010999999850000000000001001 = 21021000000000000799999912000000799999999999902012 := by
  have h := FoldedDecimal.step_eq_word_value 11010999999999994900000010999999850000000000001001
    hDigits hColumns 50 canonical_h
    (fun i hi => (checked_h i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_k :
    Canonical 21021000000000000799999912000000799999999999902012 kDigits 50 := by
  exact ⟨by decide, fun i hi => (checked_k i hi).1, by decide, by decide⟩

private theorem admissible_k : Admissible 50 kColumns := by
  exact NormalizationBridge.admissible_congr 50
    (columnSum kDigits 50) kColumns
    (NormalizationBridge.canonical_admissible 21021000000000000799999912000000799999999999902012
      kDigits 50 canonical_k)
    (fun i hi => (checked_k i hi).2.1)

private theorem numeric_k :
    Lychrel196.step 21021000000000000799999912000000799999999999902012 = 42042000000000000499999934000000499999999999914024 := by
  have h := FoldedDecimal.step_eq_word_value 21021000000000000799999912000000799999999999902012
    kDigits kColumns 50 canonical_k
    (fun i hi => (checked_k i hi).2.1)
  exact h.trans (by decide)

private theorem canonical_m :
    Canonical 42042000000000000499999934000000499999999999914024 mDigits 50 := by
  exact ⟨by decide, fun i hi => (checked_m i hi).1, by decide, by decide⟩

private theorem admissible_m : Admissible 50 mColumns := by
  exact NormalizationBridge.admissible_congr 50
    (columnSum mDigits 50) mColumns
    (NormalizationBridge.canonical_admissible 42042000000000000499999934000000499999999999914024
      mDigits 50 canonical_m)
    (fun i hi => (checked_m i hi).2.1)

private theorem checked_target_nines (i : Nat) (hi0 : 3 ≤ i) (hi : i < 16) :
    targetColumns i = 9 := by
  have ht : ((List.range 16).all fun i => decide (3 ≤ i → targetColumns i = 9)) = true := by decide
  exact (of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))) hi0

private theorem checked_exit_nines (i : Nat) (hi0 : 18 ≤ i) (hi : i < 24) :
    eColumns i = 9 := by
  have ht : ((List.range 24).all fun i => decide (18 ≤ i → eColumns i = 9)) = true := by decide
  exact (of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))) hi0

private theorem checked_final_low (i : Nat) (hi : i < 50) :
    mColumns i ≤ 9 := by
  have ht : ((List.range 50).all fun i => decide (mColumns i ≤ 9)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

def outputDigits : Nat → Nat
  | 0 => 8
  | 1 => 4
  | 2 => 0
  | 3 => 8
  | 4 => 3
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 9
  | 24 => 7
  | 25 => 7
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 9
  | 31 => 9
  | 32 => 8
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 3
  | 46 => 8
  | 47 => 0
  | 48 => 4
  | 49 => 8
  | _ => 0

private theorem checked_output (i : Nat) (hi : i < 50) :
    outputDigits i ≤ 9 ∧ DecimalDigits.output mColumns i = outputDigits i := by
  have ht : ((List.range 50).all fun i => decide
    (outputDigits i ≤ 9 ∧ DecimalDigits.output mColumns i = outputDigits i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem canonical_output : Canonical 84083999999999999899999977999999899999999999938048 outputDigits 50 := by
  exact ⟨by decide, fun i hi => (checked_output i hi).1, by decide, by decide⟩

private theorem numeric_m : Lychrel196.step 42042000000000000499999934000000499999999999914024 = 84083999999999999899999977999999899999999999938048 := by
  have h := FoldedDecimal.step_eq_word_value 42042000000000000499999934000000499999999999914024
    mDigits mColumns 50 canonical_m
    (fun i hi => (checked_m i hi).2.1)
  exact h.trans (by decide)

/-- A complete fixed gap-eight physical history, including every finite join,
all original F8/exit10/final-low premises and the literal live-state inlet.
All ten canonical integers and all nine pair-word values are divisible by11.
This is an arbitrary canonical control; no original196 occurrence is asserted. -/
theorem physical_f8_exit10_gap_eight_control :
    0 < 95299474999999991310755300000005000000000005002 ∧
    Lychrel196.step 95299474999999991310755300000005000000000005002 = 115349475000000041310755655701324999999947504261 ∧
    Lychrel196.step 115349475000000041310755655701324999999947504261 = 277755224999999464418312212714465000000522447772 ∧
    Lychrel196.step 277755224999999464418312212714465000000522447772 = 555499450000000028835524426528929999999945005544 ∧
    Lychrel196.step 555499450000000028835524426528929999999945005544 = 1000999999999999958661148852067750000000000000099 ∧
    Lychrel196.step 1000999999999999958661148852067750000000000000099 = 10901000000000000536263737263736349999999999990100 ∧
    Lychrel196.step 10901000000000000536263737263736349999999999990100 = 11010999999999994900000010999999850000000000001001 ∧
    Lychrel196.step 11010999999999994900000010999999850000000000001001 = 21021000000000000799999912000000799999999999902012 ∧
    Lychrel196.step 21021000000000000799999912000000799999999999902012 = 42042000000000000499999934000000499999999999914024 ∧
    Lychrel196.step 42042000000000000499999934000000499999999999914024 = 84083999999999999899999977999999899999999999938048 ∧
    Canonical 95299474999999991310755300000005000000000005002 qDigits 47 ∧
    Canonical 115349475000000041310755655701324999999947504261 rDigits 48 ∧
    Canonical 277755224999999464418312212714465000000522447772 pDigits 48 ∧
    Canonical 555499450000000028835524426528929999999945005544 targetDigits 48 ∧
    Canonical 1000999999999999958661148852067750000000000000099 growthDigits 49 ∧
    Canonical 10901000000000000536263737263736349999999999990100 eDigits 50 ∧
    Canonical 11010999999999994900000010999999850000000000001001 hDigits 50 ∧
    Canonical 21021000000000000799999912000000799999999999902012 kDigits 50 ∧
    Canonical 42042000000000000499999934000000499999999999914024 mDigits 50 ∧
    Canonical 84083999999999999899999977999999899999999999938048 outputDigits 50 ∧
    (∀ i, i < 47 → columnSum qDigits 47 i = qColumns i) ∧
    (∀ i, i < 48 → columnSum rDigits 48 i = rColumns i) ∧
    (∀ i, i < 48 → columnSum pDigits 48 i = pColumns i) ∧
    (∀ i, i < 48 → columnSum targetDigits 48 i = targetColumns i) ∧
    (∀ i, i < 49 → columnSum growthDigits 49 i = growthColumns i) ∧
    (∀ i, i < 50 → columnSum eDigits 50 i = eColumns i) ∧
    (∀ i, i < 50 → columnSum hDigits 50 i = hColumns i) ∧
    (∀ i, i < 50 → columnSum kDigits 50 i = kColumns i) ∧
    (∀ i, i < 50 → columnSum mDigits 50 i = mColumns i) ∧
    Admissible 47 qColumns ∧
    Admissible 48 rColumns ∧
    Admissible 48 pColumns ∧
    Admissible 48 targetColumns ∧
    Admissible 49 growthColumns ∧
    Admissible 50 eColumns ∧
    Admissible 50 hColumns ∧
    Admissible 50 kColumns ∧
    Admissible 50 mColumns ∧
    DecimalDigits.carry qColumns 47 = 1 ∧
    DecimalDigits.carry rColumns 48 = 0 ∧
    DecimalDigits.carry pColumns 48 = 0 ∧
    DecimalDigits.carry targetColumns 48 = 1 ∧
    DecimalDigits.carry growthColumns 49 = 1 ∧
    DecimalDigits.carry eColumns 50 = 0 ∧
    DecimalDigits.carry hColumns 50 = 0 ∧
    DecimalDigits.carry kColumns 50 = 0 ∧
    nextWidth qColumns 47 = 48 ∧
    nextWidth rColumns 48 = 48 ∧
    nextWidth pColumns 48 = 48 ∧
    nextWidth targetColumns 48 = 49 ∧
    nextWidth growthColumns 49 = 50 ∧
    nextWidth eColumns 50 = 50 ∧
    nextWidth hColumns 50 = 50 ∧
    nextWidth kColumns 50 = 50 ∧
    (∀ i, i < 48 → DecimalDigits.extended qColumns 47 i = rDigits i) ∧
    (∀ i, i < 48 → nextColumns qColumns 47 i = rColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output rColumns i = pDigits i) ∧
    (∀ i, i < 48 → nextColumns rColumns 48 i = pColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output pColumns i = targetDigits i) ∧
    (∀ i, i < 48 → nextColumns pColumns 48 i = targetColumns i) ∧
    (∀ i, i < 49 → DecimalDigits.extended targetColumns 48 i = growthDigits i) ∧
    (∀ i, i < 49 → nextColumns targetColumns 48 i = growthColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.extended growthColumns 49 i = eDigits i) ∧
    (∀ i, i < 50 → nextColumns growthColumns 49 i = eColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output eColumns i = hDigits i) ∧
    (∀ i, i < 50 → nextColumns eColumns 50 i = hColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output hColumns i = kDigits i) ∧
    (∀ i, i < 50 → nextColumns hColumns 50 i = kColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output kColumns i = mDigits i) ∧
    (∀ i, i < 50 → nextColumns kColumns 50 i = mColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output mColumns i = outputDigits i) ∧
    (rColumns 0 = 2 ∧ rColumns 1 = 7 ∧ rColumns 2 = 7 ∧ rColumns 3 = 7 ∧
      DecimalDigits.carry rColumns 1 = 0 ∧ DecimalDigits.carry rColumns 2 = 0 ∧
      DecimalDigits.carry rColumns 3 = 0 ∧ DecimalDigits.carry rColumns 4 = 0 ∧
      DecimalDigits.carry rColumns 47 = 0 ∧ DecimalDigits.carry rColumns 46 = 0 ∧
      DecimalDigits.carry rColumns 45 = 0 ∧ DecimalDigits.carry rColumns 44 = 0) ∧
    (DecimalDigits.carry pColumns 4 = 1 ∧ DecimalDigits.carry pColumns 44 = 0) ∧
    (qColumns 3 = 14 ∧ qColumns 4 = 9 ∧ rColumns 4 = 4 ∧ pColumns 4 = 9 ∧
      DecimalDigits.carry qColumns 4 = 1 ∧ DecimalDigits.carry qColumns 5 = 1 ∧
      DecimalDigits.carry qColumns 44 = 1 ∧ DecimalDigits.carry qColumns 43 = 0 ∧
      DecimalDigits.carry qColumns 42 = 0 ∧ DecimalDigits.carry rColumns 5 = 0 ∧
      DecimalDigits.carry rColumns 43 = 1 ∧ DecimalDigits.carry pColumns 5 = 1 ∧
      DecimalDigits.carry pColumns 43 = 0) ∧
    ((6 : Nat) ≤ 16 ∧ (16 : Nat) < 48-4 ∧ (24 : Nat) = 16+8 ∧ (48 : Nat) = 2*24) ∧
    (targetColumns 0 = 9 ∧ targetColumns 1 = 9 ∧ targetColumns 2 = 10) ∧
    (∀ i, 3 ≤ i → i < 16 → targetColumns i = 9) ∧
    targetColumns 16 = 4 ∧
    (targetColumns 17 = 17 ∧ targetColumns 18 = 16 ∧ targetColumns 19 = 5 ∧
      targetColumns 20 = 10 ∧ targetColumns 21 = 11 ∧ targetColumns 22 = 4 ∧
      targetColumns 23 = 8 ∧ targetColumns 24 = 8) ∧
    (DecimalDigits.carry targetColumns 18 = 1 ∧ DecimalDigits.carry targetColumns 19 = 1 ∧
      DecimalDigits.carry targetColumns 30 = 1 ∧ growthColumns 17 = 12 ∧ growthColumns 18 = 15 ∧
      DecimalDigits.carry growthColumns 19 = 1 ∧ DecimalDigits.carry growthColumns 31 = 1) ∧
    eColumns 17 = 8 ∧
    eColumns 18 = 9 ∧
    (∀ i, 18 ≤ i → i < 24 → eColumns i = 9) ∧
    eColumns 24 = 10 ∧
    (growthColumns 24 = 16 ∧ hColumns 24 = 1 ∧ kColumns 24 = 3 ∧ mColumns 24 = 7 ∧
      DecimalDigits.carry hColumns 26 = 0 ∧ DecimalDigits.carry targetColumns 24 = 0 ∧
      DecimalDigits.carry targetColumns 25 = 0) ∧
    (∀ i, i < 50 → mColumns i ≤ 9) ∧
    (qColumns 15 = 14 ∧ DecimalDigits.carry qColumns 16 = 1 ∧
      DecimalDigits.carry qColumns 31 = 0 ∧ DecimalDigits.carry rColumns 16 = 0 ∧
      DecimalDigits.carry rColumns 32 = 0 ∧ DecimalDigits.carry pColumns 16 = 0 ∧
      DecimalDigits.carry pColumns 32 = 1) ∧
    11 ∣ 95299474999999991310755300000005000000000005002 ∧
    11 ∣ 115349475000000041310755655701324999999947504261 ∧
    11 ∣ 277755224999999464418312212714465000000522447772 ∧
    11 ∣ 555499450000000028835524426528929999999945005544 ∧
    11 ∣ 1000999999999999958661148852067750000000000000099 ∧
    11 ∣ 10901000000000000536263737263736349999999999990100 ∧
    11 ∣ 11010999999999994900000010999999850000000000001001 ∧
    11 ∣ 21021000000000000799999912000000799999999999902012 ∧
    11 ∣ 42042000000000000499999934000000499999999999914024 ∧
    11 ∣ 84083999999999999899999977999999899999999999938048 ∧
    11 ∣ value qColumns 47 ∧
    11 ∣ value rColumns 48 ∧
    11 ∣ value pColumns 48 ∧
    11 ∣ value targetColumns 48 ∧
    11 ∣ value growthColumns 49 ∧
    11 ∣ value eColumns 50 ∧
    11 ∣ value hColumns 50 ∧
    11 ∣ value kColumns 50 ∧
    11 ∣ value mColumns 50 ∧
    95299474999999991310755300000005000000000005002 % 9 = 5 ∧
    115349475000000041310755655701324999999947504261 % 9 = 1 ∧
    277755224999999464418312212714465000000522447772 % 9 = 2 ∧
    555499450000000028835524426528929999999945005544 % 9 = 4 ∧
    1000999999999999958661148852067750000000000000099 % 9 = 8 ∧
    10901000000000000536263737263736349999999999990100 % 9 = 7 ∧
    11010999999999994900000010999999850000000000001001 % 9 = 5 ∧
    21021000000000000799999912000000799999999999902012 % 9 = 1 ∧
    42042000000000000499999934000000499999999999914024 % 9 = 2 ∧
    84083999999999999899999977999999899999999999938048 % 9 = 4 ∧
    value targetColumns 48 % 9 = 8 ∧
    value growthColumns 49 % 9 = 7 ∧
    ¬ 3 ∣ value targetColumns 48 := by
  exact ⟨by decide,
    numeric_q,
    numeric_r,
    numeric_p,
    numeric_target,
    numeric_growth,
    numeric_e,
    numeric_h,
    numeric_k,
    numeric_m,
    canonical_q,
    canonical_r,
    canonical_p,
    canonical_target,
    canonical_growth,
    canonical_e,
    canonical_h,
    canonical_k,
    canonical_m,
    canonical_output,
    fun i hi => (checked_q i hi).2,
    fun i hi => (checked_r i hi).2.1,
    fun i hi => (checked_p i hi).2.1,
    fun i hi => (checked_target i hi).2.1,
    fun i hi => (checked_growth i hi).2.1,
    fun i hi => (checked_e i hi).2.1,
    fun i hi => (checked_h i hi).2.1,
    fun i hi => (checked_k i hi).2.1,
    fun i hi => (checked_m i hi).2.1,
    admissible_q,
    admissible_r,
    admissible_p,
    admissible_target,
    admissible_growth,
    admissible_e,
    admissible_h,
    admissible_k,
    admissible_m,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    fun i hi => (checked_r i hi).2.2.1,
    fun i hi => (checked_r i hi).2.2.2,
    fun i hi => (checked_p i hi).2.2.1,
    fun i hi => (checked_p i hi).2.2.2,
    fun i hi => (checked_target i hi).2.2.1,
    fun i hi => (checked_target i hi).2.2.2,
    fun i hi => (checked_growth i hi).2.2.1,
    fun i hi => (checked_growth i hi).2.2.2,
    fun i hi => (checked_e i hi).2.2.1,
    fun i hi => (checked_e i hi).2.2.2,
    fun i hi => (checked_h i hi).2.2.1,
    fun i hi => (checked_h i hi).2.2.2,
    fun i hi => (checked_k i hi).2.2.1,
    fun i hi => (checked_k i hi).2.2.2,
    fun i hi => (checked_m i hi).2.2.1,
    fun i hi => (checked_m i hi).2.2.2,
    fun i hi => (checked_output i hi).2,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    checked_target_nines,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    checked_exit_nines,
    by decide,
    by decide,
    checked_final_low,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide⟩

#print axioms physical_f8_exit10_gap_eight_control
end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightControl
