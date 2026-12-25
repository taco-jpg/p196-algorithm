import P196.Direct196Nongrowth.Future0001000SeventhBridge

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 7 ≤ W i) ∧
      (∀ i : Nat, i < 7 → columnSum (D 6) (W 6) i ≤ 9) :=
  P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_family n t d L hd hL hclock hpal

example
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit n (t + 7)))
    (p allowed : List Nat)
    (hcase : (p,allowed) ∈ ([([1,7,15,10,9,8],[3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,10,9,9],[0,1,4,6,8,9]),([1,7,15,11,4,5],[0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18]),([1,7,15,11,4,6],[2,3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,11,4,7],[0,1])] : List (List Nat × List Nat)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    columnSum d L 6 ∈ allowed :=
  P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_future_seventh_allowed n t d L hd hL hclock hpal p allowed hcase hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,4,7]) : False :=
  P196.Direct196Nongrowth.Future0001000SeventhBridge.actual196_0001000_no_eleven_seven t d L hd hL hclock hpal hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,10,9,8]) :
    columnSum d L 6 = 3 :=
  P196.Direct196Nongrowth.Future0001000SeventhBridge.actual196_0001000_ten_eight_seventh t d L hd hL hclock hpal hcurrent

example
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 8 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 8 ≤ W i) ∧
      (∀ i : Nat, i < 8 → columnSum (D 6) (W 6) i ≤ 9) :=
  P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_family_eight n t d L hd hL hclock hpal

#print axioms P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_family
#print axioms P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_future_seventh_allowed
#print axioms P196.Direct196Nongrowth.Future0001000SeventhBridge.actual196_0001000_no_eleven_seven
#print axioms P196.Direct196Nongrowth.Future0001000SeventhBridge.actual196_0001000_ten_eight_seventh
#print axioms P196.Direct196Nongrowth.Future0001000SeventhBridge.numeric_0001000_family_eight
