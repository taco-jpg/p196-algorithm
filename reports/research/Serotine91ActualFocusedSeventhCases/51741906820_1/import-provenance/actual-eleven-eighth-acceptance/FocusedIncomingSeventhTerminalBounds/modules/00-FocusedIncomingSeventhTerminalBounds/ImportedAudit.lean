import P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : List Nat) (zs : List (List Nat))
    (hp : (p,s,zs) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])] : List (List Nat × List Nat × List (List Nat))))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    (p = [1,7,15,10,9,8] ∧ columnSum d L 6 ≤ 3) ∨
    (p = [1,7,15,10,9,9] ∧ columnSum d L 6 ≤ 9) ∨
    (p = [1,7,15,11,4,5] ∧ 3 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 13) ∨
    (p = [1,7,15,11,4,6] ∧ 5 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 14) ∨
    (p = [1,7,15,11,4,7] ∧ 6 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 15) :=
  P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds.actual196_ten_bounds t d L hd hL p s zs hp hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : List Nat) (options : List (List Nat))
    (hp : (p,s,z,options) ∈ ([([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (List Nat × List Nat × List Nat × List (List Nat))))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    (p = [1,7,15,10,9,8] ∧ columnSum d L 6 ≤ 3) ∨
    (p = [1,7,15,10,9,9] ∧ columnSum d L 6 ≤ 9) ∨
    (p = [1,7,15,11,4,5] ∧ 3 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 13) ∨
    (p = [1,7,15,11,4,6] ∧ 5 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 14) ∨
    (p = [1,7,15,11,4,7] ∧ 6 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 15) :=
  P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds.actual196_eleven_bounds t d L hd hL p s z options hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds.actual196_ten_bounds
#print axioms P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds.actual196_eleven_bounds
