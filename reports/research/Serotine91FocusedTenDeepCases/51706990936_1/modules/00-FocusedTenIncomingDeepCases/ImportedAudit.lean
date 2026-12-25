import P196.Direct196Nongrowth.FocusedTenIncomingDeepCases

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (e f j k d : Nat → Nat) (E F J K L : Nat)
    (he : Canonical (orbit n (t-4)) e E)
    (hf : Canonical (orbit n (t-3)) f F)
    (hj : Canonical (orbit n (t-2)) j J)
    (hk : Canonical (orbit n (t-1)) k K)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (z : Word) (options : List Word),
      (p,s,z,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,12],[[18,16,13,5,2,9]])] : List (Word × Word × Word × List Word)) ∧ (
    6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  columnSum e E 0 = 9 ∧ columnSum f F 0 = 18 ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum e E) E = 0 ∧ carry (columnSum f F) F = 1 ∧
  carry (columnSum j J) J = 1 ∧ carry (columnSum k K) K = 1 ∧
  carry (columnSum e E) (E-1) = 0
  ) :=
  P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.numeric_after_twelve n t hn ht e f j k d E F J K L he hf hj hk hd hL p s zs hp hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit n (t-4)) e E ∧ Canonical (orbit n (t-3)) f F ∧
      Canonical (orbit n (t-2)) j J ∧ Canonical (orbit n (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,12],[[18,16,13,5,2,9]])] : List (Word × Word × Word × List Word)) ∧ (
    6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  columnSum e E 0 = 9 ∧ columnSum f F 0 = 18 ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum e E) E = 0 ∧ carry (columnSum f F) F = 1 ∧
  carry (columnSum j J) J = 1 ∧ carry (columnSum k K) K = 1 ∧
  carry (columnSum e E) (E-1) = 0
  ) :=
  P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.numeric_after_twelve_exists n t hn ht d L hd hL p s zs hp hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,12],[[18,16,13,5,2,9]])] : List (Word × Word × Word × List Word)) ∧ (
    6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  columnSum e E 0 = 9 ∧ columnSum f F 0 = 18 ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum e E) E = 0 ∧ carry (columnSum f F) F = 1 ∧
  carry (columnSum j J) J = 1 ∧ carry (columnSum k K) K = 1 ∧
  carry (columnSum e E) (E-1) = 0
  ) :=
  P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.actual196_history t d L hd hL p s zs hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.numeric_after_twelve
#print axioms P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.numeric_after_twelve_exists
#print axioms P196.Direct196Nongrowth.FocusedTenIncomingDeepCases.actual196_history
