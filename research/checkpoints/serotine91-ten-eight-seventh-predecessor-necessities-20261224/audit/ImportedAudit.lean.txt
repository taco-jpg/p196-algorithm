import P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example :
    ([([10,6,9,1,17,9],[1,7,15,10,9,8],3,[12]),
   ([9,16,11,9,7,2],[10,6,9,1,17,9],12,[9]),
   ([18,16,13,5,2,0],[9,16,11,9,7,2],9,[9,18]),
   ([18,16,13,5,11,9],[9,16,11,9,7,2],9,[18])] : List (List Nat × List Nat × Nat × List Nat)).all (fun row => (List.range 19).all (fun a =>
      decide (row.2.1 ++ [row.2.2.1] ∈
        walk [row.1 ++ [a]] [row.2.1] → a ∈ row.2.2.2))) = true :=
  P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.checked_rules

example
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 7 ≤ W) (hL : 7 ≤ L)
    (p q : List Nat) (v : Nat) (allowed : List Nat)
    (hcase : (p,q,v,allowed) ∈ ([([10,6,9,1,17,9],[1,7,15,10,9,8],3,[12]),
   ([9,16,11,9,7,2],[10,6,9,1,17,9],12,[9]),
   ([18,16,13,5,2,0],[9,16,11,9,7,2],9,[9,18]),
   ([18,16,13,5,11,9],[9,16,11,9,7,2],9,[18])] : List (List Nat × List Nat × Nat × List Nat)))
    (hp : [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = p)
    (hq : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = q)
    (hv : columnSum d L 6 = v) : columnSum e W 6 ∈ allowed :=
  P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.numeric_predecessor_seventh n e d W L he hd hW hL p q v allowed hcase hp hq hv

example
    (n : Nat) (j k d : Nat → Nat) (J K L : Nat)
    (hj : Canonical n j J) (hk : Canonical (step n) k K)
    (hd : Canonical (step (step n)) d L)
    (hJ : 12 ≤ J) (hK : 7 ≤ K) (hL : 7 ≤ L)
    (hwidth : L = J+2)
    (hpj : [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = [9,16,11,9,7,2])
    (hpk : [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = [10,6,9,1,17,9])
    (hpd : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) :
    14 ≤ J ∧ 16 ≤ L ∧ columnSum k K 6 = 12 ∧ columnSum j J 6 = 9 :=
  P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.numeric_three_row_width n j k d J K L hj hk hd hJ hK hL hwidth hpj hpk hpd hthree

#print axioms P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.checked_rules
#print axioms P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.numeric_predecessor_seventh
#print axioms P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities.numeric_three_row_width
