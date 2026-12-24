import P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness
open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example :
  0 < 10000991969 ∧
  step 10000991969 = 106920891970 ∧
  Canonical 10000991969 (fun i : Nat => (10000991969 / 10 ^ i) % 10) 11 ∧
  Canonical (step 10000991969) (fun i : Nat => (step 10000991969 / 10 ^ i) % 10) 12 ∧
  (List.range 11).map
      (fun i => columnSum (fun i : Nat => (10000991969 / 10 ^ i) % 10) 11 i) =
    [10,6,9,1,9,18,9,1,9,6,10] ∧
  carry (columnSum (fun i : Nat => (10000991969 / 10 ^ i) % 10) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (fun i : Nat => (step 10000991969 / 10 ^ i) % 10) 12 i) =
    [1,7,15,10,11,8,8,11,10,15,7,1] ∧
  columnSum (fun i : Nat => (step 10000991969 / 10 ^ i) % 10) 12 4 = 11 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth10

example :
  0 < 10000992969 ∧
  step 10000992969 = 106930892970 ∧
  Canonical 10000992969 (fun i : Nat => (10000992969 / 10 ^ i) % 10) 11 ∧
  Canonical (step 10000992969) (fun i : Nat => (step 10000992969 / 10 ^ i) % 10) 12 ∧
  (List.range 11).map
      (fun i => columnSum (fun i : Nat => (10000992969 / 10 ^ i) % 10) 11 i) =
    [10,6,9,2,9,18,9,2,9,6,10] ∧
  carry (columnSum (fun i : Nat => (10000992969 / 10 ^ i) % 10) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (fun i : Nat => (step 10000992969 / 10 ^ i) % 10) 12 i) =
    [1,7,15,11,12,8,8,12,11,15,7,1] ∧
  columnSum (fun i : Nat => (step 10000992969 / 10 ^ i) % 10) 12 4 = 12 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth11

example :
  0 < 10000995969 ∧
  step 10000995969 = 106960895970 ∧
  Canonical 10000995969 (fun i : Nat => (10000995969 / 10 ^ i) % 10) 11 ∧
  Canonical (step 10000995969) (fun i : Nat => (step 10000995969 / 10 ^ i) % 10) 12 ∧
  (List.range 11).map
      (fun i => columnSum (fun i : Nat => (10000995969 / 10 ^ i) % 10) 11 i) =
    [10,6,9,5,9,18,9,5,9,6,10] ∧
  carry (columnSum (fun i : Nat => (10000995969 / 10 ^ i) % 10) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (fun i : Nat => (step 10000995969 / 10 ^ i) % 10) 12 i) =
    [1,7,15,14,15,8,8,15,14,15,7,1] ∧
  columnSum (fun i : Nat => (step 10000995969 / 10 ^ i) % 10) 12 4 = 15 :=
  P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth14

#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth10
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth11
#print axioms P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness.sharpness_fourth14
