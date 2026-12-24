import P196.Direct196Nongrowth.FivePrefixCarryCouplingControl
open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example :
  0 < 10013099434 ∧
  0 < 10013299434 ∧
  (List.range 3).map (orbit 10013099434) = [10013099434,53512130435,106915251970] ∧
  (List.range 3).map (orbit 10013299434) = [10013299434,53512530435,106916051970] ∧
  (Canonical (orbit 10013099434 0) (fun j : Nat => (orbit 10013099434 0 / 10 ^ j) % 10) 11 ∧
   Canonical (orbit 10013099434 1) (fun j : Nat => (orbit 10013099434 1 / 10 ^ j) % 10) 11 ∧
   Canonical (orbit 10013099434 2) (fun j : Nat => (orbit 10013099434 2 / 10 ^ j) % 10) 12 ∧
   Canonical (orbit 10013299434 0) (fun j : Nat => (orbit 10013299434 0 / 10 ^ j) % 10) 11 ∧
   Canonical (orbit 10013299434 1) (fun j : Nat => (orbit 10013299434 1 / 10 ^ j) % 10) 11 ∧
   Canonical (orbit 10013299434 2) (fun j : Nat => (orbit 10013299434 2 / 10 ^ j) % 10) 12) ∧
  (List.range 3).map (fun t =>
      (List.range 5).map (fun i =>
        columnSum (fun j : Nat => (orbit 10013099434 t / 10 ^ j) % 10) (if t < 2 then 11 else 12) i)) =
    [[5,3,4,10,12],[10,6,9,1,5],[1,7,15,10,6]] ∧
  (List.range 3).map (fun t =>
      (List.range 5).map (fun i =>
        columnSum (fun j : Nat => (orbit 10013299434 t / 10 ^ j) % 10) (if t < 2 then 11 else 12) i)) =
    [[5,3,4,10,12],[10,6,9,1,5],[1,7,15,10,6]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (fun j : Nat => (orbit 10013099434 t / 10 ^ j) % 10) 11) (11-i))) = [[0,0,0,1,1,0],[1,0,0,0,0,0]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (fun j : Nat => (orbit 10013299434 t / 10 ^ j) % 10) 11) (11-i))) = [[0,0,0,1,1,0],[1,0,0,0,0,1]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (fun j : Nat => (orbit 10013099434 t / 10 ^ j) % 10) 11) i)) = [[0,0,0,0,1,1],[0,1,0,0,0,0]] ∧
  (List.range 2).map (fun t =>
      (List.range 6).map (fun i =>
        carry (columnSum (fun j : Nat => (orbit 10013299434 t / 10 ^ j) % 10) 11) i)) = [[0,0,0,0,1,1],[0,1,0,0,0,0]] ∧
  [carry (columnSum (fun j : Nat => (orbit 10013099434 0 / 10 ^ j) % 10) 11) (11-5),
   carry (columnSum (fun j : Nat => (orbit 10013099434 1 / 10 ^ j) % 10) 11) (11-5)] = [0,0] ∧
  [carry (columnSum (fun j : Nat => (orbit 10013299434 0 / 10 ^ j) % 10) 11) (11-5),
   carry (columnSum (fun j : Nat => (orbit 10013299434 1 / 10 ^ j) % 10) 11) (11-5)] = [0,1] ∧
  carry (columnSum (fun j : Nat => (orbit 10013299434 0 / 10 ^ j) % 10) 11) (11-5) ≠
    carry (columnSum (fun j : Nat => (orbit 10013299434 1 / 10 ^ j) % 10) 11) (11-5) :=
  P196.Direct196Nongrowth.FivePrefixCarryCouplingControl.same_prefix_history_distinct_high_carries

#print axioms P196.Direct196Nongrowth.FivePrefixCarryCouplingControl.same_prefix_history_distinct_high_carries
