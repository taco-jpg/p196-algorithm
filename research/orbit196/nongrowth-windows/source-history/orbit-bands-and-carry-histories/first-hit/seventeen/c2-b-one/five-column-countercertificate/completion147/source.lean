import P196.Agent104P620Witness.PrefixInverse

/-!
A certificate of the already recorded local inverse-route barrier.
Every edge is a membership in the original prefixPredecessors relation.
The four paths contain38 edge occurrences, including the shared prefix
of the two reflection paths. Explicit original recurrence witnesses are
used; no new exhaustive predecessor computation is performed here.
The local cycle and the two symmetric five-entry terminal words are
not assertions of actual orbit196 occurrences or full-word realizability.
This source records a failed finite-prefix elimination route only.
-/
namespace Actual196C2BOneFiveColumnRouteCounterCertificate

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def retainedPath0 : List (List Nat) :=
  [[10,4,16,7,9],
   [5,2,8,3,14],
   [2,11,3,11,16],
   [1,5,11,15,7],
   [10,4,16,17,9],
   [5,2,8,8,9],
   [2,11,3,14,4],
   [1,5,11,16,11],
   [10,4,16,18,2],
   [5,2,8,9,1],
   [2,11,3,14,10]]

def retainedPath1 : List (List Nat) :=
  [[2,11,3,14,10],
   [1,5,11,16,14],
   [10,4,16,18,5],
   [5,2,8,9,2],
   [2,11,3,14,10]]

def retainedPath2 : List (List Nat) :=
  [[10,4,7,7,9],
   [9,14,11,14,4],
   [4,17,5,7,2],
   [2,8,12,13,0],
   [1,4,6,6,10],
   [10,12,12,12,16],
   [5,6,6,6,8],
   [14,1,14,10,16],
   [7,0,17,4,18],
   [3,10,8,2,9],
   [12,16,10,10,17],
   [6,8,5,5,8],
   [15,2,12,2,15]]

def retainedPath3 : List (List Nat) :=
  [[10,4,7,7,9],
   [9,14,11,14,4],
   [4,17,5,7,2],
   [2,8,12,13,0],
   [1,4,6,6,10],
   [10,12,12,12,16],
   [5,6,6,6,8],
   [14,1,14,10,16],
   [7,0,17,4,18],
   [3,10,8,2,9],
   [12,16,10,10,17],
   [6,8,5,5,8],
   [15,11,12,11,15]]

def retainedEdges : List (List Nat × List Nat) :=
  [([10,4,16,7,9],[5,2,8,3,14]),
   ([5,2,8,3,14],[2,11,3,11,16]),
   ([2,11,3,11,16],[1,5,11,15,7]),
   ([1,5,11,15,7],[10,4,16,17,9]),
   ([10,4,16,17,9],[5,2,8,8,9]),
   ([5,2,8,8,9],[2,11,3,14,4]),
   ([2,11,3,14,4],[1,5,11,16,11]),
   ([1,5,11,16,11],[10,4,16,18,2]),
   ([10,4,16,18,2],[5,2,8,9,1]),
   ([5,2,8,9,1],[2,11,3,14,10]),
   ([2,11,3,14,10],[1,5,11,16,14]),
   ([1,5,11,16,14],[10,4,16,18,5]),
   ([10,4,16,18,5],[5,2,8,9,2]),
   ([5,2,8,9,2],[2,11,3,14,10]),
   ([10,4,7,7,9],[9,14,11,14,4]),
   ([9,14,11,14,4],[4,17,5,7,2]),
   ([4,17,5,7,2],[2,8,12,13,0]),
   ([2,8,12,13,0],[1,4,6,6,10]),
   ([1,4,6,6,10],[10,12,12,12,16]),
   ([10,12,12,12,16],[5,6,6,6,8]),
   ([5,6,6,6,8],[14,1,14,10,16]),
   ([14,1,14,10,16],[7,0,17,4,18]),
   ([7,0,17,4,18],[3,10,8,2,9]),
   ([3,10,8,2,9],[12,16,10,10,17]),
   ([12,16,10,10,17],[6,8,5,5,8]),
   ([6,8,5,5,8],[15,2,12,2,15]),
   ([10,4,7,7,9],[9,14,11,14,4]),
   ([9,14,11,14,4],[4,17,5,7,2]),
   ([4,17,5,7,2],[2,8,12,13,0]),
   ([2,8,12,13,0],[1,4,6,6,10]),
   ([1,4,6,6,10],[10,12,12,12,16]),
   ([10,12,12,12,16],[5,6,6,6,8]),
   ([5,6,6,6,8],[14,1,14,10,16]),
   ([14,1,14,10,16],[7,0,17,4,18]),
   ([7,0,17,4,18],[3,10,8,2,9]),
   ([3,10,8,2,9],[12,16,10,10,17]),
   ([12,16,10,10,17],[6,8,5,5,8]),
   ([6,8,5,5,8],[15,11,12,11,15])]

private theorem retained_edge_00 :
    [5,2,8,3,14] ∈ prefixPredecessors [10,4,16,7,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_01 :
    [2,11,3,11,16] ∈ prefixPredecessors [5,2,8,3,14] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_02 :
    [1,5,11,15,7] ∈ prefixPredecessors [2,11,3,11,16] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 1) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_03 :
    [10,4,16,17,9] ∈ prefixPredecessors [1,5,11,15,7] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 1) (a := 10) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_04 :
    [5,2,8,8,9] ∈ prefixPredecessors [10,4,16,17,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_05 :
    [2,11,3,14,4] ∈ prefixPredecessors [5,2,8,8,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_06 :
    [1,5,11,16,11] ∈ prefixPredecessors [2,11,3,14,4] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 1) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_07 :
    [10,4,16,18,2] ∈ prefixPredecessors [1,5,11,16,11] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 1) (a := 10) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_08 :
    [5,2,8,9,1] ∈ prefixPredecessors [10,4,16,18,2] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_09 :
    [2,11,3,14,10] ∈ prefixPredecessors [5,2,8,9,1] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_10 :
    [1,5,11,16,14] ∈ prefixPredecessors [2,11,3,14,10] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 1) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_11 :
    [10,4,16,18,5] ∈ prefixPredecessors [1,5,11,16,14] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 1) (a := 10) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_12 :
    [5,2,8,9,2] ∈ prefixPredecessors [10,4,16,18,5] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_13 :
    [2,11,3,14,10] ∈ prefixPredecessors [5,2,8,9,2] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_14 :
    [9,14,11,14,4] ∈ prefixPredecessors [10,4,7,7,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 10) (a := 9) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_15 :
    [4,17,5,7,2] ∈ prefixPredecessors [9,14,11,14,4] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 4) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_16 :
    [2,8,12,13,0] ∈ prefixPredecessors [4,17,5,7,2] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_17 :
    [1,4,6,6,10] ∈ prefixPredecessors [2,8,12,13,0] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 1) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_18 :
    [10,12,12,12,16] ∈ prefixPredecessors [1,4,6,6,10] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 1) (a := 10) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_19 :
    [5,6,6,6,8] ∈ prefixPredecessors [10,12,12,12,16] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_20 :
    [14,1,14,10,16] ∈ prefixPredecessors [5,6,6,6,8] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 5) (a := 14) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_21 :
    [7,0,17,4,18] ∈ prefixPredecessors [14,1,14,10,16] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 7) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_22 :
    [3,10,8,2,9] ∈ prefixPredecessors [7,0,17,4,18] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 3) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_23 :
    [12,16,10,10,17] ∈ prefixPredecessors [3,10,8,2,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 3) (a := 12) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_24 :
    [6,8,5,5,8] ∈ prefixPredecessors [12,16,10,10,17] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 6) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_25 :
    [15,2,12,2,15] ∈ prefixPredecessors [6,8,5,5,8] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 6) (a := 15) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_26 :
    [9,14,11,14,4] ∈ prefixPredecessors [10,4,7,7,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 10) (a := 9) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_27 :
    [4,17,5,7,2] ∈ prefixPredecessors [9,14,11,14,4] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 4) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_28 :
    [2,8,12,13,0] ∈ prefixPredecessors [4,17,5,7,2] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 2) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_29 :
    [1,4,6,6,10] ∈ prefixPredecessors [2,8,12,13,0] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 1) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_30 :
    [10,12,12,12,16] ∈ prefixPredecessors [1,4,6,6,10] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 1) (a := 10) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_31 :
    [5,6,6,6,8] ∈ prefixPredecessors [10,12,12,12,16] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 5) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_32 :
    [14,1,14,10,16] ∈ prefixPredecessors [5,6,6,6,8] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 5) (a := 14) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_33 :
    [7,0,17,4,18] ∈ prefixPredecessors [14,1,14,10,16] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 7) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_34 :
    [3,10,8,2,9] ∈ prefixPredecessors [7,0,17,4,18] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 3) (by decide)
  exact (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_35 :
    [12,16,10,10,17] ∈ prefixPredecessors [3,10,8,2,9] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 3) (a := 12) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

private theorem retained_edge_36 :
    [6,8,5,5,8] ∈ prefixPredecessors [12,16,10,10,17] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.noOverflow (a := 6) (by decide)
  exact (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _))))))

private theorem retained_edge_37 :
    [15,11,12,11,15] ∈ prefixPredecessors [6,8,5,5,8] := by
  apply longCompatible_mem_prefixPredecessors
  apply LongCompatible.overflow (v := 6) (a := 15) (by decide) (by decide) (by decide)
  exact (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (OverflowTail.nil ⟨0,by decide,by decide⟩)))))

theorem retained_edges_certificate :
    retainedEdges.length = 38 ∧
    (∀ e ∈ retainedEdges, e.2 ∈ prefixPredecessors e.1) := by
  constructor
  · rfl
  · intro e he
    simp only [retainedEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact retained_edge_00
    · exact retained_edge_01
    · exact retained_edge_02
    · exact retained_edge_03
    · exact retained_edge_04
    · exact retained_edge_05
    · exact retained_edge_06
    · exact retained_edge_07
    · exact retained_edge_08
    · exact retained_edge_09
    · exact retained_edge_10
    · exact retained_edge_11
    · exact retained_edge_12
    · exact retained_edge_13
    · exact retained_edge_14
    · exact retained_edge_15
    · exact retained_edge_16
    · exact retained_edge_17
    · exact retained_edge_18
    · exact retained_edge_19
    · exact retained_edge_20
    · exact retained_edge_21
    · exact retained_edge_22
    · exact retained_edge_23
    · exact retained_edge_24
    · exact retained_edge_25
    · exact retained_edge_26
    · exact retained_edge_27
    · exact retained_edge_28
    · exact retained_edge_29
    · exact retained_edge_30
    · exact retained_edge_31
    · exact retained_edge_32
    · exact retained_edge_33
    · exact retained_edge_34
    · exact retained_edge_35
    · exact retained_edge_36
    · exact retained_edge_37

theorem retained_local_cycle_closed :
    retainedPath1.getD 0 [] = retainedPath1.getD 4 [] := by
  rfl

theorem first_terminal_reflection :
    ([15,2,12,2,15] : List Nat).length = 5 ∧
    ([15,2,12,2,15] : List Nat).reverse = [15,2,12,2,15] ∧
    ([15,2,12,2,15] : List Nat).getD 2 0 = 12 ∧
    (([15,2,12,2,15] : List Nat).getD 2 0) % 2 = 0 := by
  decide

theorem second_terminal_reflection :
    ([15,11,12,11,15] : List Nat).length = 5 ∧
    ([15,11,12,11,15] : List Nat).reverse = [15,11,12,11,15] ∧
    ([15,11,12,11,15] : List Nat).getD 2 0 = 12 ∧
    (([15,11,12,11,15] : List Nat).getD 2 0) % 2 = 0 := by
  decide

#print axioms retained_edges_certificate
#print axioms retained_local_cycle_closed
#print axioms first_terminal_reflection
#print axioms second_terminal_reflection

end Actual196C2BOneFiveColumnRouteCounterCertificate
