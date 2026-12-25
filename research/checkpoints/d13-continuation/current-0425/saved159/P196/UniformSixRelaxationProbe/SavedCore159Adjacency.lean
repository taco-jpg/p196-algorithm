import P196.UniformSixRelaxationProbe.StationaryTripleRankData
import P196.UniformSixRelaxationProbe.StationaryGraphSemantics

/-! Exact retained adjacency for the already saved 159-node core.
The dense rows transcribe immutable input
172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f,
SHA256 97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df.
Its original IDs equal the existing StationaryTripleRankData.coreIds.
No physical Entry or later retained-history closure is assumed. -/
namespace UniformSixRelaxationProbe.SavedCore159Adjacency

open StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original dense target indices, in their saved order. -/
def savedAdjacency : Array (List Nat) :=
  #[[41,42,43,48],
  [42,43,48],
  [41,42,43,48],
  [42,43,48],
  [44,45,46,49],
  [45,46,49],
  [44,45,46,49],
  [45,46,49],
  [51,53,54,55],
  [51,53,54,55,57],
  [51,53,54,55],
  [51,53,54,55,57],
  [56,58],
  [56,58,59],
  [47],
  [56,58],
  [56,58,59],
  [50],
  [52],
  [52],
  [41,42,43,48],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [44,45,46,49],
  [51,53,54,55],
  [51,53,54,55],
  [51,53,54,55],
  [51,53,54,55],
  [47],
  [47],
  [56,58],
  [56,58],
  [56,58],
  [56,58],
  [47],
  [47],
  [50],
  [50],
  [60,61],
  [66],
  [72,73],
  [68,69],
  [76,77],
  [81,82],
  [87,88],
  [85,86],
  [89,90],
  [91,92],
  [80],
  [64,65],
  [62,63],
  [67],
  [74,75],
  [70,71],
  [80],
  [78,79],
  [83,84],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [96,98,100,103],
  [106],
  [106],
  [95,99,102,105],
  [99,102,105],
  [95,99,102,105],
  [99,102,105],
  [97,101,104],
  [101,104],
  [97,101,104],
  [101,104],
  [107,108,109,110],
  [107,108,109,110],
  [107,108,109,110],
  [107,108,109,110],
  [96,98,100,103],
  [93,95,99,102,105],
  [95,99,102,105],
  [93,95,99,102,105],
  [95,99,102,105],
  [94,97,101,104],
  [97,101,104],
  [94,97,101,104],
  [97,101,104],
  [107,108,109],
  [107,108,109,110],
  [107,108,109],
  [107,108,109,110],
  [115,116],
  [120],
  [119],
  [120],
  [121,122],
  [121,122],
  [123,124],
  [127,128],
  [127,128],
  [129,130],
  [133,134],
  [133,134],
  [119],
  [111,112],
  [113,114],
  [117,118],
  [125,126],
  [131,132],
  [148,151,152,153],
  [148,151,152,153,157],
  [148,151,152,153],
  [148,151,152,153,157],
  [154,155,156],
  [154,155,156,158],
  [154,155,156],
  [154,155,156,158],
  [135,136,137,138,140,142,145,149],
  [150],
  [147],
  [147],
  [148,151,152,153],
  [148,151,152,153],
  [148,151,152,153],
  [148,151,152,153],
  [139,141,143],
  [141,143],
  [154,155,156],
  [154,155,156],
  [154,155,156],
  [154,155,156],
  [144,146],
  [146],
  [6,7],
  [10,11],
  [15,16],
  [20],
  [25,26],
  [23,24],
  [29,30],
  [27,28],
  [35,36],
  [37,38],
  [33,34],
  [39,40],
  [19],
  [0,1],
  [20],
  [2,3],
  [4,5],
  [8,9],
  [12,13],
  [14],
  [17],
  [18],
  [21,22],
  [31,32]]

/-- Complete computed successors restricted to the existing core IDs. -/
def computedDenseRow (i : Fin coreCount) : List Nat :=
  let out := successors (phaseOf (coreId i)) (vertexOf (coreId i))
  (List.range coreCount).filter (fun j => decide (coreIds.getD j 0 ∈ out))

def Adjacent (i j : Fin coreCount) : Prop :=
  j.val ∈ savedAdjacency.getD i.val []

instance (i j : Fin coreCount) : Decidable (Adjacent i j) := by
  unfold Adjacent
  infer_instance

private def RowCertificate (i : Fin coreCount) : Prop :=
  ValidNode (phaseOf (coreId i)) (vertexOf (coreId i)) ∧
  savedAdjacency.getD i.val [] = computedDenseRow i

private instance (i : Fin coreCount) : Decidable (RowCertificate i) := by
  unfold RowCertificate
  infer_instance

/-- A closed certificate for the frozen rows, not a new graph search. -/
private theorem row_certificates : ∀ i : Fin coreCount, RowCertificate i := by
  decide +kernel

theorem table_shape :
    savedAdjacency.size = coreCount ∧
    (savedAdjacency.toList.map List.length).foldl (fun a b => a+b) 0 = 421 := by
  decide +kernel

theorem core_valid (i : Fin coreCount) :
    ValidNode (phaseOf (coreId i)) (vertexOf (coreId i)) :=
  (row_certificates i).1

theorem saved_adjacency_exact (i : Fin coreCount) :
    savedAdjacency.getD i.val [] = computedDenseRow i :=
  (row_certificates i).2

theorem saved_index_bound (i : Fin coreCount) (j : Nat)
    (h : j ∈ savedAdjacency.getD i.val []) : j < coreCount := by
  rw [saved_adjacency_exact i] at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem saved_edge_iff_successor (i j : Fin coreCount) :
    Adjacent i j ↔
      coreId j ∈ successors (phaseOf (coreId i)) (vertexOf (coreId i)) := by
  change j.val ∈ savedAdjacency.getD i.val [] ↔ _
  rw [saved_adjacency_exact i]
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr j.isLt,by simpa using h⟩

theorem computed_edge_iff_saved (i j : Fin coreCount) :
    coreId j ∈ (computedRow (coreId i)).getD [] ↔ Adjacent i j := by
  have hr : computedRow (coreId i) =
      some (successors (phaseOf (coreId i)) (vertexOf (coreId i))) := by
    unfold computedRow
    exact if_pos (core_valid i)
  rw [hr]
  change coreId j ∈ successors (phaseOf (coreId i)) (vertexOf (coreId i)) ↔
    Adjacent i j
  exact (saved_edge_iff_successor i j).symm

theorem computed_edge_saved (i j : Fin coreCount) (out : List Nat)
    (hrow : computedRow (coreId i) = some out)
    (htarget : coreId j ∈ out) : Adjacent i j := by
  apply (computed_edge_iff_saved i j).mp
  rw [hrow]
  exact htarget

#print axioms table_shape
#print axioms core_valid
#print axioms saved_adjacency_exact
#print axioms saved_index_bound
#print axioms saved_edge_iff_successor
#print axioms computed_edge_iff_saved
#print axioms computed_edge_saved

end UniformSixRelaxationProbe.SavedCore159Adjacency
