import P196.Agent104P620Witness.PrefixInverse

/-! Incomplete research checkpoint:176 new complete inverse rows, excluding
five prior saved rows. No actual occurrence, global closure, or P196 claim.
Native verification pending. -/
namespace P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def newExploredRows : List (List Nat × List (List Nat)) :=
  [([10,6,1,1,0],[[5,3,0,10,9]]),
   ([10,6,1,10,0],[]),
   ([10,6,1,10,9],[[5,3,0,15,4],[5,3,0,15,9]]),
   ([10,6,10,1,0],[[5,3,5,0,10]]),
   ([10,6,10,10,0],[[5,3,5,5,0]]),
   ([10,6,10,10,9],[[5,3,5,5,4],[9,16,3,7,2],[9,16,3,7,11],[9,16,3,16,2],[9,16,3,16,11],[9,16,12,7,2],[9,16,12,7,11],[9,16,12,16,2],[9,16,12,16,11]]),
   ([10,15,1,1,0],[]),
   ([10,15,1,10,0],[[5,7,10,14,9]]),
   ([10,15,1,10,9],[[5,7,10,14,14]]),
   ([10,6,1,3,7],[[5,3,0,11,13]]),
   ([10,6,1,3,16],[[5,3,0,11,17]]),
   ([10,6,1,12,7],[[5,3,0,16,3]]),
   ([10,6,1,12,16],[[5,3,0,16,7]]),
   ([10,6,10,3,7],[[5,3,5,1,13],[9,16,3,0,7],[9,16,3,0,16],[9,16,12,0,7],[9,16,12,0,16],[9,16,12,9,16]]),
   ([10,6,10,3,16],[[5,3,5,1,18]]),
   ([10,6,10,12,7],[[5,3,5,6,3]]),
   ([10,6,10,12,16],[[5,3,5,6,8],[9,16,3,9,7],[9,16,3,18,7],[9,16,3,18,16],[9,16,12,18,7],[9,16,12,18,16]]),
   ([10,15,1,3,7],[[5,7,10,11,3]]),
   ([10,15,1,3,16],[[5,7,10,11,7]]),
   ([10,15,1,12,7],[[5,7,10,15,13]]),
   ([10,15,1,12,16],[[5,7,10,15,17]]),
   ([5,3,0,10,9],[[2,11,9,14,14]]),
   ([5,3,0,15,4],[[2,11,9,17,1]]),
   ([5,3,0,15,9],[[2,11,9,17,4],[2,11,9,17,9]]),
   ([9,16,3,7,2],[[4,18,1,3,11]]),
   ([9,16,3,7,11],[[4,18,1,3,15]]),
   ([9,16,3,16,2],[[4,18,1,8,1]]),
   ([9,16,3,16,11],[[4,18,1,8,5]]),
   ([9,16,12,7,2],[[4,18,5,13,10],[18,7,5,2,0],[18,7,5,11,0],[18,7,5,11,9],[18,7,14,2,0],[18,7,14,11,0],[18,7,14,11,9],[18,16,5,2,0],[18,16,5,11,0],[18,16,5,11,9],[18,16,14,2,0],[18,16,14,11,0],[18,16,14,11,9]]),
   ([9,16,12,7,11],[[4,18,5,13,15],[18,7,5,2,9],[18,7,5,2,18],[18,7,5,11,18],[18,7,14,2,9],[18,7,14,2,18],[18,7,14,11,18],[18,16,5,2,9],[18,16,5,2,18],[18,16,5,11,18],[18,16,14,2,9],[18,16,14,2,18],[18,16,14,11,18]]),
   ([9,16,12,16,2],[[4,18,5,18,0]]),
   ([9,16,12,16,11],[[4,18,5,18,5]]),
   ([5,7,10,14,9],[[2,13,14,16,14],[14,2,8,6,3],[14,2,8,6,12],[14,2,8,15,3],[14,2,8,15,12],[14,2,17,6,3],[14,2,17,6,12],[14,2,17,15,3],[14,2,17,15,12],[14,11,8,6,3],[14,11,8,6,12],[14,11,8,15,3],[14,11,8,15,12],[14,11,17,6,3],[14,11,17,6,12],[14,11,17,15,3],[14,11,17,15,12]]),
   ([5,7,10,14,14],[[2,13,14,16,16],[14,2,8,6,8],[14,2,8,6,17],[14,2,8,15,8],[14,2,8,15,17],[14,2,17,6,8],[14,2,17,6,17],[14,2,17,15,8],[14,2,17,15,17],[14,11,8,6,8],[14,11,8,6,17],[14,11,8,15,8],[14,11,8,15,17],[14,11,17,6,8],[14,11,17,6,17],[14,11,17,15,8],[14,11,17,15,17]]),
   ([5,3,0,11,13],[[2,11,9,15,6]]),
   ([5,3,0,11,17],[[2,11,9,15,8]]),
   ([5,3,0,16,3],[[2,11,9,17,11]]),
   ([5,3,0,16,7],[[2,11,9,17,13]]),
   ([9,16,3,0,7],[[4,18,1,0,3]]),
   ([9,16,3,0,16],[[4,18,1,0,8]]),
   ([9,16,12,0,7],[[4,18,5,10,3]]),
   ([9,16,12,0,16],[[4,18,5,10,7]]),
   ([9,16,12,9,16],[[4,18,5,9,18],[4,18,5,14,17]]),
   ([9,16,3,9,7],[[4,18,1,4,13]]),
   ([9,16,3,18,7],[[4,18,1,9,3]]),
   ([9,16,3,18,16],[[4,18,1,9,8]]),
   ([9,16,12,18,7],[]),
   ([9,16,12,18,16],[]),
   ([5,7,10,11,3],[[2,13,14,15,1],[14,2,8,3,0],[14,2,8,12,0],[14,2,8,12,9],[14,2,17,3,0],[14,2,17,12,0],[14,2,17,12,9],[14,11,8,3,0],[14,11,8,12,0],[14,11,8,12,9],[14,11,17,3,0],[14,11,17,12,0],[14,11,17,12,9]]),
   ([5,7,10,11,7],[[2,13,14,15,3],[14,2,8,3,4],[14,2,8,3,13],[14,2,8,12,4],[14,2,8,12,13],[14,2,17,3,4],[14,2,17,3,13],[14,2,17,12,4],[14,2,17,12,13],[14,11,8,3,4],[14,11,8,3,13],[14,11,8,12,4],[14,11,8,12,13],[14,11,17,3,4],[14,11,17,3,13],[14,11,17,12,4],[14,11,17,12,13]]),
   ([5,7,10,15,13],[[2,13,14,17,6],[14,2,8,7,6],[14,2,8,7,15],[14,2,8,16,6],[14,2,8,16,15],[14,2,17,7,6],[14,2,17,7,15],[14,2,17,16,6],[14,2,17,16,15],[14,11,8,7,6],[14,11,8,7,15],[14,11,8,16,6],[14,11,8,16,15],[14,11,17,7,6],[14,11,17,7,15],[14,11,17,16,6],[14,11,17,16,15]]),
   ([5,7,10,15,17],[[2,13,14,17,8],[14,2,8,7,9],[14,2,17,7,9],[14,11,8,7,9],[14,11,17,7,9]]),
   ([2,11,9,14,14],[[1,5,9,17,6],[1,5,14,16,16]]),
   ([2,11,9,17,1],[[1,5,9,18,10],[1,5,14,18,0]]),
   ([2,11,9,17,4],[[1,5,9,18,11],[1,5,14,18,1]]),
   ([2,11,9,17,9],[[1,5,9,18,14],[1,5,14,18,4],[1,5,14,18,9]]),
   ([4,18,1,3,11],[[2,9,0,11,15]]),
   ([4,18,1,3,15],[[2,9,0,11,17]]),
   ([4,18,1,8,1],[[2,9,0,14,0]]),
   ([4,18,1,8,5],[[2,9,0,14,2]]),
   ([4,18,5,13,10],[[2,9,2,16,14]]),
   ([18,7,5,2,0],[[9,3,12,10,9]]),
   ([18,7,5,11,0],[]),
   ([18,7,5,11,9],[[9,3,12,15,4],[9,3,12,15,9]]),
   ([18,7,14,2,0],[[9,3,17,0,10]]),
   ([18,7,14,11,0],[[9,3,17,5,0]]),
   ([18,7,14,11,9],[[9,3,17,5,4]]),
   ([18,16,5,2,0],[]),
   ([18,16,5,11,0],[[9,8,2,15,9]]),
   ([18,16,5,11,9],[[9,8,2,15,14]]),
   ([18,16,14,2,0],[[9,8,7,1,0]]),
   ([18,16,14,11,0],[[9,8,7,5,10]]),
   ([18,16,14,11,9],[[9,8,7,5,9],[9,8,7,5,14]]),
   ([4,18,5,13,15],[[2,9,2,16,17]]),
   ([18,7,5,2,9],[[9,3,12,10,14]]),
   ([18,7,5,2,18],[[9,3,12,10,18]]),
   ([18,7,5,11,18],[[9,3,12,15,8]]),
   ([18,7,14,2,9],[[9,3,17,0,9],[9,3,17,0,14]]),
   ([18,7,14,2,18],[]),
   ([18,7,14,11,18],[[9,3,17,5,9]]),
   ([18,16,5,2,9],[[9,8,2,11,4],[9,8,2,11,9]]),
   ([18,16,5,2,18],[[9,8,2,11,8]]),
   ([18,16,5,11,18],[[9,8,2,15,18]]),
   ([18,16,14,2,9],[[9,8,7,1,4]]),
   ([18,16,14,2,18],[[9,8,7,1,9]]),
   ([18,16,14,11,18],[]),
   ([4,18,5,18,0],[]),
   ([4,18,5,18,5],[]),
   ([2,13,14,16,14],[[1,6,17,7,17]]),
   ([14,2,8,6,3],[[7,1,4,3,1]]),
   ([14,2,8,6,12],[[7,1,4,3,6]]),
   ([14,2,8,15,3],[[7,1,4,7,11]]),
   ([14,2,8,15,12],[[7,1,4,7,16]]),
   ([14,2,17,6,3],[[7,1,8,13,1]]),
   ([14,2,17,6,12],[[7,1,8,13,5]]),
   ([14,2,17,15,3],[[7,1,8,17,11]]),
   ([14,2,17,15,12],[[7,1,8,17,15]]),
   ([14,11,8,6,3],[[7,5,14,2,11]]),
   ([14,11,8,6,12],[[7,5,14,2,16]]),
   ([14,11,8,15,3],[[7,5,14,7,1]]),
   ([14,11,8,15,12],[[7,5,14,7,6]]),
   ([14,11,17,6,3],[[7,5,18,12,11]]),
   ([14,11,17,6,12],[[7,5,18,12,15]]),
   ([14,11,17,15,3],[[7,5,18,17,1]]),
   ([14,11,17,15,12],[[7,5,18,17,5]]),
   ([2,13,14,16,16],[[1,6,17,7,18]]),
   ([14,2,8,6,8],[[7,1,4,3,4]]),
   ([14,2,8,6,17],[[7,1,4,3,8]]),
   ([14,2,8,15,8],[[7,1,4,7,14]]),
   ([14,2,8,15,17],[[7,1,4,7,18]]),
   ([14,2,17,6,8],[[7,1,8,13,3]]),
   ([14,2,17,6,17],[[7,1,8,13,8]]),
   ([14,2,17,15,8],[[7,1,8,17,13]]),
   ([14,2,17,15,17],[[7,1,8,17,18]]),
   ([14,11,8,6,8],[[7,5,14,2,14]]),
   ([14,11,8,6,17],[[7,5,14,2,18]]),
   ([14,11,8,15,8],[[7,5,14,7,4]]),
   ([14,11,8,15,17],[[7,5,14,7,8]]),
   ([14,11,17,6,8],[[7,5,18,12,13]]),
   ([14,11,17,6,17],[[7,5,18,12,18]]),
   ([14,11,17,15,8],[[7,5,18,17,3]]),
   ([14,11,17,15,17],[[7,5,18,17,8]]),
   ([2,11,9,15,6],[[1,5,9,17,12],[1,5,14,17,2]]),
   ([2,11,9,15,8],[[1,5,9,17,13],[1,5,14,17,3]]),
   ([2,11,9,17,11],[[1,5,9,18,15],[1,5,14,18,5]]),
   ([2,11,9,17,13],[[1,5,9,18,16],[1,5,14,18,6]]),
   ([4,18,1,0,3],[[2,9,0,10,1]]),
   ([4,18,1,0,8],[[2,9,0,10,3]]),
   ([4,18,5,10,3],[[2,9,2,15,1]]),
   ([4,18,5,10,7],[[2,9,2,15,3]]),
   ([4,18,5,9,18],[[2,9,2,14,18]]),
   ([4,18,5,14,17],[[2,9,2,17,8]]),
   ([4,18,1,4,13],[[2,9,0,12,6]]),
   ([4,18,1,9,3],[[2,9,0,9,11],[2,9,0,14,11]]),
   ([4,18,1,9,8],[[2,9,0,9,14],[2,9,0,14,13]]),
   ([2,13,14,15,1],[[1,6,17,7,0]]),
   ([14,2,8,3,0],[[7,1,4,1,10]]),
   ([14,2,8,12,0],[[7,1,4,6,0]]),
   ([14,2,8,12,9],[[7,1,4,6,4]]),
   ([14,2,17,3,0],[[7,1,8,11,9]]),
   ([14,2,17,12,0],[]),
   ([14,2,17,12,9],[[7,1,8,16,4],[7,1,8,16,9]]),
   ([14,11,8,3,0],[[7,5,14,1,0]]),
   ([14,11,8,12,0],[[7,5,14,5,10]]),
   ([14,11,8,12,9],[[7,5,14,5,9],[7,5,14,5,14]]),
   ([14,11,17,3,0],[]),
   ([14,11,17,12,0],[[7,5,18,15,9]]),
   ([14,11,17,12,9],[[7,5,18,15,14]]),
   ([2,13,14,15,3],[[1,6,17,7,1]]),
   ([14,2,8,3,4],[[7,1,4,1,12]]),
   ([14,2,8,3,13],[[7,1,4,1,16]]),
   ([14,2,8,12,4],[[7,1,4,6,2]]),
   ([14,2,8,12,13],[[7,1,4,6,6]]),
   ([14,2,17,3,4],[[7,1,8,11,11]]),
   ([14,2,17,3,13],[[7,1,8,11,16]]),
   ([14,2,17,12,4],[[7,1,8,16,1]]),
   ([14,2,17,12,13],[[7,1,8,16,6]]),
   ([14,11,8,3,4],[[7,5,14,1,2]]),
   ([14,11,8,3,13],[[7,5,14,1,6]]),
   ([14,11,8,12,4],[[7,5,14,5,12]]),
   ([14,11,8,12,13],[[7,5,14,5,16]]),
   ([14,11,17,3,4],[[7,5,18,11,1]]),
   ([14,11,17,3,13],[[7,5,18,11,6]]),
   ([14,11,17,12,4],[[7,5,18,15,11]]),
   ([14,11,17,12,13],[[7,5,18,15,16]]),
   ([2,13,14,17,6],[[1,6,17,8,3]]),
   ([14,2,8,7,6],[[7,1,4,3,13]]),
   ([14,2,8,7,15],[[7,1,4,3,17]]),
   ([14,2,8,16,6],[[7,1,4,8,3]]),
   ([14,2,8,16,15],[[7,1,4,8,7]]),
   ([14,2,17,7,6],[[7,1,8,13,12]]),
   ([14,2,17,7,15],[[7,1,8,13,17]]),
   ([14,2,17,16,6],[[7,1,8,18,2]]),
   ([14,2,17,16,15],[[7,1,8,18,7]]),
   ([14,11,8,7,6],[[7,5,14,3,3]]),
   ([14,11,8,7,15],[[7,5,14,3,7]])]

/- Each private row is checked separately to bound reduction memory. -/
private theorem checked_new_row_000 :
    prefixPredecessors [10,6,1,1,0]=[[5,3,0,10,9]] := by
  decide

private theorem checked_new_row_001 :
    prefixPredecessors [10,6,1,10,0]=[] := by
  decide

private theorem checked_new_row_002 :
    prefixPredecessors [10,6,1,10,9]=[[5,3,0,15,4],[5,3,0,15,9]] := by
  decide

private theorem checked_new_row_003 :
    prefixPredecessors [10,6,10,1,0]=[[5,3,5,0,10]] := by
  decide

private theorem checked_new_row_004 :
    prefixPredecessors [10,6,10,10,0]=[[5,3,5,5,0]] := by
  decide

private theorem checked_new_row_005 :
    prefixPredecessors [10,6,10,10,9]=[[5,3,5,5,4],[9,16,3,7,2],[9,16,3,7,11],[9,16,3,16,2],[9,16,3,16,11],[9,16,12,7,2],[9,16,12,7,11],[9,16,12,16,2],[9,16,12,16,11]] := by
  decide

private theorem checked_new_row_006 :
    prefixPredecessors [10,15,1,1,0]=[] := by
  decide

private theorem checked_new_row_007 :
    prefixPredecessors [10,15,1,10,0]=[[5,7,10,14,9]] := by
  decide

private theorem checked_new_row_008 :
    prefixPredecessors [10,15,1,10,9]=[[5,7,10,14,14]] := by
  decide

private theorem checked_new_row_009 :
    prefixPredecessors [10,6,1,3,7]=[[5,3,0,11,13]] := by
  decide

private theorem checked_new_row_010 :
    prefixPredecessors [10,6,1,3,16]=[[5,3,0,11,17]] := by
  decide

private theorem checked_new_row_011 :
    prefixPredecessors [10,6,1,12,7]=[[5,3,0,16,3]] := by
  decide

private theorem checked_new_row_012 :
    prefixPredecessors [10,6,1,12,16]=[[5,3,0,16,7]] := by
  decide

private theorem checked_new_row_013 :
    prefixPredecessors [10,6,10,3,7]=[[5,3,5,1,13],[9,16,3,0,7],[9,16,3,0,16],[9,16,12,0,7],[9,16,12,0,16],[9,16,12,9,16]] := by
  decide

private theorem checked_new_row_014 :
    prefixPredecessors [10,6,10,3,16]=[[5,3,5,1,18]] := by
  decide

private theorem checked_new_row_015 :
    prefixPredecessors [10,6,10,12,7]=[[5,3,5,6,3]] := by
  decide

private theorem checked_new_row_016 :
    prefixPredecessors [10,6,10,12,16]=[[5,3,5,6,8],[9,16,3,9,7],[9,16,3,18,7],[9,16,3,18,16],[9,16,12,18,7],[9,16,12,18,16]] := by
  decide

private theorem checked_new_row_017 :
    prefixPredecessors [10,15,1,3,7]=[[5,7,10,11,3]] := by
  decide

private theorem checked_new_row_018 :
    prefixPredecessors [10,15,1,3,16]=[[5,7,10,11,7]] := by
  decide

private theorem checked_new_row_019 :
    prefixPredecessors [10,15,1,12,7]=[[5,7,10,15,13]] := by
  decide

private theorem checked_new_row_020 :
    prefixPredecessors [10,15,1,12,16]=[[5,7,10,15,17]] := by
  decide

private theorem checked_new_row_021 :
    prefixPredecessors [5,3,0,10,9]=[[2,11,9,14,14]] := by
  decide

private theorem checked_new_row_022 :
    prefixPredecessors [5,3,0,15,4]=[[2,11,9,17,1]] := by
  decide

private theorem checked_new_row_023 :
    prefixPredecessors [5,3,0,15,9]=[[2,11,9,17,4],[2,11,9,17,9]] := by
  decide

private theorem checked_new_row_024 :
    prefixPredecessors [9,16,3,7,2]=[[4,18,1,3,11]] := by
  decide

private theorem checked_new_row_025 :
    prefixPredecessors [9,16,3,7,11]=[[4,18,1,3,15]] := by
  decide

private theorem checked_new_row_026 :
    prefixPredecessors [9,16,3,16,2]=[[4,18,1,8,1]] := by
  decide

private theorem checked_new_row_027 :
    prefixPredecessors [9,16,3,16,11]=[[4,18,1,8,5]] := by
  decide

private theorem checked_new_row_028 :
    prefixPredecessors [9,16,12,7,2]=[[4,18,5,13,10],[18,7,5,2,0],[18,7,5,11,0],[18,7,5,11,9],[18,7,14,2,0],[18,7,14,11,0],[18,7,14,11,9],[18,16,5,2,0],[18,16,5,11,0],[18,16,5,11,9],[18,16,14,2,0],[18,16,14,11,0],[18,16,14,11,9]] := by
  decide

private theorem checked_new_row_029 :
    prefixPredecessors [9,16,12,7,11]=[[4,18,5,13,15],[18,7,5,2,9],[18,7,5,2,18],[18,7,5,11,18],[18,7,14,2,9],[18,7,14,2,18],[18,7,14,11,18],[18,16,5,2,9],[18,16,5,2,18],[18,16,5,11,18],[18,16,14,2,9],[18,16,14,2,18],[18,16,14,11,18]] := by
  decide

private theorem checked_new_row_030 :
    prefixPredecessors [9,16,12,16,2]=[[4,18,5,18,0]] := by
  decide

private theorem checked_new_row_031 :
    prefixPredecessors [9,16,12,16,11]=[[4,18,5,18,5]] := by
  decide

private theorem checked_new_row_032 :
    prefixPredecessors [5,7,10,14,9]=[[2,13,14,16,14],[14,2,8,6,3],[14,2,8,6,12],[14,2,8,15,3],[14,2,8,15,12],[14,2,17,6,3],[14,2,17,6,12],[14,2,17,15,3],[14,2,17,15,12],[14,11,8,6,3],[14,11,8,6,12],[14,11,8,15,3],[14,11,8,15,12],[14,11,17,6,3],[14,11,17,6,12],[14,11,17,15,3],[14,11,17,15,12]] := by
  decide

private theorem checked_new_row_033 :
    prefixPredecessors [5,7,10,14,14]=[[2,13,14,16,16],[14,2,8,6,8],[14,2,8,6,17],[14,2,8,15,8],[14,2,8,15,17],[14,2,17,6,8],[14,2,17,6,17],[14,2,17,15,8],[14,2,17,15,17],[14,11,8,6,8],[14,11,8,6,17],[14,11,8,15,8],[14,11,8,15,17],[14,11,17,6,8],[14,11,17,6,17],[14,11,17,15,8],[14,11,17,15,17]] := by
  decide

private theorem checked_new_row_034 :
    prefixPredecessors [5,3,0,11,13]=[[2,11,9,15,6]] := by
  decide

private theorem checked_new_row_035 :
    prefixPredecessors [5,3,0,11,17]=[[2,11,9,15,8]] := by
  decide

private theorem checked_new_row_036 :
    prefixPredecessors [5,3,0,16,3]=[[2,11,9,17,11]] := by
  decide

private theorem checked_new_row_037 :
    prefixPredecessors [5,3,0,16,7]=[[2,11,9,17,13]] := by
  decide

private theorem checked_new_row_038 :
    prefixPredecessors [9,16,3,0,7]=[[4,18,1,0,3]] := by
  decide

private theorem checked_new_row_039 :
    prefixPredecessors [9,16,3,0,16]=[[4,18,1,0,8]] := by
  decide

private theorem checked_new_row_040 :
    prefixPredecessors [9,16,12,0,7]=[[4,18,5,10,3]] := by
  decide

private theorem checked_new_row_041 :
    prefixPredecessors [9,16,12,0,16]=[[4,18,5,10,7]] := by
  decide

private theorem checked_new_row_042 :
    prefixPredecessors [9,16,12,9,16]=[[4,18,5,9,18],[4,18,5,14,17]] := by
  decide

private theorem checked_new_row_043 :
    prefixPredecessors [9,16,3,9,7]=[[4,18,1,4,13]] := by
  decide

private theorem checked_new_row_044 :
    prefixPredecessors [9,16,3,18,7]=[[4,18,1,9,3]] := by
  decide

private theorem checked_new_row_045 :
    prefixPredecessors [9,16,3,18,16]=[[4,18,1,9,8]] := by
  decide

private theorem checked_new_row_046 :
    prefixPredecessors [9,16,12,18,7]=[] := by
  decide

private theorem checked_new_row_047 :
    prefixPredecessors [9,16,12,18,16]=[] := by
  decide

private theorem checked_new_row_048 :
    prefixPredecessors [5,7,10,11,3]=[[2,13,14,15,1],[14,2,8,3,0],[14,2,8,12,0],[14,2,8,12,9],[14,2,17,3,0],[14,2,17,12,0],[14,2,17,12,9],[14,11,8,3,0],[14,11,8,12,0],[14,11,8,12,9],[14,11,17,3,0],[14,11,17,12,0],[14,11,17,12,9]] := by
  decide

private theorem checked_new_row_049 :
    prefixPredecessors [5,7,10,11,7]=[[2,13,14,15,3],[14,2,8,3,4],[14,2,8,3,13],[14,2,8,12,4],[14,2,8,12,13],[14,2,17,3,4],[14,2,17,3,13],[14,2,17,12,4],[14,2,17,12,13],[14,11,8,3,4],[14,11,8,3,13],[14,11,8,12,4],[14,11,8,12,13],[14,11,17,3,4],[14,11,17,3,13],[14,11,17,12,4],[14,11,17,12,13]] := by
  decide

private theorem checked_new_row_050 :
    prefixPredecessors [5,7,10,15,13]=[[2,13,14,17,6],[14,2,8,7,6],[14,2,8,7,15],[14,2,8,16,6],[14,2,8,16,15],[14,2,17,7,6],[14,2,17,7,15],[14,2,17,16,6],[14,2,17,16,15],[14,11,8,7,6],[14,11,8,7,15],[14,11,8,16,6],[14,11,8,16,15],[14,11,17,7,6],[14,11,17,7,15],[14,11,17,16,6],[14,11,17,16,15]] := by
  decide

private theorem checked_new_row_051 :
    prefixPredecessors [5,7,10,15,17]=[[2,13,14,17,8],[14,2,8,7,9],[14,2,17,7,9],[14,11,8,7,9],[14,11,17,7,9]] := by
  decide

private theorem checked_new_row_052 :
    prefixPredecessors [2,11,9,14,14]=[[1,5,9,17,6],[1,5,14,16,16]] := by
  decide

private theorem checked_new_row_053 :
    prefixPredecessors [2,11,9,17,1]=[[1,5,9,18,10],[1,5,14,18,0]] := by
  decide

private theorem checked_new_row_054 :
    prefixPredecessors [2,11,9,17,4]=[[1,5,9,18,11],[1,5,14,18,1]] := by
  decide

private theorem checked_new_row_055 :
    prefixPredecessors [2,11,9,17,9]=[[1,5,9,18,14],[1,5,14,18,4],[1,5,14,18,9]] := by
  decide

private theorem checked_new_row_056 :
    prefixPredecessors [4,18,1,3,11]=[[2,9,0,11,15]] := by
  decide

private theorem checked_new_row_057 :
    prefixPredecessors [4,18,1,3,15]=[[2,9,0,11,17]] := by
  decide

private theorem checked_new_row_058 :
    prefixPredecessors [4,18,1,8,1]=[[2,9,0,14,0]] := by
  decide

private theorem checked_new_row_059 :
    prefixPredecessors [4,18,1,8,5]=[[2,9,0,14,2]] := by
  decide

private theorem checked_new_row_060 :
    prefixPredecessors [4,18,5,13,10]=[[2,9,2,16,14]] := by
  decide

private theorem checked_new_row_061 :
    prefixPredecessors [18,7,5,2,0]=[[9,3,12,10,9]] := by
  decide

private theorem checked_new_row_062 :
    prefixPredecessors [18,7,5,11,0]=[] := by
  decide

private theorem checked_new_row_063 :
    prefixPredecessors [18,7,5,11,9]=[[9,3,12,15,4],[9,3,12,15,9]] := by
  decide

private theorem checked_new_row_064 :
    prefixPredecessors [18,7,14,2,0]=[[9,3,17,0,10]] := by
  decide

private theorem checked_new_row_065 :
    prefixPredecessors [18,7,14,11,0]=[[9,3,17,5,0]] := by
  decide

private theorem checked_new_row_066 :
    prefixPredecessors [18,7,14,11,9]=[[9,3,17,5,4]] := by
  decide

private theorem checked_new_row_067 :
    prefixPredecessors [18,16,5,2,0]=[] := by
  decide

private theorem checked_new_row_068 :
    prefixPredecessors [18,16,5,11,0]=[[9,8,2,15,9]] := by
  decide

private theorem checked_new_row_069 :
    prefixPredecessors [18,16,5,11,9]=[[9,8,2,15,14]] := by
  decide

private theorem checked_new_row_070 :
    prefixPredecessors [18,16,14,2,0]=[[9,8,7,1,0]] := by
  decide

private theorem checked_new_row_071 :
    prefixPredecessors [18,16,14,11,0]=[[9,8,7,5,10]] := by
  decide

private theorem checked_new_row_072 :
    prefixPredecessors [18,16,14,11,9]=[[9,8,7,5,9],[9,8,7,5,14]] := by
  decide

private theorem checked_new_row_073 :
    prefixPredecessors [4,18,5,13,15]=[[2,9,2,16,17]] := by
  decide

private theorem checked_new_row_074 :
    prefixPredecessors [18,7,5,2,9]=[[9,3,12,10,14]] := by
  decide

private theorem checked_new_row_075 :
    prefixPredecessors [18,7,5,2,18]=[[9,3,12,10,18]] := by
  decide

private theorem checked_new_row_076 :
    prefixPredecessors [18,7,5,11,18]=[[9,3,12,15,8]] := by
  decide

private theorem checked_new_row_077 :
    prefixPredecessors [18,7,14,2,9]=[[9,3,17,0,9],[9,3,17,0,14]] := by
  decide

private theorem checked_new_row_078 :
    prefixPredecessors [18,7,14,2,18]=[] := by
  decide

private theorem checked_new_row_079 :
    prefixPredecessors [18,7,14,11,18]=[[9,3,17,5,9]] := by
  decide

private theorem checked_new_row_080 :
    prefixPredecessors [18,16,5,2,9]=[[9,8,2,11,4],[9,8,2,11,9]] := by
  decide

private theorem checked_new_row_081 :
    prefixPredecessors [18,16,5,2,18]=[[9,8,2,11,8]] := by
  decide

private theorem checked_new_row_082 :
    prefixPredecessors [18,16,5,11,18]=[[9,8,2,15,18]] := by
  decide

private theorem checked_new_row_083 :
    prefixPredecessors [18,16,14,2,9]=[[9,8,7,1,4]] := by
  decide

private theorem checked_new_row_084 :
    prefixPredecessors [18,16,14,2,18]=[[9,8,7,1,9]] := by
  decide

private theorem checked_new_row_085 :
    prefixPredecessors [18,16,14,11,18]=[] := by
  decide

private theorem checked_new_row_086 :
    prefixPredecessors [4,18,5,18,0]=[] := by
  decide

private theorem checked_new_row_087 :
    prefixPredecessors [4,18,5,18,5]=[] := by
  decide

private theorem checked_new_row_088 :
    prefixPredecessors [2,13,14,16,14]=[[1,6,17,7,17]] := by
  decide

private theorem checked_new_row_089 :
    prefixPredecessors [14,2,8,6,3]=[[7,1,4,3,1]] := by
  decide

private theorem checked_new_row_090 :
    prefixPredecessors [14,2,8,6,12]=[[7,1,4,3,6]] := by
  decide

private theorem checked_new_row_091 :
    prefixPredecessors [14,2,8,15,3]=[[7,1,4,7,11]] := by
  decide

private theorem checked_new_row_092 :
    prefixPredecessors [14,2,8,15,12]=[[7,1,4,7,16]] := by
  decide

private theorem checked_new_row_093 :
    prefixPredecessors [14,2,17,6,3]=[[7,1,8,13,1]] := by
  decide

private theorem checked_new_row_094 :
    prefixPredecessors [14,2,17,6,12]=[[7,1,8,13,5]] := by
  decide

private theorem checked_new_row_095 :
    prefixPredecessors [14,2,17,15,3]=[[7,1,8,17,11]] := by
  decide

private theorem checked_new_row_096 :
    prefixPredecessors [14,2,17,15,12]=[[7,1,8,17,15]] := by
  decide

private theorem checked_new_row_097 :
    prefixPredecessors [14,11,8,6,3]=[[7,5,14,2,11]] := by
  decide

private theorem checked_new_row_098 :
    prefixPredecessors [14,11,8,6,12]=[[7,5,14,2,16]] := by
  decide

private theorem checked_new_row_099 :
    prefixPredecessors [14,11,8,15,3]=[[7,5,14,7,1]] := by
  decide

private theorem checked_new_row_100 :
    prefixPredecessors [14,11,8,15,12]=[[7,5,14,7,6]] := by
  decide

private theorem checked_new_row_101 :
    prefixPredecessors [14,11,17,6,3]=[[7,5,18,12,11]] := by
  decide

private theorem checked_new_row_102 :
    prefixPredecessors [14,11,17,6,12]=[[7,5,18,12,15]] := by
  decide

private theorem checked_new_row_103 :
    prefixPredecessors [14,11,17,15,3]=[[7,5,18,17,1]] := by
  decide

private theorem checked_new_row_104 :
    prefixPredecessors [14,11,17,15,12]=[[7,5,18,17,5]] := by
  decide

private theorem checked_new_row_105 :
    prefixPredecessors [2,13,14,16,16]=[[1,6,17,7,18]] := by
  decide

private theorem checked_new_row_106 :
    prefixPredecessors [14,2,8,6,8]=[[7,1,4,3,4]] := by
  decide

private theorem checked_new_row_107 :
    prefixPredecessors [14,2,8,6,17]=[[7,1,4,3,8]] := by
  decide

private theorem checked_new_row_108 :
    prefixPredecessors [14,2,8,15,8]=[[7,1,4,7,14]] := by
  decide

private theorem checked_new_row_109 :
    prefixPredecessors [14,2,8,15,17]=[[7,1,4,7,18]] := by
  decide

private theorem checked_new_row_110 :
    prefixPredecessors [14,2,17,6,8]=[[7,1,8,13,3]] := by
  decide

private theorem checked_new_row_111 :
    prefixPredecessors [14,2,17,6,17]=[[7,1,8,13,8]] := by
  decide

private theorem checked_new_row_112 :
    prefixPredecessors [14,2,17,15,8]=[[7,1,8,17,13]] := by
  decide

private theorem checked_new_row_113 :
    prefixPredecessors [14,2,17,15,17]=[[7,1,8,17,18]] := by
  decide

private theorem checked_new_row_114 :
    prefixPredecessors [14,11,8,6,8]=[[7,5,14,2,14]] := by
  decide

private theorem checked_new_row_115 :
    prefixPredecessors [14,11,8,6,17]=[[7,5,14,2,18]] := by
  decide

private theorem checked_new_row_116 :
    prefixPredecessors [14,11,8,15,8]=[[7,5,14,7,4]] := by
  decide

private theorem checked_new_row_117 :
    prefixPredecessors [14,11,8,15,17]=[[7,5,14,7,8]] := by
  decide

private theorem checked_new_row_118 :
    prefixPredecessors [14,11,17,6,8]=[[7,5,18,12,13]] := by
  decide

private theorem checked_new_row_119 :
    prefixPredecessors [14,11,17,6,17]=[[7,5,18,12,18]] := by
  decide

private theorem checked_new_row_120 :
    prefixPredecessors [14,11,17,15,8]=[[7,5,18,17,3]] := by
  decide

private theorem checked_new_row_121 :
    prefixPredecessors [14,11,17,15,17]=[[7,5,18,17,8]] := by
  decide

private theorem checked_new_row_122 :
    prefixPredecessors [2,11,9,15,6]=[[1,5,9,17,12],[1,5,14,17,2]] := by
  decide

private theorem checked_new_row_123 :
    prefixPredecessors [2,11,9,15,8]=[[1,5,9,17,13],[1,5,14,17,3]] := by
  decide

private theorem checked_new_row_124 :
    prefixPredecessors [2,11,9,17,11]=[[1,5,9,18,15],[1,5,14,18,5]] := by
  decide

private theorem checked_new_row_125 :
    prefixPredecessors [2,11,9,17,13]=[[1,5,9,18,16],[1,5,14,18,6]] := by
  decide

private theorem checked_new_row_126 :
    prefixPredecessors [4,18,1,0,3]=[[2,9,0,10,1]] := by
  decide

private theorem checked_new_row_127 :
    prefixPredecessors [4,18,1,0,8]=[[2,9,0,10,3]] := by
  decide

private theorem checked_new_row_128 :
    prefixPredecessors [4,18,5,10,3]=[[2,9,2,15,1]] := by
  decide

private theorem checked_new_row_129 :
    prefixPredecessors [4,18,5,10,7]=[[2,9,2,15,3]] := by
  decide

private theorem checked_new_row_130 :
    prefixPredecessors [4,18,5,9,18]=[[2,9,2,14,18]] := by
  decide

private theorem checked_new_row_131 :
    prefixPredecessors [4,18,5,14,17]=[[2,9,2,17,8]] := by
  decide

private theorem checked_new_row_132 :
    prefixPredecessors [4,18,1,4,13]=[[2,9,0,12,6]] := by
  decide

private theorem checked_new_row_133 :
    prefixPredecessors [4,18,1,9,3]=[[2,9,0,9,11],[2,9,0,14,11]] := by
  decide

private theorem checked_new_row_134 :
    prefixPredecessors [4,18,1,9,8]=[[2,9,0,9,14],[2,9,0,14,13]] := by
  decide

private theorem checked_new_row_135 :
    prefixPredecessors [2,13,14,15,1]=[[1,6,17,7,0]] := by
  decide

private theorem checked_new_row_136 :
    prefixPredecessors [14,2,8,3,0]=[[7,1,4,1,10]] := by
  decide

private theorem checked_new_row_137 :
    prefixPredecessors [14,2,8,12,0]=[[7,1,4,6,0]] := by
  decide

private theorem checked_new_row_138 :
    prefixPredecessors [14,2,8,12,9]=[[7,1,4,6,4]] := by
  decide

private theorem checked_new_row_139 :
    prefixPredecessors [14,2,17,3,0]=[[7,1,8,11,9]] := by
  decide

private theorem checked_new_row_140 :
    prefixPredecessors [14,2,17,12,0]=[] := by
  decide

private theorem checked_new_row_141 :
    prefixPredecessors [14,2,17,12,9]=[[7,1,8,16,4],[7,1,8,16,9]] := by
  decide

private theorem checked_new_row_142 :
    prefixPredecessors [14,11,8,3,0]=[[7,5,14,1,0]] := by
  decide

private theorem checked_new_row_143 :
    prefixPredecessors [14,11,8,12,0]=[[7,5,14,5,10]] := by
  decide

private theorem checked_new_row_144 :
    prefixPredecessors [14,11,8,12,9]=[[7,5,14,5,9],[7,5,14,5,14]] := by
  decide

private theorem checked_new_row_145 :
    prefixPredecessors [14,11,17,3,0]=[] := by
  decide

private theorem checked_new_row_146 :
    prefixPredecessors [14,11,17,12,0]=[[7,5,18,15,9]] := by
  decide

private theorem checked_new_row_147 :
    prefixPredecessors [14,11,17,12,9]=[[7,5,18,15,14]] := by
  decide

private theorem checked_new_row_148 :
    prefixPredecessors [2,13,14,15,3]=[[1,6,17,7,1]] := by
  decide

private theorem checked_new_row_149 :
    prefixPredecessors [14,2,8,3,4]=[[7,1,4,1,12]] := by
  decide

private theorem checked_new_row_150 :
    prefixPredecessors [14,2,8,3,13]=[[7,1,4,1,16]] := by
  decide

private theorem checked_new_row_151 :
    prefixPredecessors [14,2,8,12,4]=[[7,1,4,6,2]] := by
  decide

private theorem checked_new_row_152 :
    prefixPredecessors [14,2,8,12,13]=[[7,1,4,6,6]] := by
  decide

private theorem checked_new_row_153 :
    prefixPredecessors [14,2,17,3,4]=[[7,1,8,11,11]] := by
  decide

private theorem checked_new_row_154 :
    prefixPredecessors [14,2,17,3,13]=[[7,1,8,11,16]] := by
  decide

private theorem checked_new_row_155 :
    prefixPredecessors [14,2,17,12,4]=[[7,1,8,16,1]] := by
  decide

private theorem checked_new_row_156 :
    prefixPredecessors [14,2,17,12,13]=[[7,1,8,16,6]] := by
  decide

private theorem checked_new_row_157 :
    prefixPredecessors [14,11,8,3,4]=[[7,5,14,1,2]] := by
  decide

private theorem checked_new_row_158 :
    prefixPredecessors [14,11,8,3,13]=[[7,5,14,1,6]] := by
  decide

private theorem checked_new_row_159 :
    prefixPredecessors [14,11,8,12,4]=[[7,5,14,5,12]] := by
  decide

private theorem checked_new_row_160 :
    prefixPredecessors [14,11,8,12,13]=[[7,5,14,5,16]] := by
  decide

private theorem checked_new_row_161 :
    prefixPredecessors [14,11,17,3,4]=[[7,5,18,11,1]] := by
  decide

private theorem checked_new_row_162 :
    prefixPredecessors [14,11,17,3,13]=[[7,5,18,11,6]] := by
  decide

private theorem checked_new_row_163 :
    prefixPredecessors [14,11,17,12,4]=[[7,5,18,15,11]] := by
  decide

private theorem checked_new_row_164 :
    prefixPredecessors [14,11,17,12,13]=[[7,5,18,15,16]] := by
  decide

private theorem checked_new_row_165 :
    prefixPredecessors [2,13,14,17,6]=[[1,6,17,8,3]] := by
  decide

private theorem checked_new_row_166 :
    prefixPredecessors [14,2,8,7,6]=[[7,1,4,3,13]] := by
  decide

private theorem checked_new_row_167 :
    prefixPredecessors [14,2,8,7,15]=[[7,1,4,3,17]] := by
  decide

private theorem checked_new_row_168 :
    prefixPredecessors [14,2,8,16,6]=[[7,1,4,8,3]] := by
  decide

private theorem checked_new_row_169 :
    prefixPredecessors [14,2,8,16,15]=[[7,1,4,8,7]] := by
  decide

private theorem checked_new_row_170 :
    prefixPredecessors [14,2,17,7,6]=[[7,1,8,13,12]] := by
  decide

private theorem checked_new_row_171 :
    prefixPredecessors [14,2,17,7,15]=[[7,1,8,13,17]] := by
  decide

private theorem checked_new_row_172 :
    prefixPredecessors [14,2,17,16,6]=[[7,1,8,18,2]] := by
  decide

private theorem checked_new_row_173 :
    prefixPredecessors [14,2,17,16,15]=[[7,1,8,18,7]] := by
  decide

private theorem checked_new_row_174 :
    prefixPredecessors [14,11,8,7,6]=[[7,5,14,3,3]] := by
  decide

private theorem checked_new_row_175 :
    prefixPredecessors [14,11,8,7,15]=[[7,5,14,3,7]] := by
  decide

theorem complete_new_explored_rows :
    newExploredRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  simp [newExploredRows,
    checked_new_row_000, checked_new_row_001, checked_new_row_002, checked_new_row_003, checked_new_row_004, checked_new_row_005, 
    checked_new_row_006, checked_new_row_007, checked_new_row_008, checked_new_row_009, checked_new_row_010, checked_new_row_011, 
    checked_new_row_012, checked_new_row_013, checked_new_row_014, checked_new_row_015, checked_new_row_016, checked_new_row_017, 
    checked_new_row_018, checked_new_row_019, checked_new_row_020, checked_new_row_021, checked_new_row_022, checked_new_row_023, 
    checked_new_row_024, checked_new_row_025, checked_new_row_026, checked_new_row_027, checked_new_row_028, checked_new_row_029, 
    checked_new_row_030, checked_new_row_031, checked_new_row_032, checked_new_row_033, checked_new_row_034, checked_new_row_035, 
    checked_new_row_036, checked_new_row_037, checked_new_row_038, checked_new_row_039, checked_new_row_040, checked_new_row_041, 
    checked_new_row_042, checked_new_row_043, checked_new_row_044, checked_new_row_045, checked_new_row_046, checked_new_row_047, 
    checked_new_row_048, checked_new_row_049, checked_new_row_050, checked_new_row_051, checked_new_row_052, checked_new_row_053, 
    checked_new_row_054, checked_new_row_055, checked_new_row_056, checked_new_row_057, checked_new_row_058, checked_new_row_059, 
    checked_new_row_060, checked_new_row_061, checked_new_row_062, checked_new_row_063, checked_new_row_064, checked_new_row_065, 
    checked_new_row_066, checked_new_row_067, checked_new_row_068, checked_new_row_069, checked_new_row_070, checked_new_row_071, 
    checked_new_row_072, checked_new_row_073, checked_new_row_074, checked_new_row_075, checked_new_row_076, checked_new_row_077, 
    checked_new_row_078, checked_new_row_079, checked_new_row_080, checked_new_row_081, checked_new_row_082, checked_new_row_083, 
    checked_new_row_084, checked_new_row_085, checked_new_row_086, checked_new_row_087, checked_new_row_088, checked_new_row_089, 
    checked_new_row_090, checked_new_row_091, checked_new_row_092, checked_new_row_093, checked_new_row_094, checked_new_row_095, 
    checked_new_row_096, checked_new_row_097, checked_new_row_098, checked_new_row_099, checked_new_row_100, checked_new_row_101, 
    checked_new_row_102, checked_new_row_103, checked_new_row_104, checked_new_row_105, checked_new_row_106, checked_new_row_107, 
    checked_new_row_108, checked_new_row_109, checked_new_row_110, checked_new_row_111, checked_new_row_112, checked_new_row_113, 
    checked_new_row_114, checked_new_row_115, checked_new_row_116, checked_new_row_117, checked_new_row_118, checked_new_row_119, 
    checked_new_row_120, checked_new_row_121, checked_new_row_122, checked_new_row_123, checked_new_row_124, checked_new_row_125, 
    checked_new_row_126, checked_new_row_127, checked_new_row_128, checked_new_row_129, checked_new_row_130, checked_new_row_131, 
    checked_new_row_132, checked_new_row_133, checked_new_row_134, checked_new_row_135, checked_new_row_136, checked_new_row_137, 
    checked_new_row_138, checked_new_row_139, checked_new_row_140, checked_new_row_141, checked_new_row_142, checked_new_row_143, 
    checked_new_row_144, checked_new_row_145, checked_new_row_146, checked_new_row_147, checked_new_row_148, checked_new_row_149, 
    checked_new_row_150, checked_new_row_151, checked_new_row_152, checked_new_row_153, checked_new_row_154, checked_new_row_155, 
    checked_new_row_156, checked_new_row_157, checked_new_row_158, checked_new_row_159, checked_new_row_160, checked_new_row_161, 
    checked_new_row_162, checked_new_row_163, checked_new_row_164, checked_new_row_165, checked_new_row_166, checked_new_row_167, 
    checked_new_row_168, checked_new_row_169, checked_new_row_170, checked_new_row_171, checked_new_row_172, checked_new_row_173, 
    checked_new_row_174, checked_new_row_175]

#print axioms complete_new_explored_rows
end P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
