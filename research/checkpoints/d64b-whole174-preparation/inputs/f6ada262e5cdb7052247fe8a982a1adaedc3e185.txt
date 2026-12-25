import P196.N228RootPrefix17415.LayerCertificate

namespace N228RootPrefix17415
open LayerCertificate
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def saved00 : List (List Nat) := [[17,4,16,9,13]]

private def saved01 : List (List Nat) := [[12,12,11,7,4]]

private def saved02 : List (List Nat) := [[6,6,3,15,8],[6,6,3,15,9]]

private def saved03 : List (List Nat) := [[10,12,9,9,14],[10,12,9,9,5],[10,12,9,9,6]]

private def saved04 : List (List Nat) := [[2,6,0,0,9],[2,6,0,0,10],[2,5,9,9,11],[2,5,9,9,12],[2,5,9,9,13],[2,5,9,9,14]]

private def saved05 : List (List Nat) := [[3,8,6,0,9],[3,8,6,0,10],[3,8,6,0,1],[3,7,15,9,1],[3,7,15,9,2],[3,7,15,9,3],[3,7,15,9,4]]

private def saved06 : List (List Nat) := [[7,16,12,0,18],[7,16,12,1,9],[7,16,12,1,0],[7,16,12,1,1],[7,16,12,0,2],[7,16,12,0,3],[7,15,10,9,3],[7,15,10,9,4],[7,15,10,9,5],[7,15,10,9,6],[7,15,10,9,7],[7,15,10,9,8],[7,15,10,9,9],[7,15,10,9,10]]

private def saved07 : List (List Nat) := [[8,14,10,3,9],[8,14,10,4,10],[8,14,10,4,11],[8,14,10,4,1],[8,14,10,4,2],[8,14,10,3,2],[8,14,10,3,3],[8,13,7,0,13],[8,13,7,0,14],[8,13,7,0,15],[8,13,7,0,16],[8,13,7,0,17],[8,13,7,0,18],[8,13,7,0,9],[8,13,7,1,0],[8,13,7,1,1]]

private def saved08 : List (List Nat) := [[9,1,7,18],[9,1,8,9],[9,1,10,0],[9,1,10,1],[9,1,10,2],[9,1,10,3],[9,1,9,2],[9,1,9,3],[9,1,9,4],[9,1,9,5],[9,1,7,4],[9,1,7,5],[9,1,7,6],[9,1,7,7],[6,15,1,6],[6,15,1,7],[6,15,1,8],[6,15,1,9],[6,15,1,10],[6,15,1,11],[6,15,1,12],[6,15,1,13],[6,15,1,14],[6,15,1,15],[6,15,1,16],[6,15,1,17],[6,15,0,18],[6,15,2,0],[6,15,2,1],[6,15,2,2],[6,15,2,3]]

private def saved09 : List (List Nat) := [[7,11,8,16],[7,11,9,17],[7,11,9,18],[7,11,2,1],[7,11,2,2],[7,11,2,3],[7,11,2,4],[7,11,10,11],[7,11,10,12],[7,11,10,13],[7,11,10,14],[7,11,8,11],[7,11,8,12],[7,11,8,13],[7,11,8,14],[14,12,7,7],[14,12,7,8],[14,12,7,9],[14,12,7,10],[14,12,7,11],[14,12,7,2],[14,12,7,3],[14,12,7,4],[14,12,7,5],[14,12,7,6],[14,12,6,9],[14,12,8,2],[14,12,8,3],[14,12,8,4],[14,12,8,5]]

private def saved10 : List (List Nat) := [[10,5,15,14],[10,5,15,15],[10,5,15,16],[10,5,15,17],[10,5,15,18],[10,5,16,9],[10,5,16,0],[10,5,16,1],[10,5,16,2],[10,5,16,3],[10,5,15,4],[10,5,15,5],[10,5,15,6],[10,5,15,7],[10,5,15,8],[10,5,15,9],[10,5,15,10],[10,5,15,11],[10,5,15,12],[10,5,15,13],[10,5,13,18],[10,5,14,9],[10,5,17,4],[10,5,17,5],[10,5,17,6],[10,5,17,7],[10,5,17,8],[10,5,17,9],[10,5,17,10],[10,5,17,11]]

private def saved11 : List (List Nat) := [[7,6,11,11],[7,6,11,12],[7,6,11,13],[7,6,11,14],[7,6,11,15],[7,6,12,6],[7,6,12,7],[7,6,12,8],[7,6,12,9],[7,6,12,10],[7,6,11,10],[7,6,11,5],[7,6,11,6],[7,6,11,7],[7,6,11,8],[7,6,11,9],[7,6,9,13],[7,6,10,4],[7,6,10,5],[7,6,13,12],[7,6,13,13],[7,6,13,14],[7,6,13,15],[7,6,13,16],[7,6,13,7],[7,6,13,8],[7,6,13,9],[7,6,13,10]]

private def saved12 : List (List Nat) := []

private def source00_00 : List (List Nat) := [[17,4,16,9,13]]
private theorem checked00_00 : check 0 source00_00 saved01 = true := by
  decide +kernel

private theorem checkedLayer00 : check 0 saved00 saved01 = true := by
  change check 0 source00_00 saved01 = true
  exact checked00_00

private def source01_00 : List (List Nat) := [[12,12,11,7,4]]
private theorem checked01_00 : check 1 source01_00 saved02 = true := by
  decide +kernel

private theorem checkedLayer01 : check 1 saved01 saved02 = true := by
  change check 1 source01_00 saved02 = true
  exact checked01_00

private def source02_00 : List (List Nat) := [[6,6,3,15,8],[6,6,3,15,9]]
private theorem checked02_00 : check 2 source02_00 saved03 = true := by
  decide +kernel

private theorem checkedLayer02 : check 2 saved02 saved03 = true := by
  change check 2 source02_00 saved03 = true
  exact checked02_00

private def source03_00 : List (List Nat) := [[10,12,9,9,14],[10,12,9,9,5],[10,12,9,9,6]]
private theorem checked03_00 : check 3 source03_00 saved04 = true := by
  decide +kernel

private theorem checkedLayer03 : check 3 saved03 saved04 = true := by
  change check 3 source03_00 saved04 = true
  exact checked03_00

private def source04_00 : List (List Nat) := [[2,6,0,0,9],[2,6,0,0,10],[2,5,9,9,11],[2,5,9,9,12],[2,5,9,9,13],[2,5,9,9,14]]
private theorem checked04_00 : check 4 source04_00 saved05 = true := by
  decide +kernel

private theorem checkedLayer04 : check 4 saved04 saved05 = true := by
  change check 4 source04_00 saved05 = true
  exact checked04_00

private def source05_00 : List (List Nat) := [[3,8,6,0,9],[3,8,6,0,10],[3,8,6,0,1],[3,7,15,9,1],[3,7,15,9,2],[3,7,15,9,3],[3,7,15,9,4]]
private theorem checked05_00 : check 5 source05_00 saved06 = true := by
  decide +kernel

private theorem checkedLayer05 : check 5 saved05 saved06 = true := by
  change check 5 source05_00 saved06 = true
  exact checked05_00

private def source06_00 : List (List Nat) := [[7,16,12,0,18],[7,16,12,1,9],[7,16,12,1,0],[7,16,12,1,1],[7,16,12,0,2],[7,16,12,0,3],[7,15,10,9,3],[7,15,10,9,4],[7,15,10,9,5],[7,15,10,9,6],[7,15,10,9,7],[7,15,10,9,8],[7,15,10,9,9],[7,15,10,9,10]]
private theorem checked06_00 : check 6 source06_00 saved07 = true := by
  decide +kernel

private theorem checkedLayer06 : check 6 saved06 saved07 = true := by
  change check 6 source06_00 saved07 = true
  exact checked06_00

private def source07_00 : List (List Nat) := [[8,14,10,3,9],[8,14,10,4,10],[8,14,10,4,11],[8,14,10,4,1],[8,14,10,4,2],[8,14,10,3,2],[8,14,10,3,3],[8,13,7,0,13],[8,13,7,0,14],[8,13,7,0,15],[8,13,7,0,16],[8,13,7,0,17],[8,13,7,0,18],[8,13,7,0,9],[8,13,7,1,0],[8,13,7,1,1]]
private theorem checked07_00 : check 7 source07_00 saved08 = true := by
  decide +kernel

private theorem checkedLayer07 : check 7 saved07 saved08 = true := by
  change check 7 source07_00 saved08 = true
  exact checked07_00

private def source08_00 : List (List Nat) := [[9,1,7,18],[9,1,8,9],[9,1,10,0],[9,1,10,1],[9,1,10,2],[9,1,10,3],[9,1,9,2],[9,1,9,3],[9,1,9,4],[9,1,9,5],[9,1,7,4],[9,1,7,5],[9,1,7,6],[9,1,7,7],[6,15,1,6],[6,15,1,7],[6,15,1,8],[6,15,1,9],[6,15,1,10],[6,15,1,11],[6,15,1,12],[6,15,1,13],[6,15,1,14],[6,15,1,15]]
private theorem checked08_00 : check 8 source08_00 saved09 = true := by
  decide +kernel

private def source08_01 : List (List Nat) := [[6,15,1,16],[6,15,1,17],[6,15,0,18],[6,15,2,0],[6,15,2,1],[6,15,2,2],[6,15,2,3]]
private theorem checked08_01 : check 8 source08_01 saved09 = true := by
  decide +kernel

private theorem checkedLayer08 : check 8 saved08 saved09 = true := by
  change check 8 (source08_00 ++ source08_01) saved09 = true
  exact (check_append 8 _ _ _ checked08_00 checked08_01)

private def source09_00 : List (List Nat) := [[7,11,8,16],[7,11,9,17],[7,11,9,18],[7,11,2,1],[7,11,2,2],[7,11,2,3],[7,11,2,4],[7,11,10,11],[7,11,10,12],[7,11,10,13],[7,11,10,14],[7,11,8,11],[7,11,8,12],[7,11,8,13],[7,11,8,14],[14,12,7,7],[14,12,7,8],[14,12,7,9],[14,12,7,10],[14,12,7,11],[14,12,7,2],[14,12,7,3],[14,12,7,4],[14,12,7,5]]
private theorem checked09_00 : check 9 source09_00 saved10 = true := by
  decide +kernel

private def source09_01 : List (List Nat) := [[14,12,7,6],[14,12,6,9],[14,12,8,2],[14,12,8,3],[14,12,8,4],[14,12,8,5]]
private theorem checked09_01 : check 9 source09_01 saved10 = true := by
  decide +kernel

private theorem checkedLayer09 : check 9 saved09 saved10 = true := by
  change check 9 (source09_00 ++ source09_01) saved10 = true
  exact (check_append 9 _ _ _ checked09_00 checked09_01)

private def source10_00 : List (List Nat) := [[10,5,15,14],[10,5,15,15],[10,5,15,16],[10,5,15,17],[10,5,15,18],[10,5,16,9],[10,5,16,0],[10,5,16,1],[10,5,16,2],[10,5,16,3],[10,5,15,4],[10,5,15,5],[10,5,15,6],[10,5,15,7],[10,5,15,8],[10,5,15,9],[10,5,15,10],[10,5,15,11],[10,5,15,12],[10,5,15,13],[10,5,13,18],[10,5,14,9],[10,5,17,4],[10,5,17,5]]
private theorem checked10_00 : check 10 source10_00 saved11 = true := by
  decide +kernel

private def source10_01 : List (List Nat) := [[10,5,17,6],[10,5,17,7],[10,5,17,8],[10,5,17,9],[10,5,17,10],[10,5,17,11]]
private theorem checked10_01 : check 10 source10_01 saved11 = true := by
  decide +kernel

private theorem checkedLayer10 : check 10 saved10 saved11 = true := by
  change check 10 (source10_00 ++ source10_01) saved11 = true
  exact (check_append 10 _ _ _ checked10_00 checked10_01)

private def source11_00 : List (List Nat) := [[7,6,11,11],[7,6,11,12],[7,6,11,13],[7,6,11,14],[7,6,11,15],[7,6,12,6],[7,6,12,7],[7,6,12,8],[7,6,12,9],[7,6,12,10],[7,6,11,10],[7,6,11,5],[7,6,11,6],[7,6,11,7],[7,6,11,8],[7,6,11,9],[7,6,9,13],[7,6,10,4],[7,6,10,5],[7,6,13,12],[7,6,13,13],[7,6,13,14],[7,6,13,15],[7,6,13,16]]
private theorem checked11_00 : check 11 source11_00 saved12 = true := by
  decide +kernel

private def source11_01 : List (List Nat) := [[7,6,13,7],[7,6,13,8],[7,6,13,9],[7,6,13,10]]
private theorem checked11_01 : check 11 source11_01 saved12 = true := by
  decide +kernel

private theorem checkedLayer11 : check 11 saved11 saved12 = true := by
  change check 11 (source11_00 ++ source11_01) saved12 = true
  exact (check_append 11 _ _ _ checked11_00 checked11_01)

/-- A closed prefix certificate retaining arbitrary suffix carries through
the existing checked Engine. -/
theorem prefix17416913_exhausted : layers [[17,4,16,9,13]] 12 = [] := by
  have h00 : ∀ P, P ∈ layers [[17,4,16,9,13]] 0 → P ∈ saved00 := by
    intro P hP
    exact hP
  have h01 := cover_succ [[17,4,16,9,13]] 0 saved00 saved01 h00 checkedLayer00
  have h02 := cover_succ [[17,4,16,9,13]] 1 saved01 saved02 h01 checkedLayer01
  have h03 := cover_succ [[17,4,16,9,13]] 2 saved02 saved03 h02 checkedLayer02
  have h04 := cover_succ [[17,4,16,9,13]] 3 saved03 saved04 h03 checkedLayer03
  have h05 := cover_succ [[17,4,16,9,13]] 4 saved04 saved05 h04 checkedLayer04
  have h06 := cover_succ [[17,4,16,9,13]] 5 saved05 saved06 h05 checkedLayer05
  have h07 := cover_succ [[17,4,16,9,13]] 6 saved06 saved07 h06 checkedLayer06
  have h08 := cover_succ [[17,4,16,9,13]] 7 saved07 saved08 h07 checkedLayer07
  have h09 := cover_succ [[17,4,16,9,13]] 8 saved08 saved09 h08 checkedLayer08
  have h10 := cover_succ [[17,4,16,9,13]] 9 saved09 saved10 h09 checkedLayer09
  have h11 := cover_succ [[17,4,16,9,13]] 10 saved10 saved11 h10 checkedLayer10
  have h12 := cover_succ [[17,4,16,9,13]] 11 saved11 saved12 h11 checkedLayer11
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro P hP
  have hn : P ∈ ([] : List (List Nat)) := h12 P hP
  exact List.not_mem_nil hn

#print axioms prefix17416913_exhausted
end N228RootPrefix17415
