import P196.N228RootPrefix17415.LayerCertificate

namespace N228RootPrefix17415
open LayerCertificate
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def saved00 : List (List Nat) := [[17,4,16,9,14]]

private def saved01 : List (List Nat) := [[12,12,11,7,5]]

private def saved02 : List (List Nat) := [[6,6,3,15,10],[6,6,3,15,11]]

private def saved03 : List (List Nat) := [[10,12,9,9,7],[10,12,9,9,8]]

private def saved04 : List (List Nat) := [[2,5,9,9,15],[2,5,9,9,16],[2,5,9,9,17],[2,5,9,9,18]]

private def saved05 : List (List Nat) := [[3,7,15,9,5],[3,7,15,9,6],[3,7,15,9,7],[3,7,15,9,8]]

private def saved06 : List (List Nat) := [[7,15,10,9,11],[7,15,10,9,12],[7,15,10,9,13],[7,15,10,9,14],[7,15,10,9,15],[7,15,10,9,16],[7,15,10,9,17],[7,15,10,9,18]]

private def saved07 : List (List Nat) := [[8,13,7,1,2],[8,13,7,1,3],[8,13,7,1,4],[8,13,7,1,5],[8,13,7,1,6],[8,13,7,1,7],[8,13,7,1,8],[8,13,7,1,9]]

private def saved08 : List (List Nat) := [[6,15,2,4],[6,15,2,5],[6,15,2,6],[6,15,2,7],[6,15,2,8],[6,15,2,9],[6,15,2,10],[6,15,2,11],[6,15,2,12],[6,15,2,13],[6,15,2,14],[6,15,2,15],[6,15,2,16],[6,15,2,17],[6,15,2,18],[6,15,3,9]]

private def saved09 : List (List Nat) := [[14,12,8,6],[14,12,8,7],[14,12,8,8],[14,12,8,9],[14,12,8,10],[14,12,8,11],[14,12,8,12],[14,12,8,3],[14,12,8,4],[14,12,8,5],[14,12,9,12],[14,12,9,13]]

private def saved10 : List (List Nat) := [[10,5,17,12],[10,5,17,13],[10,5,17,14],[10,5,17,15],[10,5,17,16],[10,5,17,17],[10,5,17,18],[10,5,18,9],[10,5,18,0],[10,5,18,1],[10,5,18,2],[10,5,18,3],[10,5,18,4],[10,5,18,5],[10,5,17,6],[10,5,17,7],[10,5,17,8],[10,5,17,9],[10,5,17,10],[10,5,17,11],[10,6,0,5],[10,6,0,6],[10,6,0,7],[10,6,0,8]]

private def saved11 : List (List Nat) := [[7,6,13,11],[7,6,13,12],[7,6,13,13],[7,6,13,14],[7,6,13,15],[7,6,13,16],[7,6,13,17],[7,6,14,8],[7,6,14,9],[7,6,14,10],[7,6,14,11],[7,6,14,12],[7,6,14,13],[7,6,14,14],[7,6,13,7],[7,6,13,8],[7,6,13,9],[7,6,13,10],[7,7,6,5],[7,7,6,6],[7,7,6,7],[7,7,6,8]]

private def saved12 : List (List Nat) := []

private def source00_00 : List (List Nat) := [[17,4,16,9,14]]
private theorem checked00_00 : check 0 source00_00 saved01 = true := by
  decide +kernel

private theorem checkedLayer00 : check 0 saved00 saved01 = true := by
  change check 0 source00_00 saved01 = true
  exact checked00_00

private def source01_00 : List (List Nat) := [[12,12,11,7,5]]
private theorem checked01_00 : check 1 source01_00 saved02 = true := by
  decide +kernel

private theorem checkedLayer01 : check 1 saved01 saved02 = true := by
  change check 1 source01_00 saved02 = true
  exact checked01_00

private def source02_00 : List (List Nat) := [[6,6,3,15,10],[6,6,3,15,11]]
private theorem checked02_00 : check 2 source02_00 saved03 = true := by
  decide +kernel

private theorem checkedLayer02 : check 2 saved02 saved03 = true := by
  change check 2 source02_00 saved03 = true
  exact checked02_00

private def source03_00 : List (List Nat) := [[10,12,9,9,7],[10,12,9,9,8]]
private theorem checked03_00 : check 3 source03_00 saved04 = true := by
  decide +kernel

private theorem checkedLayer03 : check 3 saved03 saved04 = true := by
  change check 3 source03_00 saved04 = true
  exact checked03_00

private def source04_00 : List (List Nat) := [[2,5,9,9,15],[2,5,9,9,16],[2,5,9,9,17],[2,5,9,9,18]]
private theorem checked04_00 : check 4 source04_00 saved05 = true := by
  decide +kernel

private theorem checkedLayer04 : check 4 saved04 saved05 = true := by
  change check 4 source04_00 saved05 = true
  exact checked04_00

private def source05_00 : List (List Nat) := [[3,7,15,9,5],[3,7,15,9,6],[3,7,15,9,7],[3,7,15,9,8]]
private theorem checked05_00 : check 5 source05_00 saved06 = true := by
  decide +kernel

private theorem checkedLayer05 : check 5 saved05 saved06 = true := by
  change check 5 source05_00 saved06 = true
  exact checked05_00

private def source06_00 : List (List Nat) := [[7,15,10,9,11],[7,15,10,9,12],[7,15,10,9,13],[7,15,10,9,14],[7,15,10,9,15],[7,15,10,9,16],[7,15,10,9,17],[7,15,10,9,18]]
private theorem checked06_00 : check 6 source06_00 saved07 = true := by
  decide +kernel

private theorem checkedLayer06 : check 6 saved06 saved07 = true := by
  change check 6 source06_00 saved07 = true
  exact checked06_00

private def source07_00 : List (List Nat) := [[8,13,7,1,2],[8,13,7,1,3],[8,13,7,1,4],[8,13,7,1,5],[8,13,7,1,6],[8,13,7,1,7],[8,13,7,1,8],[8,13,7,1,9]]
private theorem checked07_00 : check 7 source07_00 saved08 = true := by
  decide +kernel

private theorem checkedLayer07 : check 7 saved07 saved08 = true := by
  change check 7 source07_00 saved08 = true
  exact checked07_00

private def source08_00 : List (List Nat) := [[6,15,2,4],[6,15,2,5],[6,15,2,6],[6,15,2,7],[6,15,2,8],[6,15,2,9],[6,15,2,10],[6,15,2,11],[6,15,2,12],[6,15,2,13],[6,15,2,14],[6,15,2,15],[6,15,2,16],[6,15,2,17],[6,15,2,18],[6,15,3,9]]
private theorem checked08_00 : check 8 source08_00 saved09 = true := by
  decide +kernel

private theorem checkedLayer08 : check 8 saved08 saved09 = true := by
  change check 8 source08_00 saved09 = true
  exact checked08_00

private def source09_00 : List (List Nat) := [[14,12,8,6],[14,12,8,7],[14,12,8,8],[14,12,8,9],[14,12,8,10],[14,12,8,11],[14,12,8,12],[14,12,8,3],[14,12,8,4],[14,12,8,5],[14,12,9,12],[14,12,9,13]]
private theorem checked09_00 : check 9 source09_00 saved10 = true := by
  decide +kernel

private theorem checkedLayer09 : check 9 saved09 saved10 = true := by
  change check 9 source09_00 saved10 = true
  exact checked09_00

private def source10_00 : List (List Nat) := [[10,5,17,12],[10,5,17,13],[10,5,17,14],[10,5,17,15],[10,5,17,16],[10,5,17,17],[10,5,17,18],[10,5,18,9],[10,5,18,0],[10,5,18,1],[10,5,18,2],[10,5,18,3],[10,5,18,4],[10,5,18,5],[10,5,17,6],[10,5,17,7],[10,5,17,8],[10,5,17,9],[10,5,17,10],[10,5,17,11],[10,6,0,5],[10,6,0,6],[10,6,0,7],[10,6,0,8]]
private theorem checked10_00 : check 10 source10_00 saved11 = true := by
  decide +kernel

private theorem checkedLayer10 : check 10 saved10 saved11 = true := by
  change check 10 source10_00 saved11 = true
  exact checked10_00

private def source11_00 : List (List Nat) := [[7,6,13,11],[7,6,13,12],[7,6,13,13],[7,6,13,14],[7,6,13,15],[7,6,13,16],[7,6,13,17],[7,6,14,8],[7,6,14,9],[7,6,14,10],[7,6,14,11],[7,6,14,12],[7,6,14,13],[7,6,14,14],[7,6,13,7],[7,6,13,8],[7,6,13,9],[7,6,13,10],[7,7,6,5],[7,7,6,6],[7,7,6,7],[7,7,6,8]]
private theorem checked11_00 : check 11 source11_00 saved12 = true := by
  decide +kernel

private theorem checkedLayer11 : check 11 saved11 saved12 = true := by
  change check 11 source11_00 saved12 = true
  exact checked11_00

/-- A closed prefix certificate retaining arbitrary suffix carries through
the existing checked Engine. -/
theorem prefix17416914_exhausted : layers [[17,4,16,9,14]] 12 = [] := by
  have h00 : ∀ P, P ∈ layers [[17,4,16,9,14]] 0 → P ∈ saved00 := by
    intro P hP
    exact hP
  have h01 := cover_succ [[17,4,16,9,14]] 0 saved00 saved01 h00 checkedLayer00
  have h02 := cover_succ [[17,4,16,9,14]] 1 saved01 saved02 h01 checkedLayer01
  have h03 := cover_succ [[17,4,16,9,14]] 2 saved02 saved03 h02 checkedLayer02
  have h04 := cover_succ [[17,4,16,9,14]] 3 saved03 saved04 h03 checkedLayer03
  have h05 := cover_succ [[17,4,16,9,14]] 4 saved04 saved05 h04 checkedLayer04
  have h06 := cover_succ [[17,4,16,9,14]] 5 saved05 saved06 h05 checkedLayer05
  have h07 := cover_succ [[17,4,16,9,14]] 6 saved06 saved07 h06 checkedLayer06
  have h08 := cover_succ [[17,4,16,9,14]] 7 saved07 saved08 h07 checkedLayer07
  have h09 := cover_succ [[17,4,16,9,14]] 8 saved08 saved09 h08 checkedLayer08
  have h10 := cover_succ [[17,4,16,9,14]] 9 saved09 saved10 h09 checkedLayer09
  have h11 := cover_succ [[17,4,16,9,14]] 10 saved10 saved11 h10 checkedLayer10
  have h12 := cover_succ [[17,4,16,9,14]] 11 saved11 saved12 h11 checkedLayer11
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro P hP
  have hn : P ∈ ([] : List (List Nat)) := h12 P hP
  exact List.not_mem_nil hn

#print axioms prefix17416914_exhausted
end N228RootPrefix17415
