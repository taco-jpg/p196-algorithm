import P196.N228RootPrefix17415.LayerCertificate

namespace N228RootPrefix17415
open LayerCertificate
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def saved00 : List (List Nat) := [[17,4,16,9,12]]

private def saved01 : List (List Nat) := [[12,12,11,7,3]]

private def saved02 : List (List Nat) := [[6,6,3,15,6],[6,6,3,15,7]]

private def saved03 : List (List Nat) := [[10,12,9,9,12],[10,12,9,9,13]]

private def saved04 : List (List Nat) := [[2,6,0,0,5],[2,6,0,0,6],[2,6,0,0,7],[2,6,0,0,8]]

private def saved05 : List (List Nat) := [[3,8,6,0,5],[3,8,6,0,6],[3,8,6,0,7],[3,8,6,0,8]]

private def saved06 : List (List Nat) := [[7,16,12,0,10],[7,16,12,0,11],[7,16,12,0,12],[7,16,12,0,13],[7,16,12,0,14],[7,16,12,0,15],[7,16,12,0,16],[7,16,12,0,17]]

private def saved07 : List (List Nat) := [[8,14,10,3,1],[8,14,10,3,2],[8,14,10,3,3],[8,14,10,3,4],[8,14,10,3,5],[8,14,10,3,6],[8,14,10,3,7],[8,14,10,3,8]]

private def saved08 : List (List Nat) := [[9,1,7,2],[9,1,7,3],[9,1,7,4],[9,1,7,5],[9,1,7,6],[9,1,7,7],[9,1,7,8],[9,1,7,9],[9,1,7,10],[9,1,7,11],[9,1,7,12],[9,1,7,13],[9,1,7,14],[9,1,7,15],[9,1,7,16],[9,1,7,17]]

private def saved09 : List (List Nat) := [[7,11,8,9],[7,11,8,10],[7,11,8,11],[7,11,8,12],[7,11,8,13],[7,11,8,14],[7,11,8,15],[7,11,8,16],[7,11,8,17],[7,11,8,8]]

private def saved10 : List (List Nat) := []

private def source00_00 : List (List Nat) := [[17,4,16,9,12]]
private theorem checked00_00 : check 0 source00_00 saved01 = true := by
  decide +kernel

private theorem checkedLayer00 : check 0 saved00 saved01 = true := by
  change check 0 source00_00 saved01 = true
  exact checked00_00

private def source01_00 : List (List Nat) := [[12,12,11,7,3]]
private theorem checked01_00 : check 1 source01_00 saved02 = true := by
  decide +kernel

private theorem checkedLayer01 : check 1 saved01 saved02 = true := by
  change check 1 source01_00 saved02 = true
  exact checked01_00

private def source02_00 : List (List Nat) := [[6,6,3,15,6],[6,6,3,15,7]]
private theorem checked02_00 : check 2 source02_00 saved03 = true := by
  decide +kernel

private theorem checkedLayer02 : check 2 saved02 saved03 = true := by
  change check 2 source02_00 saved03 = true
  exact checked02_00

private def source03_00 : List (List Nat) := [[10,12,9,9,12],[10,12,9,9,13]]
private theorem checked03_00 : check 3 source03_00 saved04 = true := by
  decide +kernel

private theorem checkedLayer03 : check 3 saved03 saved04 = true := by
  change check 3 source03_00 saved04 = true
  exact checked03_00

private def source04_00 : List (List Nat) := [[2,6,0,0,5],[2,6,0,0,6],[2,6,0,0,7],[2,6,0,0,8]]
private theorem checked04_00 : check 4 source04_00 saved05 = true := by
  decide +kernel

private theorem checkedLayer04 : check 4 saved04 saved05 = true := by
  change check 4 source04_00 saved05 = true
  exact checked04_00

private def source05_00 : List (List Nat) := [[3,8,6,0,5],[3,8,6,0,6],[3,8,6,0,7],[3,8,6,0,8]]
private theorem checked05_00 : check 5 source05_00 saved06 = true := by
  decide +kernel

private theorem checkedLayer05 : check 5 saved05 saved06 = true := by
  change check 5 source05_00 saved06 = true
  exact checked05_00

private def source06_00 : List (List Nat) := [[7,16,12,0,10],[7,16,12,0,11],[7,16,12,0,12],[7,16,12,0,13],[7,16,12,0,14],[7,16,12,0,15],[7,16,12,0,16],[7,16,12,0,17]]
private theorem checked06_00 : check 6 source06_00 saved07 = true := by
  decide +kernel

private theorem checkedLayer06 : check 6 saved06 saved07 = true := by
  change check 6 source06_00 saved07 = true
  exact checked06_00

private def source07_00 : List (List Nat) := [[8,14,10,3,1],[8,14,10,3,2],[8,14,10,3,3],[8,14,10,3,4],[8,14,10,3,5],[8,14,10,3,6],[8,14,10,3,7],[8,14,10,3,8]]
private theorem checked07_00 : check 7 source07_00 saved08 = true := by
  decide +kernel

private theorem checkedLayer07 : check 7 saved07 saved08 = true := by
  change check 7 source07_00 saved08 = true
  exact checked07_00

private def source08_00 : List (List Nat) := [[9,1,7,2],[9,1,7,3],[9,1,7,4],[9,1,7,5],[9,1,7,6],[9,1,7,7],[9,1,7,8],[9,1,7,9],[9,1,7,10],[9,1,7,11],[9,1,7,12],[9,1,7,13],[9,1,7,14],[9,1,7,15],[9,1,7,16],[9,1,7,17]]
private theorem checked08_00 : check 8 source08_00 saved09 = true := by
  decide +kernel

private theorem checkedLayer08 : check 8 saved08 saved09 = true := by
  change check 8 source08_00 saved09 = true
  exact checked08_00

private def source09_00 : List (List Nat) := [[7,11,8,9],[7,11,8,10],[7,11,8,11],[7,11,8,12],[7,11,8,13],[7,11,8,14],[7,11,8,15],[7,11,8,16],[7,11,8,17],[7,11,8,8]]
private theorem checked09_00 : check 9 source09_00 saved10 = true := by
  decide +kernel

private theorem checkedLayer09 : check 9 saved09 saved10 = true := by
  change check 9 source09_00 saved10 = true
  exact checked09_00

/-- A closed prefix certificate retaining arbitrary suffix carries through
the existing checked Engine. -/
theorem prefix17416912_exhausted : layers [[17,4,16,9,12]] 10 = [] := by
  have h00 : ∀ P, P ∈ layers [[17,4,16,9,12]] 0 → P ∈ saved00 := by
    intro P hP
    exact hP
  have h01 := cover_succ [[17,4,16,9,12]] 0 saved00 saved01 h00 checkedLayer00
  have h02 := cover_succ [[17,4,16,9,12]] 1 saved01 saved02 h01 checkedLayer01
  have h03 := cover_succ [[17,4,16,9,12]] 2 saved02 saved03 h02 checkedLayer02
  have h04 := cover_succ [[17,4,16,9,12]] 3 saved03 saved04 h03 checkedLayer03
  have h05 := cover_succ [[17,4,16,9,12]] 4 saved04 saved05 h04 checkedLayer04
  have h06 := cover_succ [[17,4,16,9,12]] 5 saved05 saved06 h05 checkedLayer05
  have h07 := cover_succ [[17,4,16,9,12]] 6 saved06 saved07 h06 checkedLayer06
  have h08 := cover_succ [[17,4,16,9,12]] 7 saved07 saved08 h07 checkedLayer07
  have h09 := cover_succ [[17,4,16,9,12]] 8 saved08 saved09 h08 checkedLayer08
  have h10 := cover_succ [[17,4,16,9,12]] 9 saved09 saved10 h09 checkedLayer09
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro P hP
  have hn : P ∈ ([] : List (List Nat)) := h10 P hP
  exact List.not_mem_nil hn

#print axioms prefix17416912_exhausted
end N228RootPrefix17415
