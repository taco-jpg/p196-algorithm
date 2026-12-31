import P196.DigitCarry.TerminalNineGrowingCylinders

namespace DecimalTerminalSurvivingGrowthReturn
open DecimalDigits Lychrel196 FoldedDecimal PaperSaturatedReturn
open DecimalTwoClockParity DecimalThirdClockAncestry DecimalGrowthAncestry
open DecimalGrowth11Fibers DecimalFifthClockFibers DecimalEntireGrowth11Ancestry
open DecimalRemainingGrowth11Edge DecimalExampleFamilyExclusion

open DecimalPrefixCylinderAncestry DecimalTerminalPrefixCylinderAncestry
open DecimalTerminalNineGrowingCylinders

def badSecondPrefixes : List (List Nat) := [[3,14,2,9,12],[3,14,2,14,11],[16,1,5,4,0],[16,1,5,13,0],[16,1,5,13,9],[16,1,14,4,0],[16,1,14,13,0],[16,1,14,13,9],[16,10,5,4,0],[16,10,5,13,0],[16,10,5,13,9],[16,10,14,13,0],[16,10,14,13,9]]
def fourteenCandidates : List (List Nat) := [[3,14,2,9,12],[3,14,2,14,11],[16,1,5,4,0],[16,1,5,13,0],[16,1,5,13,9],[16,1,14,4,0],[16,1,14,13,0],[16,1,14,13,9],[16,10,5,4,0],[16,10,5,13,0],[16,10,5,13,9],[16,10,14,4,0],[16,10,14,13,0],[16,10,14,13,9]]

def secondLayer1 : List (List Nat) := [[1,17,0,9,16],[1,17,0,14,15],[1,17,0,17,5],[8,0,12,11,9],[8,0,12,16,4],[8,0,12,16,9],[8,0,17,1,10],[8,0,17,6,0],[8,0,17,6,4],[8,5,2,16,9],[8,5,2,16,14],[8,5,7,6,10],[8,5,7,6,9],[8,5,7,6,14]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer1_checked : inverseLayerClosed badSecondPrefixes=secondLayer1 := by decide

def secondLayer2 : List (List Nat) := [[4,0,6,5,9],[4,0,6,5,14],[4,0,6,8,2],[4,0,6,8,4],[4,0,8,10,14],[4,0,8,13,1],[4,2,11,7,9],[4,2,11,7,14],[4,2,11,7,17],[4,2,13,12,14],[4,2,13,12,16]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer2_checked : inverseLayerClosed secondLayer1=secondLayer2 := by decide

def secondLayer3 : List (List Nat) := [[2,0,3,2,9],[2,0,3,2,14],[2,0,3,2,17],[2,0,3,4,1],[2,0,3,4,2],[2,0,4,5,7],[2,0,4,6,10],[2,1,5,13,14],[2,1,5,13,16],[2,1,5,13,18],[2,1,6,16,6],[2,1,6,16,7]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer3_checked : inverseLayerClosed secondLayer2=secondLayer3 := by decide

def secondLayer4 : List (List Nat) := [[1,0,1,11,4],[1,0,1,11,9],[1,0,1,11,6],[1,0,1,11,8],[1,0,1,12,0],[1,0,2,2,13],[1,0,2,3,5],[1,0,12,16,6],[1,0,12,16,7],[1,0,12,16,8],[1,0,13,7,13]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer4_checked : inverseLayerClosed secondLayer3=secondLayer4 := by decide

def secondLayer5 : List (List Nat) := [[10,9,3,4,9],[10,9,3,4,18],[10,9,3,13,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer5_checked : inverseLayerClosed secondLayer4=secondLayer5 := by decide

def secondLayer6 : List (List Nat) := [[5,4,11,11,14],[9,9,13,0,9],[9,9,13,0,18],[9,9,13,9,18],[5,4,11,11,18],[5,4,11,16,8],[9,9,13,18,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer6_checked : inverseLayerClosed secondLayer5=secondLayer6 := by decide

def secondLayer7 : List (List Nat) := [[2,12,5,5,17],[4,9,16,9,14],[4,9,16,9,18],[4,9,16,14,8],[4,14,16,4,9],[4,14,16,9,8],[2,12,5,8,4],[4,9,16,18,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer7_checked : inverseLayerClosed secondLayer6=secondLayer7 := by decide

def secondLayer8 : List (List Nat) := [[1,6,2,12,18],[2,4,18,4,7],[2,4,18,9,6],[2,4,18,4,9],[2,4,18,9,8],[2,4,18,6,14],[2,7,8,2,4],[2,7,8,4,14],[1,6,2,14,1]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer8_checked : inverseLayerClosed secondLayer7=secondLayer8 := by decide

def secondLayer9 : List (List Nat) := [[1,2,9,2,3],[1,2,9,4,13],[1,2,9,2,4],[1,2,9,4,14],[1,2,9,3,7],[1,3,14,0,12],[1,3,14,1,17]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer9_checked : inverseLayerClosed secondLayer8=secondLayer9 := by decide

def secondLayer10 : List (List Nat) := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondLayer10_checked : inverseLayerClosed secondLayer9=secondLayer10 := by decide

private theorem ten_layer_certificate : inverseLayersClosed badSecondPrefixes 10=[] := by
  simp only [inverseLayersClosed,secondLayer1_checked,secondLayer2_checked,secondLayer3_checked,secondLayer4_checked,secondLayer5_checked,secondLayer6_checked,secondLayer7_checked,secondLayer8_checked,secondLayer9_checked,secondLayer10_checked,secondLayer10]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem two_layer_survivor_checked :
    inverseLayersClosed [[14,16,12,18,9]] 2=fourteenCandidates := by decide

private theorem fourteen_cover_checked :
    fourteenCandidates.all
      (fun p => decide (p∈badSecondPrefixes ++ [[16,10,14,4,0]]))=true := by decide

theorem actual196_no_bad_second_prefix_late (t J : Nat) (e : Nat → Nat)
    (ht : 20≤t) (he : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 5 ∉ badSecondPrefixes := by
  intro hp
  obtain ⟨_,_,_,hm⟩ := actual196_prefix_ancestry_closed t 10 J e
    (by omega) he badSecondPrefixes hp
  rw [ten_layer_certificate] at hm
  exact List.not_mem_nil hm

theorem actual196_late_second_prefix_unique (t J : Nat) (e : Nat → Nat)
    (ht : 20≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5 ∈ fourteenCandidates) :
    cols (columnSum e J) 0 5=[16,10,14,4,0] := by
  have hn := actual196_no_bad_second_prefix_late t J e ht he
  have hx := List.all_eq_true.mp fourteen_cover_checked _ hp
  simp only [decide_eq_true_eq] at hx
  rcases List.mem_append.mp hx with hbad|hlast
  · exact False.elim (hn hbad)
  · simpa only [List.mem_singleton] using hlast

theorem actual196_surviving_growth_two_earlier (t J : Nat) (e : Nat → Nat)
    (ht : 22≤t) (he : Canonical (orbit 196 t) e J)
    (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) :
    ∃ d K, Canonical (orbit 196 (t-2)) d K ∧
      cols (columnSum d K) 0 5=[16,10,14,4,0] := by
  have hm : cols (columnSum e J) 0 5 ∈ [[14,16,12,18,9]] := by
    simpa only [List.mem_singleton] using hp
  obtain ⟨d,K,hd,hm'⟩ := actual196_prefix_ancestry_closed t 2 J e
    (by omega) he [[14,16,12,18,9]] hm
  rw [two_layer_survivor_checked] at hm'
  exact ⟨d,K,hd,actual196_late_second_prefix_unique (t-2) K d (by omega) hd hm'⟩

#print axioms actual196_no_bad_second_prefix_late
#print axioms actual196_late_second_prefix_unique
#print axioms actual196_surviving_growth_two_earlier

end DecimalTerminalSurvivingGrowthReturn
