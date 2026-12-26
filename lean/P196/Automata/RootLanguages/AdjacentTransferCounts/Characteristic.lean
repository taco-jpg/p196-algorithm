import P196.Automata.RootLanguages.AdjacentTransferCounts.CharacteristicMinors0
import P196.Automata.RootLanguages.AdjacentTransferCounts.CharacteristicMinors1
import P196.Automata.RootLanguages.AdjacentTransferCounts.CharacteristicMinors2

/-! Characteristic polynomials assembled from exact bounded minors. -/
namespace P196.PaperAdjacentTransferCounts
set_option maxRecDepth 32768
set_option maxHeartbeats 200000

-- Keep polynomial operations atomic during the Laplace rewrites.
-- All displayed finite values are still checked by kernel reduction.
attribute [local irreducible] polyAdd polyScale polyMul

theorem minor_3_3_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [9,15,16,17,18]=[0,0,0,-8,-8,1] := by
  change polyAdd (polyScale 1 (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,16,17])))
      ([])))))=[0,0,0,-8,-8,1]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_4_5_6_7,minor_4_3_5_6_7,minor_4_3_4_6_7,minor_4_3_4_5_7,minor_4_3_4_5_6]
  decide +kernel

theorem minor_3_2_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,15,16,17,18]=[0,0,0,-8] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,16,17])))
      ([])))))=[0,0,0,-8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_2_5_6_7,minor_4_2_4_6_7,minor_4_2_4_5_7,minor_4_2_4_5_6]
  decide +kernel

theorem minor_3_2_3_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,16,17,18]=[0,0,32] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,16,17])))
      ([])))))=[0,0,32]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_2_5_6_7,minor_4_2_3_6_7,minor_4_2_3_5_7,minor_4_2_3_5_6]
  decide +kernel

theorem minor_3_2_3_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,15,17,18]=[0,0,32,32,-4] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,15,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,9,15,17])))
      ([])))))=[0,0,32,32,-4]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_2_4_6_7,minor_4_2_3_6_7,minor_4_2_3_4_7,minor_4_2_3_4_6]
  decide +kernel

theorem minor_3_1_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,15,16,17,18]=[0,0,0,-8] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,16,17])))
      ([])))))=[0,0,0,-8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_1_5_6_7,minor_4_1_4_6_7,minor_4_1_4_5_7,minor_4_1_4_5_6]
  decide +kernel

theorem minor_3_1_3_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,16,17,18]=[0,0,32] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,16,17])))
      ([])))))=[0,0,32]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_1_5_6_7,minor_4_1_3_6_7,minor_4_1_3_5_7,minor_4_1_3_5_6]
  decide +kernel

theorem minor_3_1_3_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,15,17,18]=[0,0,32,32,-4] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [9,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,15,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,9,15,17])))
      ([])))))=[0,0,32,32,-4]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_1_4_6_7,minor_4_1_3_6_7,minor_4_1_3_4_7,minor_4_1_3_4_6]
  decide +kernel

theorem minor_3_1_2_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,16,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,16,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_1_2_6_7,minor_4_1_2_5_7,minor_4_1_2_5_6]
  decide +kernel

theorem minor_3_1_2_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,15,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,15,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,8,15,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_1_2_6_7,minor_4_1_2_4_7,minor_4_1_2_4_6]
  decide +kernel

theorem minor_3_0_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,15,16,17,18]=[0,0,0,-8] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,16,17])))
      ([])))))=[0,0,0,-8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_0_5_6_7,minor_4_0_4_6_7,minor_4_0_4_5_7,minor_4_0_4_5_6]
  decide +kernel

theorem minor_3_0_2_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,16,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,16,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_0_2_6_7,minor_4_0_2_5_7,minor_4_0_2_5_6]
  decide +kernel

theorem minor_3_0_2_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,15,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [8,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,15,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,8,15,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_0_2_6_7,minor_4_0_2_4_7,minor_4_0_2_4_6]
  decide +kernel

theorem minor_3_0_1_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,16,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,16,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,16,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_0_1_6_7,minor_4_0_1_5_7,minor_4_0_1_5_6]
  decide +kernel

theorem minor_3_0_1_4_6_7 :
    polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,15,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [7,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,15,18])))
      (polyAdd (polyScale 1 (polyMul [-2] (polyDet (characteristicEntry fourMatrix) [15,16,17,18] [6,7,15,17])))
      ([])))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_4_0_1_6_7,minor_4_0_1_4_7,minor_4_0_1_4_6]
  decide +kernel

theorem minor_2_2_3_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [8,9,15,16,17,18]=[0,0,0,96,-24,-8,1] := by
  change polyAdd (polyScale 1 (polyMul [0,1] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [9,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,9,15,16,17])))
      ([]))))))=[0,0,0,96,-24,-8,1]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_3_3_4_5_6_7,minor_3_2_4_5_6_7,minor_3_2_3_5_6_7,minor_3_2_3_4_6_7]
  decide +kernel

theorem minor_2_1_3_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,9,15,16,17,18]=[0,0,0,96,-16] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [9,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,9,15,16,17])))
      ([]))))))=[0,0,0,96,-16]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_3_1_4_5_6_7,minor_3_1_3_5_6_7,minor_3_1_3_4_6_7]
  decide +kernel

theorem minor_2_1_2_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,15,16,17,18]=[0,0,0,0,8] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [0,1] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,8,15,16,17])))
      ([]))))))=[0,0,0,0,8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_3_1_4_5_6_7,minor_3_1_2_5_6_7,minor_3_1_2_4_6_7]
  decide +kernel

theorem minor_2_0_2_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,8,15,16,17,18]=[0,0,0,0,8] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [8,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [0,1] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,8,15,16,17])))
      ([]))))))=[0,0,0,0,8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_3_0_4_5_6_7,minor_3_0_2_5_6_7,minor_3_0_2_4_6_7]
  decide +kernel

theorem minor_2_0_1_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,15,16,17,18]=[] := by
  change polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [7,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [9,15,16,17,18] [6,7,15,16,17])))
      ([]))))))=[]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_3_0_1_5_6_7,minor_3_0_1_4_6_7]
  decide +kernel

theorem minor_1_1_2_3_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [7,8,9,15,16,17,18]=[0,0,0,0,128,8,-12,1] := by
  change polyAdd (polyScale 1 (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [8,9,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,9,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,9,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,9,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,9,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,9,15,16,17])))
      ([])))))))=[0,0,0,0,128,8,-12,1]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_2_2_3_4_5_6_7,minor_2_1_3_4_5_6_7]
  decide +kernel

theorem minor_1_0_1_2_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,15,16,17,18]=[0,0,0,0,0,-8] := by
  change polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [7,8,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4,1] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,8,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,8,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,8,15,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,8,15,16,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [8,9,15,16,17,18] [6,7,8,15,16,17])))
      ([])))))))=[0,0,0,0,0,-8]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_2_1_2_4_5_6_7,minor_2_0_2_4_5_6_7,minor_2_0_1_4_5_6_7]
  decide +kernel

theorem minor_0_0_1_2_3_4_5_6_7 :
    polyDet (characteristicEntry fourMatrix) [6,7,8,9,15,16,17,18] [6,7,8,9,15,16,17,18]=[0,0,0,0,0,96,8,-12,1] := by
  change polyAdd (polyScale 1 (polyMul [0,1] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [7,8,9,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,8,9,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,9,15,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [-4] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,15,16,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,9,16,17,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,9,15,17,18])))
      (polyAdd (polyScale 1 (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,9,15,16,18])))
      (polyAdd (polyScale (-1) (polyMul [] (polyDet (characteristicEntry fourMatrix) [7,8,9,15,16,17,18] [6,7,8,9,15,16,17])))
      ([]))))))))=[0,0,0,0,0,96,8,-12,1]
  simp only [polyMul_nil_left,polyScale_nil,polyAdd_nil_left,polyAdd_nil_right]
  rw [minor_1_1_2_3_4_5_6_7,minor_1_0_1_2_4_5_6_7]
  decide +kernel

theorem four_characteristic_coefficients :
    characteristic fourStates fourMatrix=[0,0,0,0,0,96,8,-12,1] :=
  minor_0_0_1_2_3_4_5_6_7

theorem five_characteristic_coefficients :
    characteristic fiveStates fiveMatrix=[0,-6,0,1] := by
  decide +kernel

/-- det(xI-M4) = x^5 (x-4) (x^2-8x-24). -/
theorem four_characteristic_factorization : characteristic fourStates fourMatrix=
    polyMul [0,0,0,0,0,1] (polyMul [-4,1] [-24,-8,1]) := by
  rw [four_characteristic_coefficients]
  decide +kernel

/-- det(xI-M5) = x (x^2-6). -/
theorem five_characteristic_factorization : characteristic fiveStates fiveMatrix=
    polyMul [0,1] [-6,0,1] := by
  rw [five_characteristic_coefficients]
  decide +kernel

end P196.PaperAdjacentTransferCounts
