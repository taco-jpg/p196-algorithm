import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext

/-! SOURCE_ONLY_UNCOMPILED.
Actual [11,8,7,9,2,0] is impossible at its own width >=6.
The original lower-zero/reverse-zero nine ports and the original
lower-one/reverse-zero zero obstruction are reused without new scalar proofs.
-/
namespace P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_uncons nongrowing_prefix actual_nongrowing_four_relation
    forward_head_gt_ten_nongrowing)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique nine_zero_ports)
open Actual196TwoFourteenOuterOneZero
  (zero_low_one_high_zero_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_eleven_eight_seven_nine_two_zero_dead
    (s : List Nat) (no : NoOverflow [11,8,7,9,2,0] s 0 0) : False := by
  obtain ⟨A,x,s1,_shapeA,boundA,xBit,reverseA,emitA,tailA⟩ :=
    nongrowing_uncons no
  have inverseA := nongrowing_inverse_unique 11 A 0 0 x
    (by decide) (by decide) (by decide) boundA (by decide) xBit reverseA emitA
  have lowA : SevenColumn.carry A 0=0 := inverseA.2.2
  have farA : x=1 := by simpa using inverseA.2.1
  rw [lowA,farA] at tailA
  obtain ⟨B,y,s2,_shapeB,boundB,yBit,reverseB,emitB,tailB⟩ :=
    nongrowing_uncons tailA
  have inverseB := nongrowing_inverse_unique 8 B 0 1 y
    (by decide) (by decide) (by decide) boundB (by decide) yBit reverseB emitB
  have lowB : SevenColumn.carry B 0=1 := inverseB.2.2
  have farB : y=0 := by simpa using inverseB.2.1
  rw [lowB,farB] at tailB
  obtain ⟨C,z,s3,_shapeC,boundC,zBit,reverseC,emitC,tailC⟩ :=
    nongrowing_uncons tailB
  have inverseC := nongrowing_inverse_unique 7 C 1 0 z
    (by decide) (by decide) (by decide) boundC (by decide) zBit reverseC emitC
  have lowC : SevenColumn.carry C 1=0 := inverseC.2.2
  have farC : z=0 := by simpa using inverseC.2.1
  rw [lowC,farC] at tailC
  obtain ⟨D,r,s4,_shapeD,boundD,rBit,reverseD,emitD,tailD⟩ :=
    nongrowing_uncons tailC
  obtain ⟨_valueD,farD,lowD⟩ := nine_zero_ports D r boundD rBit reverseD emitD
  rw [lowD,farD] at tailD
  obtain ⟨E,u,s5,_shapeE,boundE,uBit,reverseE,emitE,tailE⟩ :=
    nongrowing_uncons tailD
  have inverseE := nongrowing_inverse_unique 2 E 0 1 u
    (by decide) (by decide) (by decide) boundE (by decide) uBit reverseE emitE
  have lowE : SevenColumn.carry E 0=1 := inverseE.2.2
  have farE : u=0 := by simpa using inverseE.2.1
  rw [lowE,farE] at tailE
  obtain ⟨F,v,_s6,_shapeF,_boundF,_vBit,reverseF,emitF,_tailF⟩ :=
    nongrowing_uncons tailE
  exact zero_low_one_high_zero_impossible F v reverseF emitF

theorem actual_eleven_eight_seven_nine_two_zero_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[11,8,7,9,2,0]) : False := by
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[11,8,7,9] at firstFour
  obtain ⟨e,K,canE,sameE,_widthE,columnsE,modeE,_noFour⟩ :=
    actual_nongrowing_four_relation t W 11 8 7 9 d (by omega) can firstFour (by
      intro q K ad _room image
      have head : nextColumns q K 0=11 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) image
      exact forward_head_gt_ten_nongrowing q K ad (by omega))
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ canE
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[11,8,7,9,2,0] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columnsE 0 (by omega),columnsE 1 (by omega),columnsE 2 (by omega),
      columnsE 3 (by omega),columnsE 4 (by omega),columnsE 5 (by omega)]
    exact word
  have no := nongrowing_prefix (columnSum e K) K 6 [11,8,7,9,2,0] ad
    (by omega) modeE image
  exact nongrowing_eleven_eight_seven_nine_two_zero_dead _ no

end P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion

#print axioms P196.Actual196NongrowthAdjacency.ElevenEightSevenNineTwoZeroExclusion.actual_eleven_eight_seven_nine_two_zero_impossible
