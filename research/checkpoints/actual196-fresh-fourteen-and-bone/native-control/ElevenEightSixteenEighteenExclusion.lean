import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-! SOURCE_ONLY_UNCOMPILED.
Actual [11,8,16,18] is excluded at its own width >=4.
Only original nongrowing uniqueness, the original high-head mode and the
original lower-zero/upper-one emitted-eighteen obstruction are reused.
-/
namespace P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_uncons actual_nongrowing_four_relation forward_head_gt_ten_nongrowing)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_eighteen_upper_one_impossible)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_eleven_eight_sixteen_eighteen_dead
    (s : List Nat) (no : NoOverflow [11,8,16,18] s 0 0) : False := by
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
  have inverseC := nongrowing_inverse_unique 16 C 1 0 z
    (by decide) (by decide) (by decide) boundC (by decide) zBit reverseC emitC
  have lowC : SevenColumn.carry C 1=0 := inverseC.2.2
  have farC : z=1 := by simpa using inverseC.2.1
  rw [lowC,farC] at tailC
  obtain ⟨D,r,_s4,_shapeD,boundD,rBit,reverseD,emitD,_tailD⟩ :=
    nongrowing_uncons tailC
  exact nongrowing_eighteen_upper_one_impossible D r boundD rBit reverseD emitD

theorem actual_eleven_eight_sixteen_eighteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[11,8,16,18]) : False := by
  have first : columnSum d W 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have fourth : columnSum d W 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have wide : 5≤W := by
    by_cases width4 : W=4
    · have reflection := DecimalDigits.columnSum_symmetric d W 0 (by omega)
      rw [show W-1-0=3 by omega,first,fourth] at reflection
      omega
    · omega
  obtain ⟨_e,_K,_canE,_sameE,_widthE,_columnsE,_modeE,no⟩ :=
    actual_nongrowing_four_relation t W 11 8 16 18 d wide can word (by
      intro q K ad _room image
      have head : nextColumns q K 0=11 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) image
      exact forward_head_gt_ten_nongrowing q K ad (by omega))
  exact nongrowing_eleven_eight_sixteen_eighteen_dead _ no

end P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion

#print axioms P196.Actual196NongrowthAdjacency.ElevenEightSixteenEighteenExclusion.actual_eleven_eight_sixteen_eighteen_impossible
