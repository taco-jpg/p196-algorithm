import P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
import P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The c=1 branch of the SAME growing predecessor of the surviving v=1
family reaches the actual [9,17,5,9,11] exclusion. The nongrowing mode
is not excluded. All original bits and the full supplied history remain.
-/
namespace P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
open P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_seven_thirteen_fifteen_growing_source
    (z : Nat) (s : List Nat)
    (history : OverflowTail [7,13,15,1+9*z] s 9 0 1) :
    z=0 ∧ s=[17,5,9,11] := by
  obtain ⟨_aZero,_bOne,_cOne,p,rest,pBit,sourceList,restTail⟩ :=
    ten_seven_four_bit_growing_tail 0 1 1 0 (1+9*z)
      (by decide) (by decide) s history
  change OverflowTail [15,1+9*z] rest (5+9*p) p p at restTail
  obtain ⟨a,q,s3,list3,aBound,qBit,reverse3,emitted3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] restTail
  obtain ⟨pZero,qOne,aNine,_lower3⟩ :=
    growingSevenTailOld[growing_top_output_ports] 5 p a q
      (by decide) (by decide) pBit aBound qBit reverse3 emitted3
  rw [pZero,aNine,qOne] at tail3
  obtain ⟨last,r,s4,list4,lastBound,rBit,reverse4,emitted4,tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have rOne : r=1 := by
    simp only [SevenColumn.carry] at reverse4
    omega
  have emitted := emitted4
  rw [rOne] at emitted
  change 1+9*z=last%10 at emitted
  have digitBound : last%10<10 := Nat.mod_lt last (by decide)
  have zZero : z=0 := by omega
  obtain ⟨next,nextBit,nextReverse⟩ := tail4.outer_carry
  have physicalReverse := nextReverse
  rw [rOne] at physicalReverse
  have lastValue : last=11 := by
    simp only [SevenColumn.carry] at physicalReverse
    omega
  cases tail4
  refine ⟨zZero,?_⟩
  rw [sourceList,list3,list4,pZero,aNine,lastValue]

theorem actual_ten_seven_thirteen_fifteen_growing_impossible
    (t L z : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,7,13,15,1+9*z])
    (previous : PreviousColumnRow t L d e K 1) : False := by
  have complete := refine_supplied_ten_seven_four_growing_history
    t L 0 1 1 0 (1+9*z) d e K
      (by decide) (by decide) (by decide) (by decide)
      room can word previous
  obtain ⟨_can,_room,_aBit,_bBit,_cBit,_wBit,_word,_previous,
      width,_aZero,_bOne,_cOne,head,tail,_rest⟩ := complete
  change OverflowTail [7,13,15,1+9*z]
    (segment (columnSum e K) 1 4) 9 0 1 at tail
  obtain ⟨_zZero,sourceTail⟩ :=
    ten_seven_thirteen_fifteen_growing_source z _ tail
  have sourceWord : wordPrefix (columnSum e K) 5=[9,17,5,9,11] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 4=[9,17,5,9,11]
    rw [head,sourceTail]
  exact actual_nine_seventeen_five_nine_eleven_impossible
    (t-1) K e (by omega) previous.1 sourceWord

def VoneNextGrowingHistory
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  NextGrowingHistory t L a b c w (1+w+u+9*z) d e K ∧
  u<2 ∧ z<2 ∧ u≤w ∧ c=0

theorem refine_supplied_vone_next_growing_history
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 1) :
    VoneNextGrowingHistory t L a b c w u z d e K := by
  have complete := refine_supplied_ten_seven_four_growing_history
    t L a b c w (1+w+u+9*z) d e K aBit bBit cBit wBit
      room can word previous
  have retained := complete
  obtain ⟨_can,_room,_aBit,_bBit,_cBit,_wBit,_word,_previous,
      _width,aZero,bOne,cOne,_head,_tail,_rest⟩ := complete
  refine ⟨retained,uBit,zBit,order,?_⟩
  by_cases zero : c=0
  · exact zero
  · have one : c=1 := by omega
    have wZero : w=0 := cOne one
    have uZero : u=0 := by omega
    have fixedWord : wordPrefix (columnSum d L) 5=[10,7,13,15,1+9*z] := by
      simpa only [aZero,bOne,one,wZero,uZero] using word
    exact False.elim (actual_ten_seven_thirteen_fifteen_growing_impossible
      t L z d e K room can fixedWord previous)

#print axioms ten_seven_thirteen_fifteen_growing_source
#print axioms actual_ten_seven_thirteen_fifteen_growing_impossible
#print axioms refine_supplied_vone_next_growing_history
end P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
