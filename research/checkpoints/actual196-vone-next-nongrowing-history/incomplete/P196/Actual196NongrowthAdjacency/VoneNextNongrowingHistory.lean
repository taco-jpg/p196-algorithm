import P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
import P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
import P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
Attach the complete actual five/eight factory to the SAME supplied
nongrowing predecessor. This supplies the second mode internally;
the independent five-column coupling then forces c=w=u=0.
-/
namespace P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
open P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
open P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def CompleteNongrowingHistory
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  PreviousColumnRow t L d e K 0 ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ u<2 ∧ z<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=
    [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] ∧
  a=1 ∧ b=1 ∧
  ∃ f J, SelectedGrowingHistory (t-1) K b 1 e f J ∧
    NongrowingGrowingHistory t L w c u z d e f K J

theorem refine_supplied_vone_next_nongrowing_history
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0) :
    CompleteNongrowingHistory t L a b c w u z d e K := by
  have firstThree : wordPrefix (columnSum d L) 3=[10,7+9*a,4+9*b] :=
    congrArg (fun xs : List Nat => xs.take 3) word
  obtain ⟨retained,same,aOne,wordE⟩ :=
    refine_supplied_ten_seven_four_nongrowing_first_bit
      t L a b d e K aBit bBit (by omega) firstThree previous
  obtain ⟨f,J,selected⟩ := actual_five_eight_small_third_growing_history
    (t-1) K b e bBit (by omega) previous.1 wordE
  have earlier : PreviousColumnRow (t-1) K e f J 1 := selected.1
  have bOne : b=1 := selected.2.2.1
  have fixedWord : wordPrefix (columnSum d L) 5=
      [10,16,13,6+w+9*c,1+w+u+9*z] := by
    simpa only [aOne,bOne] using word
  have coupled := refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history
    t L w c u z d e f K J wBit cBit uBit zBit order room can fixedWord
      previous earlier
  exact ⟨retained,can,room,aBit,bBit,cBit,wBit,uBit,zBit,order,
    word,aOne,bOne,f,J,selected,coupled⟩

#print axioms refine_supplied_vone_next_nongrowing_history
end P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
