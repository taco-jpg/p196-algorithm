import P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
import P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
import P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
import P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Remove the entire supplied nongrowing arm using its actual native218
history and the two complementary fourteen/three/three exclusions.
Every selected row, clock, width, column map and growing history is retained.
No local-word realizability assumption or external clock is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.VoneNextForcedGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem supplied_vone_next_nongrowing_impossible
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0) : False := by
  have complete := refine_supplied_vone_next_nongrowing_history
    t L a b c w u z d e K aBit bBit cBit wBit uBit zBit
      order room can word previous
  obtain ⟨_previous,_can,_room,_aBit,_bBit,_cBit,_wBit,_uBit,_zBit,
      _order,_word,_aOne,_bOne,f,J,_selected,coupled⟩ := complete
  obtain ⟨_previousE,earlier,_canD,_roomD,_wBitD,_cBitD,_uBitD,_zBitD,
      _orderD,_wordD,same,growth,_cZero,_wZero,_uZero,_wordE,_tailE,
      p,pBit,wordF,_tailF⟩ := coupled
  have firstThree : wordPrefix (columnSum f J) 3=[14,3+9*p,3] :=
    congrArg (fun xs : List Nat => xs.take 3) wordF
  have pZero := actual_fourteen_selected_three_first_bit
    ((t-1)-1) J p f (by omega) pBit earlier.1 firstThree
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) wordF
  have fixedWord : wordPrefix (columnSum f J) 4=[14,3,3,9] := by
    simpa only [pZero] using firstFour
  exact actual_fourteen_three_three_nine_impossible
    ((t-1)-1) J f (by omega) earlier.1 fixedWord

def ForcedGrowingHistory
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  PreviousColumnRow t L d e K mode ∧ mode=1 ∧
    VoneNextGrowingHistory t L a b c w u z d e K

theorem refine_supplied_vone_next_forced_growing_history
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K mode) :
    ForcedGrowingHistory t L a b c w u z mode d e K := by
  have ad := canonical_admissible _ _ _ previous.1
  have bound := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 K (Nat.le_refl K)
  have sameCarry := previous.2.2.2
  have modeOne : mode=1 := by
    by_cases zero : mode=0
    · have nongrowing : PreviousColumnRow t L d e K 0 := by
        simpa only [zero] using previous
      exact False.elim (supplied_vone_next_nongrowing_impossible
        t L a b c w u z d e K aBit bBit cBit wBit uBit zBit
          order room can word nongrowing)
    · omega
  have growing : PreviousColumnRow t L d e K 1 := by
    simpa only [modeOne] using previous
  have complete := refine_supplied_vone_next_growing_history
    t L a b c w u z d e K aBit bBit cBit wBit uBit zBit
      order room can word growing
  exact ⟨previous,modeOne,complete⟩

theorem actual_vone_next_forced_growing_history
    (t L a b c w u z : Nat) (d : Nat → Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]) :
    ∃ e K, VoneNextGrowingHistory t L a b c w u z d e K := by
  have positive := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let mode := DecimalDigits.carry (columnSum e K) K
  have previous : PreviousColumnRow t L d e K mode :=
    ⟨canE,widthE,columnsE,rfl⟩
  have complete := refine_supplied_vone_next_forced_growing_history
    t L a b c w u z mode d e K aBit bBit cBit wBit uBit zBit
      order room can word previous
  exact ⟨e,K,complete.2.2⟩

#print axioms supplied_vone_next_nongrowing_impossible
#print axioms refine_supplied_vone_next_forced_growing_history
#print axioms actual_vone_next_forced_growing_history
end P196.Actual196NongrowthAdjacency.VoneNextForcedGrowingHistory
