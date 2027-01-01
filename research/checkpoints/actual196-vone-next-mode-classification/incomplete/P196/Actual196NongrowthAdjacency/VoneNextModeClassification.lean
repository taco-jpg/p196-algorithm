import P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
import P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
Join both actual predecessor modes of the surviving v=1 family.
The original supplied predecessor remains first, and each branch keeps
its complete previously established history rather than only its bits.
-/
namespace P196.Actual196NongrowthAdjacency.VoneNextModeClassification
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
open P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def CompleteModeHistory
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  PreviousColumnRow t L d e K mode ∧
  b=1 ∧ c=0 ∧ mode+a=1 ∧
  ((mode=0 ∧ CompleteNongrowingHistory t L a b c w u z d e K) ∨
    (mode=1 ∧ VoneNextGrowingHistory t L a b c w u z d e K))

theorem classify_supplied_vone_next_mode
    (t L a b c w u z mode : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K mode) :
    CompleteModeHistory t L a b c w u z mode d e K := by
  have ad : Admissible K (columnSum e K) :=
    canonical_admissible _ _ _ previous.1
  have bound := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 K (Nat.le_refl K)
  rw [previous.2.2.2] at bound
  by_cases zero : mode=0
  · have ngPrevious : PreviousColumnRow t L d e K 0 := by
      simpa only [zero] using previous
    have history := refine_supplied_vone_next_nongrowing_history
      t L a b c w u z d e K aBit bBit cBit wBit uBit zBit order
        room can word ngPrevious
    have retained := history
    obtain ⟨_previous,_can,_room,_aBit,_bBit,_cBit,_wBit,_uBit,_zBit,
        _order,_word,aOne,bOne,f,J,_selected,coupled⟩ := history
    obtain ⟨_previousF,_earlier,_canF,_roomF,_wBitF,_cBitF,_uBitF,_zBitF,
        _orderF,_wordF,_same,_growth,cZero,_rest⟩ := coupled
    refine ⟨previous,bOne,cZero,?_,Or.inl ⟨zero,retained⟩⟩
    omega
  · have one : mode=1 := by omega
    have gPrevious : PreviousColumnRow t L d e K 1 := by
      simpa only [one] using previous
    have history := refine_supplied_vone_next_growing_history
      t L a b c w u z d e K aBit bBit cBit wBit uBit zBit order
        room can word gPrevious
    have retained := history
    obtain ⟨whole,_uBit,_zBit,_order,cZero⟩ := history
    obtain ⟨_can,_room,_aBit,_bBit,_cBit,_wBit,_word,_previous,_width,
        aZero,bOne,_cOne,_head,_tail,_rest⟩ := whole
    refine ⟨previous,bOne,cZero,?_,Or.inr ⟨one,retained⟩⟩
    omega

theorem actual_vone_next_mode_classification
    (t L a b c w u z : Nat) (d : Nat → Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z]) :
    ∃ e K mode, CompleteModeHistory t L a b c w u z mode d e K := by
  have positive :=
    Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      t L d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let mode := DecimalDigits.carry (columnSum e K) K
  have previous : PreviousColumnRow t L d e K mode :=
    ⟨canE,widthE,columnsE,rfl⟩
  exact ⟨e,K,mode,classify_supplied_vone_next_mode
    t L a b c w u z mode d e K aBit bBit cBit wBit uBit zBit order
      room can word previous⟩

#print axioms classify_supplied_vone_next_mode
#print axioms actual_vone_next_mode_classification
end P196.Actual196NongrowthAdjacency.VoneNextModeClassification
