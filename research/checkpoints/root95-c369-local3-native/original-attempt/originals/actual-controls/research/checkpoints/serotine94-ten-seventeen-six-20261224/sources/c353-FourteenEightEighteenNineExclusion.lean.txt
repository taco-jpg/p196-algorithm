import P196.Direct196Nongrowth.TwelveEighteenZeroSmallFourthExclusion
import P196.Direct196Nongrowth.TwelveEighteenNineTenExclusion

/-!
SOURCE_ONLY_NOT_RUN.
Compose the complementary third-zero and third-nine exclusions.
The supplied-history endpoints consume the original stored witnesses.
This closes the local actual [3,12,9,1] and [14,8,18,9] families only.
It does not assert a universal link from the P196 global frontier.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open ThreeTwelveNineOneGrowingIncoming FourteenEightEighteenNineTwoOlderIncoming

namespace Direct196Nongrowth.FourteenEightEighteenNineExclusion

theorem supplied_three_twelve_nine_one_impossible
    (t L : Nat) (d : Nat → Nat)
    (data : ActualThreeTwelveNineOneGrowingData t L d) : False := by
  have selected :=
    (TwelveEighteenZeroSmallFourthExclusion.supplied_three_twelve_nine_one_nonzero
      t L d data).2
  rcases selected with
    ⟨_width,_can,_front,_age,e,K,canE,_adm,_edge,incoming,frontE⟩
  rcases incoming with
    ⟨_admE,_edgeE,_widthE,_frontE,_growing,_next,fit,_rest⟩
  exact Direct196Nongrowth.TwelveEighteenNineTenExclusion.actual_twelve_eighteen_nine_ten_impossible
    (t-1) K e fit canE frontE

theorem actual_three_twelve_nine_one_impossible
    (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (canonical : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [3,12,9,1]) : False := by
  exact supplied_three_twelve_nine_one_impossible t L d
    (actual_three_twelve_nine_one_growing t L d width canonical front)

theorem supplied_fourteen_eight_eighteen_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEightEighteenNineTwoOlderData t L d) : False := by
  have extended := (supplied_fourteen_eight_eighteen_nine_three_older t L d data).2
  rcases extended with
    ⟨_width,_can,_front,_age,_dz,da,_Lz,La,
      _canZ,_canA,_admZ,_admA,_edgeZ,_edgeA,_dataZ,_dataA,incoming⟩
  exact supplied_three_twelve_nine_one_impossible (t-2) La da incoming

theorem actual_fourteen_eight_eighteen_nine_impossible
    (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (canonical : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [14,8,18,9]) : False := by
  exact supplied_fourteen_eight_eighteen_nine_impossible t L d
    (actual_fourteen_eight_eighteen_nine_two_older t L d width canonical front)

end Direct196Nongrowth.FourteenEightEighteenNineExclusion
