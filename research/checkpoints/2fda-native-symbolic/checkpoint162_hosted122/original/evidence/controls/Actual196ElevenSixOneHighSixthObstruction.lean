import P196.Actual196FiveSeventeenNineEightEarlier
import P196.Actual196OneNineEightSevenFifthObstruction

/-!
Actual exclusions from the complete SAME EFH record.
Only the existing canonical H witness is projected; every public entrance
is unchanged. Arithmetic credit belongs to the fifth-column obstruction.
-/
namespace Actual196ElevenSixOneHighSixthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FiveSeventeenNineEightEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem five_seventeen_nine_eight_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSeventeenNineEightEarlierHistory t L d) : False := by
  obtain ⟨_hL,_f,_K,h,M,w,_hf,_hK,_hKL,_hageF,_hwidthF,_hcolsF,
    _hmodeF,_hprefixF,_fl6,_fb5,_fb6,hh,hM,_hMK,_hageH,
    _hwidthH,_hcolsH,_hmodeH,hw,hprefixH,_hl5,_hl6,_hb5,_hb6⟩ := history
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hprefixH
  change wordPrefix (columnSum h M) 5=[1,9,8,7,9+5*w] at hp5
  exact Actual196OneNineEightSevenFifthObstruction.actual_one_nine_eight_seven_nine_fourteen_impossible
    (t-2) M w h (by omega) hw hh hp5

theorem actual_five_seventeen_nine_eight_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) : False :=
  five_seventeen_nine_eight_history_impossible t L d
    (actual_five_seventeen_nine_eight_earlier t L d hL hd hp)

theorem eleven_fifteen_ten_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenFifteenTenEarlierHistory t L d) : False := by
  obtain ⟨e,K,_he,_hK,_hKL,_hage,_hwidth,_hcols,_hmode,_hrel,_hprefix,earlier⟩ := history
  exact five_seventeen_nine_eight_history_impossible (t-1) K e earlier

theorem actual_eleven_six_one_high_sixth_impossible
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) : False := by
  obtain ⟨_ha1,_hb1,history⟩ := actual_eleven_six_one_high_sixth_earlier
    t L a b d hL ha hb hd hp
  exact eleven_fifteen_ten_history_impossible t L d history

#print axioms five_seventeen_nine_eight_history_impossible
#print axioms actual_five_seventeen_nine_eight_impossible
#print axioms eleven_fifteen_ten_history_impossible
#print axioms actual_eleven_six_one_high_sixth_impossible

end Actual196ElevenSixOneHighSixthObstruction
