import P196.Actual196FourSixteenFourteenNineHighSixthEarlier
import P196.Actual196FiveSeventeenNineEightEarlier

/-!
Append the existing D -> E -> F -> H history inside the same retained
fourth-nine witnesses. The old complete record is copied literally.
The two source bits are forced to one by the existing supplied actual
theorem; its final reverse bit and both H fifth alternatives remain.
This module is composition only and has no independent scalar credit.
-/
namespace Actual196FourSixteenNineTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196FiveSeventeenNineEightEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FourSixteenNineTailHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧ ∃ c K e H,
    Canonical (orbit 196 (t-1)) c K ∧ 11≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum c K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum c K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum c K) K=0 ∧
    wordPrefix (columnSum c K) 6=[2,8,7,4,13,8] ∧
    DecimalDigits.carry (columnSum c K) 6=0 ∧
    DecimalDigits.carry (columnSum c K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum c K) (K-6)=v ∧
    Canonical (orbit 196 (t-2)) e H ∧ 10≤H ∧ H+1=K ∧ t-2<t-1 ∧
    nextWidth (columnSum e H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum e H) H i=columnSum c K i) ∧
    DecimalDigits.carry (columnSum e H) H=1 ∧
    TwoEightSevenFourThirteenEightGrowingFrame H (columnSum e H) ∧
    wordPrefix (columnSum e H) 6=[11,15,10,3,9,18] ∧
    DecimalDigits.carry (columnSum e H) 2=1 ∧
    DecimalDigits.carry (columnSum e H) 3=1 ∧
    DecimalDigits.carry (columnSum e H) (H-1)=1 ∧
    DecimalDigits.carry (columnSum e H) (H-2)=1 ∧
    ElevenFifteenTenEarlierHistory (t-2) H e

theorem refine_four_sixteen_nine_tail
    (t L v : Nat) (d : Nat → Nat)
    (old : FourSixteenNineHighSixthEarlierHistory t L v d) :
    FourSixteenNineTailHistory t L v d := by
  obtain ⟨hL,c,K,e,H,hc,hK,hKL,hageC,hwidthC,hcolsC,hmodeC,hprefixC,
    hl6,hb5,hb6,he,hH,hHK,hageE,hwidthE,hcolsE,hmodeE,hframe⟩ := old
  obtain ⟨a,b,_m,ha,hb,_hm,hprefix,_hl1,hl2,hl3,_hl4,_hl5,_hl6,
    hr1,hr2,_hr3,_hr4,_hr5,_hr6,_hlast⟩ := hframe.ports
  obtain ⟨ha1,hb1,hdeep⟩ := actual_eleven_six_one_high_sixth_earlier
    (t-2) H a b e (by omega) ha hb he hprefix
  have hp1 : wordPrefix (columnSum e H) 6=[11,15,10,3,9,18] := by
    simpa only [ha1,hb1,Nat.mul_one,Nat.reduceAdd] using hprefix
  exact ⟨hL,c,K,e,H,hc,hK,hKL,hageC,hwidthC,hcolsC,hmodeC,hprefixC,
    hl6,hb5,hb6,he,hH,hHK,hageE,hwidthE,hcolsE,hmodeE,hframe,hp1,
    by simpa only [ha1] using hl2,
    by simpa only [hb1] using hl3,
    by simpa only [ha1] using hr1,
    by simpa only [hb1] using hr2,hdeep⟩

theorem four_sixteen_nine_tail_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FourSixteenNineTailHistory t L v d) :
    FourSixteenNineHighSixthEarlierHistory t L v d := by
  obtain ⟨hL,c,K,e,H,hc,hK,hKL,hageC,hwidthC,hcolsC,hmodeC,hprefixC,
    hl6,hb5,hb6,he,hH,hHK,hageE,hwidthE,hcolsE,hmodeE,hframe,
    _hp,_hl2,_hl3,_hr1,_hr2,_deep⟩ := h
  exact ⟨hL,c,K,e,H,hc,hK,hKL,hageC,hwidthC,hcolsC,hmodeC,hprefixC,
    hl6,hb5,hb6,he,hH,hHK,hageE,hwidthE,hcolsE,hmodeE,hframe⟩

theorem actual_four_sixteen_fourteen_nine_tail
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,9,6,17+v]) :
    FourSixteenNineTailHistory t L v d :=
  refine_four_sixteen_nine_tail t L v d
    (actual_four_sixteen_fourteen_nine_high_sixth_earlier t L v d hL hv hd hp)

#print axioms refine_four_sixteen_nine_tail
#print axioms four_sixteen_nine_tail_preserves
#print axioms actual_four_sixteen_fourteen_nine_tail

end Actual196FourSixteenNineTailHistory
