import P196.Actual196OneThreeSixEightThirteenSeventeenIncoming
import P196.Actual196TenElevenFourThirteenObstruction
import P196.Actual196TenTwoThirteenSixObstruction
import P196.Actual196TenTwoFourUpperFifthObstruction

/-!
SOURCE_ONLY_NATIVE_PENDING.
Compose the exact actual incoming family with the three actual obstructions.
All witnesses are taken from the original incoming-history theorem. The
canonical predecessor, actual time, width, complete map and both carry
directions are retained; only the five already constrained bits collapse
to zero. The sixth reverse port remains an independent bit.
-/
namespace Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneThreeSixEightThirteenSeventeenIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def UniqueIncomingHistory (t L : Nat) (i : Nat → Nat) : Prop :=
  OneThreeSixEightThirteenSeventeenIncomingHistory t L i ∧
  ∃ z K f,
    Canonical (orbit 196 (t-1)) z K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum z K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum z K) K j=columnSum i L j) ∧
    DecimalDigits.carry (columnSum z K) K=1 ∧ f<2 ∧
    wordPrefix (columnSum z K) 6=[10,2,4,4,9,8] ∧
    DecimalDigits.carry (columnSum z K) 1=1 ∧
    DecimalDigits.carry (columnSum z K) 2=0 ∧
    DecimalDigits.carry (columnSum z K) 3=0 ∧
    DecimalDigits.carry (columnSum z K) 4=0 ∧
    DecimalDigits.carry (columnSum z K) 5=0 ∧
    DecimalDigits.carry (columnSum z K) 6=0 ∧
    DecimalDigits.carry (columnSum z K) (K-1)=0 ∧
    DecimalDigits.carry (columnSum z K) (K-2)=0 ∧
    DecimalDigits.carry (columnSum z K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum z K) (K-4)=0 ∧
    DecimalDigits.carry (columnSum z K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum z K) (K-6)=f ∧
    SevenColumn.carry (columnSum z K 5) f=0

theorem actual_one_three_six_eight_thirteen_seventeen_unique_incoming
    (t L : Nat) (i : Nat → Nat)
    (hL : 7≤L) (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17]) :
    UniqueIncomingHistory t L i := by
  have hold := actual_one_three_six_eight_thirteen_seventeen_incoming t L i hL hi hp
  have hretained := hold
  rcases hold with ⟨_hi,_hL,_hp,_ht,z,K,a,b,c,d,e,f,hz,hK,htprev,hwidth,
    hnext,hmap,hgrow,ha,hb,hc,hd,he,hf,hprefix,
    hlo1,hlo2,hlo3,hlo4,hlo5,hlo6,hr1,hr2,hr3,hr4,hr5,hr6,htransition,hzero⟩
  have h0 : columnSum z K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 : columnSum z K 1=2+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 : columnSum z K 2=4+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have h3 : columnSum z K 3=4+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have hfour : wordPrefix (columnSum z K) 4=[10,2+9*a,4+9*b,4+9*c] := by
    change [columnSum z K 0,columnSum z K 1,columnSum z K 2,columnSum z K 3]=_
    rw [h0,h1,h2,h3]
  have ha0 := Actual196TenElevenFourThirteenObstruction.actual_ten_two_plus_first_bit_zero
    (t-1) K a b c z (by omega) ha hb hc hz hfour
  have hsecond : wordPrefix (columnSum z K) 6=
      [10,2,4+9*b,4+9*c,9+9*d,8+9*e] := by
    simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hprefix
  have hb0 := Actual196TenTwoThirteenSixObstruction.actual_ten_two_guarded_second_bit_zero
    (t-1) K b c d e z hK hb hc hd he hzero hz hsecond
  have hfifth : wordPrefix (columnSum z K) 6=
      [10,2,4,4+9*c,9+9*d,8+9*e] := by
    simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hsecond
  have hd0 := Actual196TenTwoFourUpperFifthObstruction.actual_ten_two_four_fifth_bit_zero
    (t-1) K c d e z hK hc hd he hz hfifth
  obtain ⟨hc0,he0⟩ := hzero hd0
  refine ⟨hretained,z,K,f,hz,hK,htprev,hwidth,hnext,hmap,hgrow,hf,?_,
    hlo1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hr6,?_⟩
  · simpa only [ha0,hb0,hc0,hd0,he0,Nat.mul_zero,Nat.add_zero] using hprefix
  · simpa only [ha0] using hlo2
  · simpa only [hb0] using hlo3
  · simpa only [hc0] using hlo4
  · simpa only [hd0] using hlo5
  · simpa only [he0] using hlo6
  · simpa only [ha0] using hr1
  · simpa only [hb0] using hr2
  · simpa only [hc0] using hr3
  · simpa only [hd0] using hr4
  · simpa only [he0] using hr5
  · simpa only [he0] using htransition

#print axioms actual_one_three_six_eight_thirteen_seventeen_unique_incoming

end Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
