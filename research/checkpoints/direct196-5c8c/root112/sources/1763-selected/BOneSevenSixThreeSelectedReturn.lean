import P196.Direct196Overflow.BTwoFourteenTwelveSixReturn
import P196.Direct196Overflow.BTenSixZeroFourthReturn
import P196.Direct196Overflow.BTenFifteenZeroFourth

/-! SOURCE_ONLY_UNCOMPILED_PENDING_THREE_PARENTS.
Pure SAME-history composition. The entire old existential body is one
literal conjunct. The original bit order plus1060/10150 exclusions select
000 or111. The000 arm retains the entire10603 three-older history on the
SAME selected row. No row, scalar proof, width or clock premise is added.
-/
namespace Direct196Overflow.BOneSevenSixThreeSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn
  (OneSevenSixThreeEarlierAt TwoFourteenTwelveSixEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def OneSevenSixThreeSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,7,6,3] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a b c f : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R+1=n ∧ 7≤R ∧ 3≤t-1 ∧ a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧ b≤a ∧ b≤c ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 4=[10,6+9*a,9*b,3+9*c] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
    carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=c ∧
    carry (columnSum r R) 4=c ∧ carry (columnSum r R) (R-4)=f ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((6+9*a+b)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,b,c,Int.ofNat ((9*b+c)%10),true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,c,f,Int.ofNat ((3+9*c+f)%10),true⟩ ∧
    OverflowTail [7,6,3] (segment (columnSum r R) 1 3) 10 1 1 ∧
    (R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)
    ) ∧ a=b ∧ b=c ∧
    ((a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1)) ∧
    (a=0 → _root_.Direct196Overflow.BTenSixZeroFourthReturn.TenSixZeroThreeEarlierAt (t-1) R r)

theorem refine_one_seven_six_three_history
    (t n : Nat) (d : Nat → Nat)
    (history : _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn.OneSevenSixThreeEarlierAt t n d) :
    OneSevenSixThreeSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,b,c,f,body⟩ := history
  have kept := body
  rcases body with ⟨canR,_adR,_width,_roomR,_clockR,abit,bbit,cbit,_fbit,
    ba,bc,_next,_maps,_one,source,_rest⟩
  rcases (show a=0 ∨ a=1 by omega) with a0 | a1
  · have b0 : b=0 := by omega
    have lowHead : wordPrefix (columnSum r R) 4=[10,6,0,3+9*c] := by
      simpa only [a0,b0,Nat.mul_zero,Nat.add_zero] using source
    obtain ⟨c0,deeper⟩ := _root_.Direct196Overflow.BTenSixZeroFourthReturn.previous_ten_six_zero_three_or_twelve
      (t-1) R c r cbit canR lowHead
    exact ⟨can,head,room,clock,r,R,a,b,c,f,kept,by omega,by omega,
      Or.inl ⟨a0,b0,c0⟩,fun _ => deeper⟩
  · have b1 : b=1 := by
      by_cases selected : b=1
      · exact selected
      · have b0 : b=0 := by omega
        have highZero : wordPrefix (columnSum r R) 4=[10,15,0,3+9*c] := by
          simpa only [a1,b0,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using source
        exact False.elim (_root_.Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible
          (t-1) R c r cbit canR highZero)
    have c1 : c=1 := by omega
    exact ⟨can,head,room,clock,r,R,a,b,c,f,kept,by omega,by omega,
      Or.inr ⟨a1,b1,c1⟩,fun impossible => False.elim (by omega)⟩

theorem previous_one_seven_six_three_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,7,6,3]) :
    OneSevenSixThreeSelectedAt t n d :=
  refine_one_seven_six_three_history t n d
    (_root_.Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_one_seven_six_three t n d can head)

def TwoFourteenTwelveSixSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[2,14,12,6] ∧
  8≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[1,7,6,3] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧
    NoOverflow [2,14,12,6] (wordPrefix (columnSum r R) 4) 0 0 ∧
    OneSevenSixThreeEarlierAt (t-1) R r
    ) ∧ OneSevenSixThreeSelectedAt (t-1) R r

theorem refine_two_fourteen_twelve_six_history
    (t n : Nat) (d : Nat → Nat)
    (history : _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn.TwoFourteenTwelveSixEarlierAt t n d) :
    TwoFourteenTwelveSixSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,body⟩ := history
  have kept := body
  rcases body with ⟨_canR,_adR,_width,_roomR,_clockR,_next,_maps,_zero,_source,
    _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _cut1,_cut2,_cut3,_cut4,_raw,inner⟩
  have selected := refine_one_seven_six_three_history (t-1) R r inner
  exact ⟨can,head,room,clock,r,R,kept,selected⟩

theorem previous_two_fourteen_twelve_six_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,14,12,6]) :
    TwoFourteenTwelveSixSelectedAt t n d :=
  refine_two_fourteen_twelve_six_history t n d
    (_root_.Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six t n d can head)

end Direct196Overflow.BOneSevenSixThreeSelectedReturn

#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.refine_one_seven_six_three_history
#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.previous_one_seven_six_three_selected
#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.refine_two_fourteen_twelve_six_history
#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.previous_two_fourteen_twelve_six_selected
#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.OneSevenSixThreeSelectedAt
#print axioms Direct196Overflow.BOneSevenSixThreeSelectedReturn.TwoFourteenTwelveSixSelectedAt
