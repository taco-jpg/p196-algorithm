import P196.Direct196Overflow.BThirteenZeroElevenReturn
import P196.Direct196Overflow.BThreeFiveTwoFourthBound

/-!
SOURCE_ONLY selected fourth refinement. The two imported parents are still
native-pending at this source freeze. Every original selected-row clause is
retained literally. The new352 bound is applied to that SAME actual NG source;
the G branch, its arbitrary bits, width5 corner and complete trace remain.
-/
namespace Direct196Overflow.BSixTenFiveFourthReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BThirteenZeroElevenReturn
open Actual196FourteenSourceNineReturnSlice (prefix_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def SixTenFiveFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,10,5] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧ 7≤R ∧
      wordPrefix (columnSum r R) 3=[3,5,2] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=1 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,10,5,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[15,4+9*a,1+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (1+9*b) f=b ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(1+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat ((15+a)%10),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((1+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        (R=5 → b=1 ∧ f=a ∧ columnSum r R 3=4+9*a) ∧
        OverflowTail [10,5,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1))
    ) ∧ (carry (columnSum r R) R=0 →
      (((columnSum r R 3=9 ∧ carry (columnSum r R) 4=0 ∧
          carry (columnSum r R) (R-4)=1 ∧ columnSum d n 3=9) ∨
        (columnSum r R 3=10 ∧ carry (columnSum r R) 4=1 ∧
          columnSum d n 3=carry (columnSum r R) (R-4))) ∧
       (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9)))

theorem refine_six_ten_five_fourth
    (t n : Nat) (d : Nat → Nat) (history : SixTenFiveEarlierAt t n d) :
    SixTenFiveFourthAt t n d := by
  rcases history with ⟨can,head,wide,age,r,R,body⟩
  refine ⟨can,head,wide,age,r,R,body,?_⟩
  rcases body with ⟨canR,adR,wideR,ageR,next,mapR,branches⟩
  intro zero
  rcases branches with ng | gr
  · rcases ng with ⟨_zero,_width,wideNG,source,l,c,lbit,cbit,
      _low1,_far1,_low2,_far2,_low3,_far3,low4,far4,
      forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace⟩
    have q0 : columnSum r R 0=3 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : columnSum r R 1=5 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : columnSum r R 2=2 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) source
    have source4 : wordPrefix (columnSum r R) 4=[3,5,2,columnSum r R 3] := by
      rw [prefix_four,q0,q1,q2]
    have upper := BThreeFiveTwoFourthBound.actual_three_five_two_fourth_le_ten
      (t-1) R (columnSum r R 3) r (by omega) canR source4
    simp only [SevenColumn.carry,Nat.add_zero] at forward reverse
    have lower : 9≤columnSum r R 3 := by omega
    rcases (show columnSum r R 3=9 ∨ columnSum r R 3=10 by omega) with E9 | E10
    · have c1 : c=1 := by omega
      have l0 : l=0 := by omega
      have out : columnSum d n 3=9 := by omega
      exact ⟨Or.inl ⟨E9,low4.trans l0,far4.trans c1,out⟩,Or.inr (Or.inr out)⟩
    · have l1 : l=1 := by omega
      have out : columnSum d n 3=c := by omega
      exact ⟨Or.inr ⟨E10,low4.trans l1,out.trans far4.symm⟩,by omega⟩
  · have one := gr.1
    omega

theorem previous_six_ten_five_fourth
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,10,5]) :
    SixTenFiveFourthAt t n d :=
  refine_six_ten_five_fourth t n d (previous_six_ten_five t n d room can head)

def ThirteenZeroElevenFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[13,0,11] ∧
  6≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R c : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[6,10,5] ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧ columnSum r R 3+c≤9 ∧
    columnSum d n 3=2*(columnSum r R 3)+c ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,c,-1,true⟩ ∧
    NoOverflow [13,0,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SixTenFiveEarlierAt (t-1) R r
    ) ∧ SixTenFiveFourthAt (t-1) R r

theorem refine_thirteen_zero_eleven_fourth
    (t n : Nat) (d : Nat → Nat) (history : ThirteenZeroElevenEarlierAt t n d) :
    ThirteenZeroElevenFourthAt t n d := by
  rcases history with ⟨can,head,wide,age,r,R,c,body⟩
  refine ⟨can,head,wide,age,r,R,c,body,?_⟩
  rcases body with ⟨_canR,_adR,_wideR,_ageR,_width,_next,_mapR,
    _zero,_source,_cbit,_low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _reverse,_small,_emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
  exact refine_six_ten_five_fourth (t-1) R r older

theorem previous_thirteen_zero_eleven_fourth
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,0,11]) :
    ThirteenZeroElevenFourthAt t n d :=
  refine_thirteen_zero_eleven_fourth t n d
    (previous_thirteen_zero_eleven t n d room can head)

#print axioms Direct196Overflow.BSixTenFiveFourthReturn.refine_six_ten_five_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.previous_six_ten_five_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.refine_thirteen_zero_eleven_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.previous_thirteen_zero_eleven_fourth
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.SixTenFiveFourthAt
#print axioms Direct196Overflow.BSixTenFiveFourthReturn.ThirteenZeroElevenFourthAt
end Direct196Overflow.BSixTenFiveFourthReturn
