import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Append the generic1018/59 return to the SAME
oldest w/W/z/f tuple of accepted349. Every original predicate field is literal.
No canonical row is reselected by this adapter; only the new older rows are
selected by the core supplier. No fourth, width or age entry guard is added.
-/
namespace Direct196Overflow.BThreeFourNineTwoOlder
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def TwoOlderAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,4,9] ∧
  8≤n ∧ 6≤t ∧
  ∃ r R s S u U v V w W c z f,
    Canonical (orbit 196 (t-1)) r R ∧ 7≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[12,1,17] ∧
    c<2 ∧ carry (columnSum r R) 1=1 ∧ carry (columnSum r R) 2=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) (R-2)=1 ∧ carry (columnSum r R) (R-3)=c ∧
    columnSum d n 3=7+c+(columnSum r R 3+1)%10 ∧
    7≤columnSum d n 3 ∧ columnSum d n 3≤17 ∧
    Canonical (orbit 196 (t-2)) s S ∧ 7≤S ∧ S=R ∧
    nextWidth (columnSum s S) S=R ∧
    (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 3=[6,0,18] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=0 ∧
    carry (columnSum s S) 3=1 ∧ carry (columnSum s S) (S-1)=0 ∧
    carry (columnSum s S) (S-2)=1 ∧ carry (columnSum s S) (S-3)=1 ∧
    Canonical (orbit 196 (t-3)) u U ∧ 7≤U ∧ U=S ∧
    nextWidth (columnSum u U) U=S ∧
    (∀ i, i<S → nextColumns (columnSum u U) U i=columnSum s S i) ∧
    carry (columnSum u U) U=0 ∧ wordPrefix (columnSum u U) 3=[3,0,9] ∧
    carry (columnSum u U) 1=0 ∧ carry (columnSum u U) 2=0 ∧
    carry (columnSum u U) 3=0 ∧ carry (columnSum u U) (U-1)=0 ∧
    carry (columnSum u U) (U-2)=0 ∧ carry (columnSum u U) (U-3)=0 ∧
    Canonical (orbit 196 (t-4)) v V ∧ 7≤V ∧ V=U ∧
    nextWidth (columnSum v V) V=U ∧
    (∀ i, i<U → nextColumns (columnSum v V) V i=columnSum u U i) ∧
    carry (columnSum v V) V=0 ∧ wordPrefix (columnSum v V) 3=[1,10,9] ∧
    carry (columnSum v V) 1=0 ∧ carry (columnSum v V) 2=1 ∧
    carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-1)=1 ∧
    carry (columnSum v V) (V-2)=0 ∧ carry (columnSum v V) (V-3)=0 ∧
    Canonical (orbit 196 (t-5)) w W ∧ 6≤W ∧ W+1=V ∧
    nextWidth (columnSum w W) W=V ∧
    (∀ i, i<V → nextColumns (columnSum w W) W i=columnSum v V i) ∧
    carry (columnSum w W) W=1 ∧ z<2 ∧ f<2 ∧ z≤f ∧
    wordPrefix (columnSum w W) 3=[10,18,9*z] ∧
    carry (columnSum w W) 1=1 ∧ carry (columnSum w W) 2=1 ∧
    carry (columnSum w W) 3=z ∧ carry (columnSum w W) (W-1)=1 ∧
    carry (columnSum w W) (W-2)=z ∧ carry (columnSum w W) (W-3)=f
    ∧ BTenEighteenZeroNineReturn.TenEighteenEarlierAt (t-5) W z w
    ∧ 10≤t

theorem strengthen_same_return
    (t n : Nat) (d : Nat → Nat)
    (old : BThreeFourNineReturn.ReturnAt t n d) :
    TwoOlderAt t n d := by
  obtain ⟨can,head,room,clock,r,R,s,S,u,U,
    v,V,w,W,c,z,f,canR,roomR,widthR,
    nextR,mapR,modeR,headR,cbit,lowR1,lowR2,lowR3,farR1,farR2,
    farR3,fourth,lowerFourth,upperFourth,canS,roomS,widthS,nextS,mapS,modeS,
    headS,lowS1,lowS2,lowS3,farS1,farS2,farS3,canU,roomU,widthU,
    nextU,mapU,modeU,headU,lowU1,lowU2,lowU3,farU1,farU2,farU3,
    canV,roomV,widthV,nextV,mapV,modeV,headV,lowV1,lowV2,lowV3,
    farV1,farV2,farV3,canW,roomW,widthW,nextW,mapW,modeW,zbit,
    fbit,zf,headW,lowW1,lowW2,lowW3,farW1,farW2,farW3⟩ := old
  have earlier := BTenEighteenZeroNineReturn.previous_ten_eighteen_zero_or_nine
    (t-5) W z w zbit canW headW
  have clock10 : 10≤t := by have h:=earlier.2.1; omega
  exact ⟨can,head,room,clock,r,R,s,S,u,U,
    v,V,w,W,c,z,f,canR,roomR,widthR,
    nextR,mapR,modeR,headR,cbit,lowR1,lowR2,lowR3,farR1,farR2,
    farR3,fourth,lowerFourth,upperFourth,canS,roomS,widthS,nextS,mapS,modeS,
    headS,lowS1,lowS2,lowS3,farS1,farS2,farS3,canU,roomU,widthU,
    nextU,mapU,modeU,headU,lowU1,lowU2,lowU3,farU1,farU2,farU3,
    canV,roomV,widthV,nextV,mapV,modeV,headV,lowV1,lowV2,lowV3,
    farV1,farV2,farV3,canW,roomW,widthW,nextW,mapW,modeW,zbit,
    fbit,zf,headW,lowW1,lowW2,lowW3,farW1,farW2,farW3,earlier,
    clock10⟩

theorem actual_three_four_nine_two_older
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,4,9]) :
    TwoOlderAt t n d :=
  strengthen_same_return t n d
    (BThreeFourNineReturn.actual_three_four_nine_return t n d can head)

#print axioms Direct196Overflow.BThreeFourNineTwoOlder.strengthen_same_return
#print axioms Direct196Overflow.BThreeFourNineTwoOlder.actual_three_four_nine_two_older
#print axioms Direct196Overflow.BThreeFourNineTwoOlder.TwoOlderAt
end Direct196Overflow.BThreeFourNineTwoOlder
