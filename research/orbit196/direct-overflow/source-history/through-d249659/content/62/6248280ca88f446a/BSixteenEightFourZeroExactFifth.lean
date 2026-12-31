import Lean
import P196.Direct196Overflow.BSixteenEightFourZeroFifth

/-! SOURCE_ONLY_UNCOMPILED.
The scalar core is attached to the SAME retained actual predecessor maps.
The complete shared-fifth parent is retained; no whole16840 exclusion is claimed.
-/
namespace Direct196Overflow.BSixteenEightFourZeroExactFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open _root_.Direct196Overflow.BTenNineZeroFourHistory
open _root_.Direct196Overflow.BSixteenEightFourZeroFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "acceptedExact16840Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

theorem shared_fifth_scalar_forced
    (v u x y z a0 b0 a1 b1 a2 b2 f g : Nat)
    (lower : 5≤v) (upper : v≤9) (fb : f<2) (gb : g<2)
    (emission : u=v+4+f) (reverse : f=(v+g)/10)
    (c0 : acceptedExact16840Ten[NgCell] u 0 1 x a0 b0)
    (c1 : acceptedExact16840Ten[NgCell] x 1 0 y a1 b1)
    (c2 : acceptedExact16840Ten[NgCell] y 0 0 z a2 b2)
    (last : z≤9) : v=6 ∧ u=10 ∧ f=0 := by
  obtain ⟨uBound,a0Bound,b0Bound,a0Eq,b0Eq,image0⟩ := c0
  obtain ⟨xBound,a1Bound,b1Bound,a1Eq,b1Eq,image1⟩ := c1
  obtain ⟨yBound,a2Bound,b2Bound,a2Eq,b2Eq,image2⟩ := c2
  omega


def ExactLowBranchFifthsAt (t n : Nat) (d : Nat → Nat) : Prop :=
  LowBranchFifthsAt t n d ∧
  ∃ (u v w : Nat → Nat) (R J b h : Nat),
    Canonical (orbit 196 (t-4)) u n ∧ OneZeroTenFourEarlierAt (t-4) n u ∧
    carry (columnSum u n) (n-4)=1 ∧
    Canonical (orbit 196 (t-5)) v R ∧ TenNineZeroFourEarlierAt (t-5) R v ∧
    R+1=n ∧ nextWidth (columnSum v R) R=n ∧ carry (columnSum v R) R=1 ∧
    (∀ i,i<n → nextColumns (columnSum v R) R i=columnSum u n i) ∧
    Canonical (orbit 196 (t-6)) w J ∧ Admissible J (columnSum w J) ∧
    8≤J ∧ J+1=R ∧ nextWidth (columnSum w J) J=R ∧ carry (columnSum w J) J=1 ∧
    (∀ i,i<R → nextColumns (columnSum w J) J i=columnSum v R i) ∧
    b<2 ∧ h<2 ∧ wordPrefix (columnSum w J) 4=[9,9,10,3+9*b] ∧
    carry (columnSum w J) 4=b ∧ carry (columnSum w J) (J-4)=h ∧
    5≤columnSum v R 4 ∧ columnSum v R 4≤9 ∧
    columnSum w J 4=columnSum v R 4-3+9*h ∧ carry (columnSum w J) 5=h ∧
    columnSum v R 4=6 ∧ columnSum u n 4=10 ∧
    carry (columnSum v R) (R-4)=0 ∧
    wordPrefix (columnSum u n) 5=[1,0,10,4,10] ∧
    wordPrefix (columnSum v R) 5=[10,9,0,4,6] ∧
    wordPrefix (columnSum w J) 5=[9,9,10,3+9*b,3+9*h]

theorem actual_sixteen_eight_four_zero_exact_fifths
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :
    ExactLowBranchFifthsAt t n d := by
  have all := actual_sixteen_eight_four_zero_shared_fifths t n d can head
  have allKeep := all
  obtain ⟨parent,roomN,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,relation,lowW5⟩ := all
  obtain ⟨_can,_head,_room,_clock,r1,r2,r3,r4,h1,h2,h3,h4,_oldHistory⟩ := parent
  obtain ⟨_can1,ad1,_next1,_maps1,_zero1,_no1,_head1,_lows1,fars1,_cuts1⟩ := h1
  obtain ⟨_can2,ad2,_next2,maps2,zero2,_no2,_head2,lows2,fars2,_cuts2⟩ := h2
  obtain ⟨_can3,ad3,_next3,maps3,zero3,_no3,_head3,lows3,fars3,_cuts3⟩ := h3
  obtain ⟨can4,ad4,_next4,maps4,zero4,_no4,_head4,lows4,fars4,_cuts4⟩ := h4
  have low4 : carry (columnSum r4 n) 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) lows4
  have far4 : carry (columnSum r4 n) (n-4)=1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) fars4
  have low3 : carry (columnSum r3 n) 4=1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) lows3
  have far3 : carry (columnSum r3 n) (n-4)=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) fars3
  have low2 : carry (columnSum r2 n) 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) lows2
  have far2 : carry (columnSum r2 n) (n-4)=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) fars2
  have far1 : carry (columnSum r1 n) (n-4)=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) fars1
  have cell4 := acceptedExact16840Ten[ng_cell]
    (columnSum r4 n) n 4 0 1 (columnSum r3 n 4) ad4 (by omega) zero4
    low4 far4 (maps4 4 (by omega))
  have cell3 := acceptedExact16840Ten[ng_cell]
    (columnSum r3 n) n 4 1 0 (columnSum r2 n 4) ad3 (by omega) zero3
    low3 far3 (maps3 4 (by omega))
  have cell2 := acceptedExact16840Ten[ng_cell]
    (columnSum r2 n) n 4 0 0 (columnSum r1 n 4) ad2 (by omega) zero2
    low2 far2 (maps2 4 (by omega))
  have lastBound : columnSum r1 n 4≤9 := by
    have reverse := (folded_carry_transition (columnSum r1 n) n 4
      (by omega) ad1.2.2.2.1).2
    rw [far1] at reverse
    omega
  have can4' : Canonical (orbit 196 (t-4)) r4 n := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using can4
  have digits := (SevenColumnKernel.PalindromeBridge.canonical_unique can4' canU).2
  have fifthSame : columnSum r4 n 4=columnSum u n 4 := by
    unfold columnSum reflected
    rw [digits 4 (by omega),digits (n-1-4) (by omega)]
  rw [fifthSame] at cell4
  let q := columnSum v R
  change 5≤q 4 at lower
  change q 4≤9 at upper
  have adV : Admissible R q := canonical_admissible _ _ _ canV
  have headV : wordPrefix q 4=[10,9,0,4] := historyV.2.1
  have q0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) headV
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) headV
  have q2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) headV
  have q3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) headV
  have lowV4 : carry q 4=0 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=0
    omega
  let f := carry q (R-4)
  let g := carry q (R-5)
  have fbit : f<2 := by
    change carry q (R-4)<2
    have hh := carry_bounded q R adV.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have gbit : g<2 := by
    change carry q (R-5)<2
    have hh := carry_bounded q R adV.2.2.1 (R-5) (Nat.sub_le R 5)
    omega
  have reverseV : f=(q 4+g)/10 := by
    have hh := (folded_carry_transition q R 4 (by omega) adV.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hh
  have imageV4 : nextColumns q R 4=columnSum u n 4 := mapsV 4 (by omega)
  have emissionV := acceptedExact16840Ten[growing_emission]
    q R 4 adV (by decide) (by omega) oneV
  rw [imageV4,lowV4,q3] at emissionV
  change columnSum u n 4=(q 4+0)%10+(4+f)%10 at emissionV
  have emission : columnSum u n 4=q 4+4+f := by omega
  obtain ⟨exactV,exactU,zeroF⟩ := shared_fifth_scalar_forced
    (q 4) (columnSum u n 4) (columnSum r3 n 4) (columnSum r2 n 4)
    (columnSum r1 n 4)
    (carry (columnSum r4 n) 5) (carry (columnSum r4 n) (n-5))
    (carry (columnSum r3 n) 5) (carry (columnSum r3 n) (n-5))
    (carry (columnSum r2 n) 5) (carry (columnSum r2 n) (n-5))
    f g lower upper fbit gbit emission reverseV cell4 cell3 cell2 lastBound
  have exactW : columnSum w J 4=3+9*h := by
    change columnSum w J 4=q 4-3+9*h at relation
    rw [exactV] at relation
    exact relation
  have headU5 : wordPrefix (columnSum u n) 5=[1,0,10,4,10] := by
    change wordPrefix (columnSum u n) 4 ++ [columnSum u n 4]=[1,0,10,4,10]
    rw [historyU.2.1,exactU]
  have headV5 : wordPrefix q 5=[10,9,0,4,6] := by
    change wordPrefix q 4 ++ [q 4]=[10,9,0,4,6]
    rw [headV,exactV]
  have headW5 : wordPrefix (columnSum w J) 5=[9,9,10,3+9*b,3+9*h] := by
    change wordPrefix (columnSum w J) 4 ++ [columnSum w J 4]=[9,9,10,3+9*b,3+9*h]
    rw [headW,exactW]
  have originalRelation : columnSum w J 4=columnSum v R 4-3+9*h := by
    rw [show columnSum v R 4=6 from exactV]
    exact exactW
  exact ⟨allKeep,u,v,w,R,J,b,h,canU,historyU,uFar4,canV,historyV,
    widthV,nextV,oneV,mapsV,canW,adW,roomJ,widthW,nextW,oneW,mapsW,
    bbit,hbit,headW,lowW4,farW4,lower,upper,originalRelation,lowW5,
    exactV,exactU,zeroF,headU5,headV5,headW5⟩

end Direct196Overflow.BSixteenEightFourZeroExactFifth
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.shared_fifth_scalar_forced
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.actual_sixteen_eight_four_zero_exact_fifths
#print axioms Direct196Overflow.BSixteenEightFourZeroExactFifth.ExactLowBranchFifthsAt
