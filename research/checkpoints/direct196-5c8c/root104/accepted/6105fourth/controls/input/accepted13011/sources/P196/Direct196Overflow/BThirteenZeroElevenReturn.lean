import Lean
import P196.Direct196Overflow.BThirteenNineNineReturn
import P196.Direct196Overflow.BSixteenSixteenReturn
import P196.Direct196Overflow.BSixFourteenFourteenReturn

/-!
SOURCE_ONLY: the remaining13011 growing-source alternative of the accepted44
return. Its SAME nongrowing source is6105. Both incoming6105 modes are kept:
NG352 or G[15,4+9a,1+9b]. No arbitrary-fourth352 theorem is assumed.
The separately located CP162352 theorem requires fourth2..4 and is not used.
Existing generic inversion, physical-port and cut helpers are direct aliases.
-/
namespace Direct196Overflow.BThirteenZeroElevenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_three image_four growing_four_frame
   nongrowing_prefix growing_actual_interior_balance actual_width_five_three
   forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "accepted13011InverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_inverse_at))
open Lean in
macro "accepted13011ZeroHigh" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.zero_high_one_source))
open Lean in
macro "accepted13011NextCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThirteenNineNineReturn
    `Direct196Overflow.BThirteenNineNineReturn.nongrowing_next_cut))
open Lean in
macro "accepted13011GrowingCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_next_cut))
open Lean in
macro "accepted13011FourthPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.fourth_ports))
open Lean in
macro "accepted13011GrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFourteenReturn
    `Direct196Overflow.BSixFourteenFourteenReturn.growing_emission))

private theorem nongrowing_six_ten_five_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[6,10,5]) :
    wordPrefix q 3=[3,5,2] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=1 := by
  have y0 : nextColumns q K 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := accepted13011InverseAt q K 0 6 0 0
    ha (by omega) zero rfl (by simpa using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=3 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := accepted13011InverseAt q K 1 10 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=5 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := accepted13011InverseAt q K 2 5 0 0
    ha (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=2 at q2
  change carry q (K-3)=1 at far3
  change carry q 3=0 at low3
  have source : wordPrefix q 3=[3,5,2] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_six_ten_five_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[6,10,5,Y]) :
    ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix q 3=[15,4+9*a,1+9*b] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=b ∧
      carry q 3=b ∧ carry q (K-3)=f ∧
      SevenColumn.carry (1+9*b) f=b ∧
      OverflowTail [10,5,Y] (segment q 1 3) 15 1 1 := by
  have y1 : nextColumns q K 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 6 10 5 Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have bbit : b<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 6 4 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 4 1 a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (1+9*b) f=b := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[15,4+9*a,1+9*b] := by rw [prefix_three,q0,q1,q2]
  exact ⟨a,b,f,abit,bbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩

def SixTenFiveEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,10,5] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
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

theorem previous_six_ten_five
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,10,5]) :
    SixTenFiveEarlierAt t n d := by
  have h0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
      rcases (show n=4 ∨ n=5 by omega) with n4 | n5
      · have h := ad.2.2.2.1 1 (by omega)
        rw [show n-1-1=2 by omega,h1,h2] at h
        omega
      · have h := ad.2.2.2.2 2 (by omega) (by omega)
        rw [h2] at h
        omega
  have clock := actual_width_five_three t n d (by omega) can
  obtain ⟨r,R,canR,next,mapR⟩ := ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR5 : 5≤R := by omega
  have priorClock := actual_width_five_three (t-1) R r roomR5 canR
  have head4 : wordPrefix (columnSum d n) 4=[6,10,5,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image := (image_three q R n d (by omega) mapR).trans head
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_six_ten_five_ports q R adR (by omega) zero image
    have roomR7 : 7≤R := by
      by_cases wide : 7≤R
      · exact wide
      · have h := far3
        rw [show R-3=3 by omega,low3] at h
        omega
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted13011FourthPorts q R 0 adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=1 := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
      have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
      rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
      simpa only [Nat.add_zero] using h
    have cut1 := accepted13011NextCut q R 0 0 0 zero low1 far1
    have cut2 := accepted13011NextCut q R 1 0 0 zero low2 far2
    have cut3 := accepted13011NextCut q R 2 0 1 zero low3 far3
    have cut4 := accepted13011NextCut q R 3 l c zero low4 far4
    have trace := nongrowing_prefix q R 4 [6,10,5,columnSum d n 3] adR (by omega) zero image4
    refine ⟨can,head,room6,by omega,r,R,canR,adR,roomR5,priorClock,next,mapR,Or.inl ?_⟩
    exact ⟨zero,width,roomR7,source,l,c,lbit,cbit,low1,far1,low2,far2,low3,far3,
      low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,trace⟩
  · have one : carry q R=1 := by
      have h := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,b,f,abit,bbit,fbit,source,low1,far1,low2,far2,low3,far3,back,tail⟩ :=
      growing_six_ten_five_ports q R (columnSum d n 3) adR (by omega) one image4
    have q0 : q 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=1+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted13011FourthPorts q R b adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+b)%10+(1+9*b+f)%10 := by
      have h := accepted13011GrowingEmission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+(q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1 := accepted13011GrowingCut q R 0 1 a ((15+a)%10)
      adR (by omega) one low1 far1 (by rw [q0])
    have cut2 := accepted13011GrowingCut q R 1 a b ((4+9*a+b)%10)
      adR (by omega) one low2 far2 (by rw [q1])
    have cut3 := accepted13011GrowingCut q R 2 b f ((1+9*b+f)%10)
      adR (by omega) one low3 far3 (by rw [q2])
    have cut4 := accepted13011GrowingCut q R 3 l c ((q 3+c)%10)
      adR (by omega) one low4 far4 rfl
    have corner : R=5 → b=1 ∧ f=a ∧ q 3=4+9*a := by
      intro R5
      have center := adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have b1 : b=1 := by omega
      have ports := far3
      rw [show R-3=2 by omega,low2] at ports
      have reflected := adR.2.2.2.1 1 (by omega)
      rw [show R-1-1=3 by omega,q1] at reflected
      exact ⟨b1,ports.symm,reflected.symm⟩
    refine ⟨can,head,room6,by omega,r,R,canR,adR,roomR5,priorClock,next,mapR,Or.inr ?_⟩
    exact ⟨one,width,a,b,f,l,c,abit,bbit,fbit,lbit,cbit,source,low1,far1,low2,far2,
      low3,far3,low4,far4,back,forward,reverse,emission,cut1,cut2,cut3,cut4,corner,tail⟩

private theorem nongrowing_thirteen_zero_eleven_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[13,0,11]) :
    wordPrefix q 3=[6,10,5] ∧
      carry q 1=0 ∧ carry q (K-1)=1 ∧
      carry q 2=1 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := accepted13011InverseAt q K 0 13 0 0
    ha (by omega) zero rfl (by simpa using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=6 at q0
  change carry q (K-1)=1 at far1
  change carry q 1=0 at low1
  have reverse := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,far1] at reverse
  have emission := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 zero
  rw [show K-1-1=K-2 by omega,low1,y1] at emission
  have farBound := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
  have qBound := ha.2.2.1 1 (by omega)
  have q1 : q 1=10 := accepted13011ZeroHigh (q 1) (carry q (K-2))
    (by omega) (by omega) reverse.symm emission
  have far2 : carry q (K-2)=0 := by
    rw [q1] at emission
    simp only [SevenColumn.lowDigit,Nat.add_zero] at emission
    omega
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [q1,low1]
  obtain ⟨q2,far3,low3⟩ := accepted13011InverseAt q K 2 11 1 0
    ha (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=5 at q2
  change carry q (K-3)=0 at far3
  change carry q 3=0 at low3
  have source : wordPrefix q 3=[6,10,5] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

def ThirteenZeroElevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[13,0,11] ∧
  6≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R c : Nat),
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

theorem previous_thirteen_zero_eleven
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,0,11]) :
    ThirteenZeroElevenEarlierAt t n d := by
  have h0 : columnSum d n 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
      rcases (show n=4 ∨ n=5 by omega) with n4 | n5
      · have h := ad.2.2.2.1 1 (by omega)
        rw [show n-1-1=2 by omega,h1,h2] at h
        omega
      · have h := ad.2.2.2.2 2 (by omega) (by omega)
        rw [h2] at h
        omega
  have clock := actual_width_five_three t n d (by omega) can
  obtain ⟨r,R,canR,next,mapR⟩ := ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have zero := forward_head_gt_ten_nongrowing q R adR
    (by rw [mapR 0 (by omega),h0] <;> decide)
  have width : R=n := by simpa [nextWidth,zero] using next
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    nongrowing_thirteen_zero_eleven_ports q R adR (by omega) zero image
  have older := previous_six_ten_five (t-1) R r (by omega) canR source
  have priorClock : 4≤t-1 := older.2.2.2.1
  obtain ⟨l,c,_lbit,cbit,low4raw,far4,forward,reverseRaw⟩ :=
    accepted13011FourthPorts q R 0 adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
  have small : q 3+c≤9 := by
    have h := reverse
    simp only [SevenColumn.carry] at h
    omega
  have l0 : l=0 := by
    rw [forward]
    simp only [SevenColumn.carry,Nat.add_zero]
    omega
  have low4 : carry q 4=0 := low4raw.trans l0
  have emission : columnSum d n 3=2*(q 3)+c := by
    have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
    simp only [Nat.add_zero] at h
    rw [Nat.mod_eq_of_lt (show q 3<10 by omega),
      Nat.mod_eq_of_lt (show q 3+c<10 by omega)] at h
    omega
  have cut1 := accepted13011NextCut q R 0 0 1 zero low1 far1
  have cut2 := accepted13011NextCut q R 1 1 0 zero low2 far2
  have cut3 := accepted13011NextCut q R 2 0 0 zero low3 far3
  have cut4 := accepted13011NextCut q R 3 0 c zero low4 far4
  have head4 : wordPrefix (columnSum d n) 4=[13,0,11,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  have trace := nongrowing_prefix q R 4 [13,0,11,columnSum d n 3] adR (by omega) zero image4
  exact ⟨can,head,room6,by omega,r,R,c,canR,adR,by omega,priorClock,width,next,mapR,
    zero,source,cbit,low1,far1,low2,far2,low3,far3,low4,far4,reverse,small,emission,
    cut1,cut2,cut3,cut4,trace,older⟩

#print axioms Direct196Overflow.BThirteenZeroElevenReturn.previous_six_ten_five
#print axioms Direct196Overflow.BThirteenZeroElevenReturn.previous_thirteen_zero_eleven
#print axioms Direct196Overflow.BThirteenZeroElevenReturn.SixTenFiveEarlierAt
#print axioms Direct196Overflow.BThirteenZeroElevenReturn.ThirteenZeroElevenEarlierAt
end Direct196Overflow.BThirteenZeroElevenReturn
