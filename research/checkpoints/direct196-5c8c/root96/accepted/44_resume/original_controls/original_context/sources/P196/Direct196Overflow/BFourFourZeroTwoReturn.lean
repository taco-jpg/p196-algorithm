import Lean
import P196.Direct196Overflow.BSixteenSixteenReturn

/-!
New actual-orbit incoming classifier for [4,4,2*v], v<2, own width at least5.
This extends the nongrowing branch of the accepted complete1616 history.
Retain both SAME NG[2,2,v] and G[13,9*a,2*v+9*b], every physical fourth
port and the growing width4/5 corners. Only actual[13,0,0] is excluded;
no whole44 or1616 exclusion is asserted. Validation status is recorded in
the separate immutable native receipts. All general utilities below are
aliases to the already accepted1616 object, not copied/reproved helpers.
-/
namespace Direct196Overflow.BFourFourZeroTwoReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons prefix_three prefix_four image_three image_four
   growing_four_frame nongrowing_prefix growing_actual_interior_balance
   growing_actual_equal_balance actual_width_five_three
   forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted44NgInverse" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.nongrowing_inverse_at))

open Lean in
macro "accepted44NgCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.nongrowing_next_cut))

open Lean in
macro "accepted44GrowingCut" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.growing_next_cut))

open Lean in
macro "accepted44GrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.growing_emission))

open Lean in
macro "accepted44FourthPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.fourth_ports))

open Lean in
macro "accepted44ActualNg" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.actual_nongrowing_relation))

open Lean in
macro "accepted44ZeroHighSource" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.zero_high_one_source))

open Lean in
macro "accepted44NgCell" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.nongrowing_cell_at))

open Lean in
macro "accepted44NineOrder" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.nine_reverse_order))

open Lean in
macro "accepted44ZeroPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    `Actual196TwoFourteenOuterOneZero.zero_zero_ports))

private theorem nongrowing_zero_two_at
    (q : Nat → Nat) (K i v : Nat) (ha : Admissible K q)
    (fit : i<K) (vbit : v<2) (zero : carry q K=0)
    (low : carry q i=0) (high : carry q (K-i)=0)
    (out : nextColumns q K i=2*v) :
    q i=v ∧ carry q (K-(i+1))=0 ∧ carry q (i+1)=0 := by
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · obtain ⟨farbit,reverse,emitted,next⟩ :=
      accepted44NgCell q K i 0 0 0 ha fit zero low high
        (by simpa using out)
    have bound : q i<19 := by have h:=ha.2.2.1 i fit; omega
    obtain ⟨source,far,lowSource⟩ :=
      accepted44ZeroPorts (q i) (carry q (K-(i+1)))
        bound farbit reverse emitted
    exact ⟨by simpa using source,far,next.trans lowSource⟩
  · obtain ⟨source,far,next⟩ := accepted44NgInverse q K i 2 0 0
      ha fit zero low high (by simpa using out)
      (by decide) (by decide) (by decide) (by decide)
    exact ⟨by simpa using source,by simpa using far,next⟩

private theorem nongrowing_four_four_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 3≤K)
    (vbit : v<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[4,4,2*v]) :
    wordPrefix q 3=[2,2,v] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=0 := by
  have out0 : nextColumns q K 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=2*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := accepted44NgInverse q K 0 4 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := accepted44NgInverse q K 1 4 0 0
    ha (by omega) zero low1 far1 out1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=2 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := nongrowing_zero_two_at
    q K 2 v ha (by omega) vbit zero low2 far2 out2
  have source : wordPrefix q 3=[2,2,v] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_thirteen_zero_zero_impossible
    (s : List Nat) (tail : NoOverflow [13,0,0] s 0 0) : False := by
  obtain ⟨A,x,_s1,_source,hA,hx,reverse0,emission0,tail0⟩ :=
    nongrowing_uncons tail
  obtain ⟨_A6,far1,low1⟩ := nongrowing_inverse_unique 13 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx reverse0 emission0
  change x=1 at far1
  change SevenColumn.carry A 0=0 at low1
  rw [low1,far1] at tail0
  obtain ⟨B,y,_s2,_source1,hB,hy,reverse1,emission1,tail1⟩ :=
    nongrowing_uncons tail0
  have B10 : B=10 := accepted44ZeroHighSource B y hB hy reverse1 emission1
  have y0 : y=0 := by
    rw [B10] at emission1
    simp only [SevenColumn.lowDigit] at emission1
    omega
  have low2 : SevenColumn.carry B 0=1 := by rw [B10]; rfl
  rw [low2,y0] at tail1
  obtain ⟨C,z,_s3,_source2,_hC,_hz,reverse2,emission2,_rest⟩ :=
    nongrowing_uncons tail1
  exact Actual196TwoFourteenOuterOneZero.zero_low_one_high_zero_impossible
    C z reverse2 emission2

/-- The zero-zero growing branch is excluded on its SAME actual row.
Only its own width at least four and the supplied three-column head are used. -/
theorem actual_thirteen_zero_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,0,0]) : False := by
  have mode : ∀ q K,Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[13,0,0] → carry q K=0 := by
    intro q K ad _fit image
    have first : nextColumns q K 0=13 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨_e,_K,_canK,_width,_next,_map,_zero,ng⟩ :=
    accepted44ActualNg t n 13 0 0 d room can head mode
  exact nongrowing_thirteen_zero_zero_impossible _ ng

private theorem growing_four_four_ports
    (q : Nat → Nat) (K v Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (vbit : v<2) (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[4,4,2*v,Y]) :
    ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix q 3=[13,9*a,2*v+9*b] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=b ∧
      carry q 3=b ∧ carry q (K-3)=f ∧
      SevenColumn.carry (9*a) b=a ∧
      SevenColumn.carry (2*v+9*b) f=b ∧
      (v=0 → b≤a) ∧ (v=1 → a≤b) ∧
      OverflowTail [4,2*v,Y] (segment q 1 3) 13 1 1 := by
  have out1 : nextColumns q K 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=2*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 4 4 (2*v) Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have bbit : b<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2,_order1⟩ := growing_actual_equal_balance q K 1 4 1
    ha (by decide) (by omega) one (by decide)
    (by simpa using q0) low1 upper1 out1
  change q 1=9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  have back1 : SevenColumn.carry (9*a) b=a := by
    have h := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
    rw [show K-1-1=K-2 by omega,q1] at h
    exact h.symm
  have third : q 2=2*v+9*b ∧ carry q 3=b ∧
      (v=0 → b≤a) ∧ (v=1 → a≤b) := by
    rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
    · obtain ⟨q2,low3,order⟩ := growing_actual_equal_balance q K 2 0 a
        ha (by decide) (by omega) one abit
        (by simpa only [Nat.zero_add] using q1) low2 upper2
        (by simpa using out2)
      refine ⟨by simpa using q2,low3,?_,?_⟩
      · intro _v0
        exact order
      · intro impossible
        omega
    · obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 0 2 a
        ha (by decide) (by omega) one (by decide) (by decide) abit
        (by simpa only [Nat.zero_add] using q1) low2 upper2
        (by simpa using out2)
      refine ⟨by simpa using q2,low3,?_,?_⟩
      · intro impossible
        omega
      · intro _v1
        exact accepted44NineOrder a b abit bbit back1
  obtain ⟨q2,low3,order0,order1⟩ := third
  have back2 : SevenColumn.carry (2*v+9*b) f=b := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[13,9*a,2*v+9*b] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,b,f,abit,bbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,
    back1,back2,order0,order1,tail⟩

def FourFourEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[4,4,2*v] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    4≤R ∧ 2≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[2,2,v] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [4,4,2*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[13,9*a,2*v+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (9*a) b=a ∧
        SevenColumn.carry (2*v+9*b) f=b ∧
        (v=0 → a=1 ∧ b=1 ∧ f=1) ∧ (v=1 → a≤b) ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(2*v+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (3+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((2*v+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [4,2*v,columnSum d n 3]
          (segment (columnSum r R) 1 3) 13 1 1 ∧
        (v=1 → 5≤R) ∧
        (R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=13) ∧
        (R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)))

/-- Preserve both modes of the SAME actual predecessor. The low zero-zero
growing source is removed only by its actual obstruction, after selection. -/
theorem previous_four_four_zero_or_two
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,4,2*v]) :
    FourFourEarlierAt t n v d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR : 4≤R := by omega
  have h0 : columnSum d n 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=2*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[4,4,2*v,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  refine ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,by omega,next,mapR,?_⟩
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    have image3 := (image_three q R n d (by omega) mapR).trans head
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_four_four_ports q R v adR (by omega) vbit zero image3
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted44FourthPorts q R 0 adR roomR low3
    have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
      have h:=folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
      rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
      simpa only [Nat.add_zero] using h
    have cut1:=accepted44NgCut q R 0 0 0 zero low1 far1
    have cut2:=accepted44NgCut q R 1 0 0 zero low2 far2
    have cut3:=accepted44NgCut q R 2 0 0 zero low3 far3
    have cut4:=accepted44NgCut q R 3 l c zero low4 far4
    have trace:=nongrowing_prefix q R 4 [4,4,2*v,columnSum d n 3]
      adR roomR zero image4
    exact Or.inl ⟨zero,width,source,l,c,lbit,cbit,low1,far1,low2,far2,
      low3,far3,low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,trace⟩
  · have one : carry q R=1 := by
      have h:=carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,b,f,abit,bbit,fbit,source,low1,far1,low2,far2,low3,far3,
      back1,back2,order0,order1,tail⟩ :=
      growing_four_four_ports q R v (columnSum d n 3) adR roomR vbit one image4
    have q0 : q 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=2*v+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have fixed0 : v=0 → a=1 ∧ b=1 ∧ f=1 := by
      intro v0
      have a1 : a=1 := by
        by_cases high : a=1
        · exact high
        · have a0 : a=0 := by omega
          have b0 : b=0 := by have h:=order0 v0; omega
          have bad : wordPrefix q 3=[13,0,0] := by
            simpa only [v0,a0,b0,Nat.mul_zero,Nat.add_zero] using source
          exact False.elim
            (actual_thirteen_zero_zero_impossible (t-1) R r roomR canR bad)
      have aLeB := accepted44NineOrder a b abit bbit back1
      have b1 : b=1 := by omega
      have back : SevenColumn.carry (9*b) f=b := by
        simpa only [v0,Nat.mul_zero,Nat.zero_add] using back2
      have bLeF := accepted44NineOrder b f bbit fbit back
      exact ⟨a1,b1,by omega⟩
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      accepted44FourthPorts q R b adR roomR low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+b)%10+(2*v+9*b+f)%10 := by
      have h:=accepted44GrowingEmission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+
        (q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1:=accepted44GrowingCut q R 0 1 a (3+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2:=accepted44GrowingCut q R 1 a b ((9*a+b)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3:=accepted44GrowingCut q R 2 b f ((2*v+9*b+f)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have cut4:=accepted44GrowingCut q R 3 l c ((q 3+c)%10) adR (by omega)
      one low4 far4 rfl
    have wide1 : v=1 → 5≤R := by
      intro v1
      by_cases wide : 5≤R
      · exact wide
      · have R4 : R=4 := by omega
        have reflected:=adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2,v1] at reflected
        omega
    have fourCorner : R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ q 3=13 := by
      intro R4
      have v0 : v=0 := by
        by_cases low : v=0
        · exact low
        · have v1 : v=1 := by omega
          have h:=wide1 v1
          omega
      obtain ⟨a1,b1,f1⟩:=fixed0 v0
      have reflected:=adR.2.2.2.1 0 (by omega)
      rw [show R-1-0=3 by omega,q0] at reflected
      exact ⟨v0,a1,b1,f1,reflected.symm⟩
    have fiveCorner : R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ q 3=0 := by
      intro R5
      have center:=adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have b0 : b=0 := by
        rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;>
          rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
      have v1 : v=1 := by
        by_cases high : v=1
        · exact high
        · have v0 : v=0 := by omega
          have h:=(fixed0 v0).2.1
          omega
      have a0 : a=0 := by have h:=order1 v1; omega
      have f0 : f=0 := by
        have h:=far3
        rw [show R-3=2 by omega,low2,a0] at h
        exact h.symm
      have reflected:=adR.2.2.2.1 1 (by omega)
      rw [show R-1-1=3 by omega,q1,a0] at reflected
      have fourth : q 3=0 := by simpa using reflected.symm
      exact ⟨v1,a0,b0,f0,fourth⟩
    exact Or.inr ⟨one,width,a,b,f,l,c,abit,bbit,fbit,lbit,cbit,source,
      low1,far1,low2,far2,low3,far3,low4,far4,back1,back2,fixed0,order1,
      forward,reverse,emission,cut1,cut2,cut3,cut4,tail,wide1,fourCorner,fiveCorner⟩

end Direct196Overflow.BFourFourZeroTwoReturn

#print axioms Direct196Overflow.BFourFourZeroTwoReturn.actual_thirteen_zero_zero_impossible
#print axioms Direct196Overflow.BFourFourZeroTwoReturn.previous_four_four_zero_or_two
#print axioms Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt
