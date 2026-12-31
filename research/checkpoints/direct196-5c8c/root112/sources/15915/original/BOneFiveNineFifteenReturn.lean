import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
/-! SOURCE_ONLY_UNCOMPILED. Actual15915 has SAME growing source[10,4+9a,5,9]. -/
namespace Direct196Overflow.BOneFiveNineFifteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four growing_four_frame actual_width_four_positive
   actual_width_five_three growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted15915Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem saturated_fifteen_cell (b c f x : Nat)
    (hb : b≤1) (hc : c≤1) (hf : f≤1) (hx : x≤18)
    (reverse : (x+f)/10=c)
    (emission : 15=(x+b)%10+(5+9*b+c)%10) :
    b=0 ∧ c=1 ∧ x=9 ∧ f=1 := by omega

def OneFiveNineFifteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,5,9,15] ∧
  10≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R+1=n ∧ 9≤R ∧ 3≤t-1 ∧ a<2 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 4=[10,4+9*a,5,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,0,Int.ofNat ((4+9*a)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,1,6,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,0,1,0,true⟩ ∧
    OverflowTail [5,9,15] (segment (columnSum r R) 1 3) 10 1 1 ∧
    ((R=9 ∨ R=10) → 10≤columnSum r R 4) ∧
    (R=9 → columnSum r R 4%2=0)

theorem previous_one_five_nine_fifteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,5,9,15]) :
    OneFiveNineFifteenEarlierAt t n d := by
  have d0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[1,5,9] := by rw [prefix_three,d0,d1,d2]
  have room := accepted15915Ten[actual_room_five_of_three]
    t n 1 5 9 d can head3 (by decide) (by decide)
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d positive (by omega) can d0
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have width : R+1=n := by simpa [nextWidth,one] using next
  have roomR : 4≤R := by omega
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨q0,relation⟩ := growing_four_frame 1 5 9 15
    (by decide) (by decide) q R ad roomR one image
  change q 0=10 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let c := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := by
    have h:=carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
    omega
  have bbit : b<2 := by
    have h:=carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
    omega
  have cbit : c<2 := by
    have h:=carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
    omega
  have fbit : f<2 := by
    have h:=carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have upper1 : carry q (R-1+1)=1 := by
    rw [show R-1+1=R by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q R 1 1 4 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 ((maps 1 (by omega)).trans d1)
  change q 1=4+9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (R-2+1)=a := by rw [show R-2+1=R-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q R 2 4 5 a ad
    (by decide) (by omega) one (by decide) (by decide) abit
    q1 low2 upper2 ((maps 2 (by omega)).trans d2)
  change q 2=5+9*b at q2
  change carry q 3=b at low3
  have reverse3 : (q 3+f)/10=c := by
    have rev := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    change carry q (R-3)=(q 3+carry q (R-1-3))/10 at rev
    rw [show R-1-3=R-4 by omega] at rev
    exact rev.symm
  have emission3 : 15=(q 3+b)%10+(5+9*b+c)%10 := by
    have em := accepted15915Ten[growing_emission] q R 3 ad (by decide) (by omega) one
    rw [show 3-1=2 by decide,q2,low3] at em
    have emitted := (maps 3 (by omega)).trans d3
    rw [em] at emitted
    exact emitted.symm
  have bound3 : q 3≤18 := ad.2.2.1 3 (by omega)
  obtain ⟨b0,c1,q3,f1⟩ := saturated_fifteen_cell b c f (q 3)
    (by omega) (by omega) (by omega) bound3 reverse3 emission3
  have third : q 2=5 := by simpa only [b0,Nat.mul_zero,Nat.add_zero] using q2
  have lower3 : carry q 3=0 := low3.trans b0
  have lower4 : carry q 4=0 := by change (q 3+carry q 3)/10=0; rw [q3,lower3]
  have upper2zero : carry q (R-2)=0 := b0
  have upper3one : carry q (R-3)=1 := c1
  have upper4one : carry q (R-4)=1 := f1
  have source : wordPrefix q 4=[10,4+9*a,5,9] := by rw [prefix_four,q0,q1,third,q3]
  have wideR : 9≤R := by
    by_cases enough : 9≤R
    · exact enough
    · rcases (show R=4 ∨ R=5 ∨ R=6 ∨ R=7 ∨ R=8 by omega) with h4 | h5 | h6 | h7 | h8
      · have reflected := ad.2.2.2.1 0 (by omega)
        rw [show R-1-0=3 by omega,q0,q3] at reflected
        omega
      · have reflected := ad.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,q1,q3] at reflected
        omega
      · have reflected := ad.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,third,q3] at reflected
        omega
      · have center := ad.2.2.2.2 3 (by omega) (by omega)
        rw [q3] at center
        omega
      · rw [show R-4=4 by omega,lower4] at upper4one
        omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have smallFifth : (R=9 ∨ R=10) → 10≤q 4 := by
    intro small
    rcases small with h9 | h10
    · have port := upper4one
      rw [show R-4=5 by omega] at port
      change (q 4+carry q 4)/10=1 at port
      rw [lower4] at port
      omega
    · have port := upper4one
      rw [show R-4=6 by omega] at port
      have reflected := ad.2.2.2.1 4 (by omega)
      rw [show R-1-4=5 by omega] at reflected
      change (q 5+(q 4+carry q 4)/10)/10=1 at port
      rw [←reflected,lower4] at port
      omega
  have middle : R=9 → q 4%2=0 := by
    intro h9
    exact ad.2.2.2.2 4 (by omega) (by omega)
  have cut1 := accepted15915Ten[growing_next_cut] q R 0 1 a a ad
    (by omega) one low1 rfl (by rw [q0]; omega)
  have cut2 := accepted15915Ten[growing_next_cut] q R 1 a 0 ((4+9*a)%10) ad
    (by omega) one low2 upper2zero (by rw [q1]; rfl)
  have cut3 := accepted15915Ten[growing_next_cut] q R 2 0 1 6 ad
    (by omega) one lower3 upper3one (by rw [third])
  have cut4 := accepted15915Ten[growing_next_cut] q R 3 0 1 0 ad
    (by omega) one lower4 upper4one (by rw [q3])
  exact ⟨can,head,by omega,by omega,r,R,a,canR,ad,width,wideR,clockR,abit,
    next,maps,one,source,low1,rfl,low2,upper2zero,lower3,upper3one,lower4,upper4one,
    cut1,cut2,cut3,cut4,relation,smallFifth,middle⟩

end Direct196Overflow.BOneFiveNineFifteenReturn
#print axioms Direct196Overflow.BOneFiveNineFifteenReturn.previous_one_five_nine_fifteen
#print axioms Direct196Overflow.BOneFiveNineFifteenReturn.OneFiveNineFifteenEarlierAt
