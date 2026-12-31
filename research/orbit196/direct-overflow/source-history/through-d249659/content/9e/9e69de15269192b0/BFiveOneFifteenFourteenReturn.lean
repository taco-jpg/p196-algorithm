import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
The selected actual [5,1,15,14] branch has three SAME older rows:
NG[2,10,17,6], NG[1,5,8,13], then the coupled growing family
[10,4+9*a,4+9*b,9+9*c]. Original accepted mode and balance
suppliers are referenced directly. The two nongrowing maps jointly
exclude widths below12; local width12 examples remain nonempty.
No full branch exclusion or actual occurrence is asserted.
-/
namespace Direct196Overflow.BFiveOneFifteenFourteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four actual_width_five_three
    growing_four_frame growing_actual_interior_balance)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open _root_.Actual196BSecondNongrowingRootOneLowFifthContinuation
  (five_one_forward_nongrowing)
open _root_.Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted51514Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514Low[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowFifthContinuation
  let space := `Actual196BSecondNongrowingRootOneLowFifthContinuation
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514Last[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterLastRows
  let space := `Actual196TwoFourteenOuterLastRows
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem five_one_fifteen_fourteen_mode
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (head : wordPrefix (nextColumns q R) 4=[5,1,15,14]) :
    carry q R=0 := by
  exact five_one_forward_nongrowing q R ad (by omega)
    (congrArg (fun xs : List Nat => xs.getD 0 0) head)
    (congrArg (fun xs : List Nat => xs.getD 1 0) head)

private theorem two_ten_seventeen_six_mode
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (head : wordPrefix (nextColumns q R) 4=[2,10,17,6]) :
    carry q R=0 := by
  by_cases zero : carry q R=0
  · exact zero
  have one : carry q R=1 := by
    have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  obtain ⟨_source0,tail0⟩ := growing_four_frame 2 10 17 6
    (by decide) (by decide) q R ad room one head
  change OverflowTail [10,17,6] (segment q 1 3) 11 1 1 at tail0
  obtain ⟨A,a,s1,_shape1,boundA,abit,previous1,emission1,tail1⟩ :=
    accepted51514Low[overflow_uncons] tail0
  obtain ⟨r1,r1bit,reverse1⟩ := tail1.outer_carry
  obtain ⟨Aform,Alow⟩ := growing_source_balance 2 8 1 A a r1
    (by decide) (by decide) (by decide) boundA abit r1bit
    previous1 emission1 reverse1
  rw [Alow,Aform] at tail1
  obtain ⟨B,b,s2,_shape2,boundB,bbit,previous2,emission2,tail2⟩ :=
    accepted51514Low[overflow_uncons] tail1
  obtain ⟨r2,r2bit,reverse2⟩ := tail2.outer_carry
  obtain ⟨Bform,Blow,_coupled⟩ := accepted51514Last[growing_plus_nine_balance]
    8 a B b r2 abit boundB bbit r2bit previous2 emission2 reverse2
  rw [Blow,Bform] at tail2
  obtain ⟨C,c,_s3,_shape3,_boundC,cbit,previous3,emission3,_tail3⟩ :=
    accepted51514Low[overflow_uncons] tail2
  have bound := growing_output_bounds 9 b 6 C c bbit cbit previous3 emission3
  omega


private theorem nongrowing_five_one_fifteen_fourteen_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[5,1,15,14]) :
    wordPrefix q 4=[2,10,17,6] ∧
      carry q 1=0 ∧ carry q (R-1)=1 ∧
      carry q 2=1 ∧ carry q (R-2)=1 ∧
      carry q 3=1 ∧ carry q (R-3)=0 ∧
      carry q 4=0 ∧ carry q (R-4)=1 := by
  have y0 : nextColumns q R 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted51514Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=1 at far1
  have cell1 := accepted51514Ten[ng_cell] q R 1 0 1 1 ad (by omega) zero low1
    far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=10 at source1
  change carry q 2=1 at low2
  change carry q (R-2)=1 at far2
  have cell2 := accepted51514Ten[ng_cell] q R 2 1 1 15 ad (by omega) zero low2
    far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=17 at source2
  change carry q 3=1 at low3
  change carry q (R-3)=0 at far3
  have cell3 := accepted51514Ten[ng_cell] q R 3 1 0 14 ad (by omega) zero low3
    far3 y3
  obtain ⟨source3,far4,low4⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=6 at source3
  change carry q 4=0 at low4
  change carry q (R-4)=1 at far4
  exact ⟨by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,far2,low3,far3,low4,far4⟩

private theorem nongrowing_two_ten_seventeen_six_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[2,10,17,6]) :
    wordPrefix q 4=[1,5,8,13] ∧
      carry q 1=0 ∧ carry q (R-1)=0 ∧
      carry q 2=0 ∧ carry q (R-2)=0 ∧
      carry q 3=0 ∧ carry q (R-3)=1 ∧
      carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=6 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted51514Ten[ng_cell] q R 0 0 0 2 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have cell1 := accepted51514Ten[ng_cell] q R 1 0 0 10 ad (by omega) zero low1
    far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=5 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=0 at far2
  have cell2 := accepted51514Ten[ng_cell] q R 2 0 0 17 ad (by omega) zero low2
    far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=8 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=1 at far3
  have cell3 := accepted51514Ten[ng_cell] q R 3 0 1 6 ad (by omega) zero low3
    far3 y3
  obtain ⟨source3,far4,low4⟩ := accepted51514Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=13 at source3
  change carry q 4=1 at low4
  change carry q (R-4)=0 at far4
  exact ⟨by rw [prefix_four,source0,source1,source2,source3],
    low1,far1,low2,far2,low3,far3,low4,far4⟩


private theorem growing_one_five_eight_thirteen_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (one : carry q R=1)
    (head : wordPrefix (nextColumns q R) 4=[1,5,8,13]) :
    7≤R ∧ OverflowTail [5,8,13] (segment q 1 3) 10 1 1 ∧
    ∃ a b c f : Nat,a<2 ∧ b<2 ∧ c<2 ∧ f<2 ∧
      (c=0 → b=0 ∧ f=0) ∧
      wordPrefix q 4=[10,4+9*a,4+9*b,9+9*c] ∧
      carry q 1=1 ∧ carry q (R-1)=a ∧
      carry q 2=a ∧ carry q (R-2)=b ∧
      carry q 3=b ∧ carry q (R-3)=c ∧
      carry q 4=c ∧ carry q (R-4)=f ∧
      SevenColumn.carry (9+9*c) f=c := by
  obtain ⟨source0,tail⟩ := growing_four_frame 1 5 8 13
    (by decide) (by decide) q R ad room one head
  change q 0=10 at source0
  change OverflowTail [5,8,13] (segment q 1 3) 10 1 1 at tail
  have y1 : nextColumns q R 1=5 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=8 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=13 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [source0]
  let a := carry q (R-1)
  let b := carry q (R-2)
  let c := carry q (R-3)
  let f := carry q (R-4)
  have abit : a<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
    omega
  have bbit : b<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2)
    omega
  have cbit : c<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3)
    omega
  have fbit : f<2 := by
    have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have upper1 : carry q (R-1+1)=1 := by
    rw [show R-1+1=R by omega]
    exact one
  obtain ⟨source1,low2⟩ := growing_actual_interior_balance q R 1 1 4 1
    ad (by decide) (by omega) one (by decide) (by decide) (by decide)
    source0 low1 upper1 y1
  change q 1=4+9*a at source1
  change carry q 2=a at low2
  have upper2 : carry q (R-2+1)=a := by
    rw [show R-2+1=R-1 by omega]
  obtain ⟨source2,low3⟩ := growing_actual_interior_balance q R 2 4 4 a
    ad (by decide) (by omega) one (by decide) (by decide) abit
    source1 low2 upper2 y2
  change q 2=4+9*b at source2
  change carry q 3=b at low3
  have emission3 := accepted51514Ten[growing_emission]
    q R 3 ad (by decide) (by omega) one
  rw [y3,source2,low3] at emission3
  change 4+9=lowDigit (q 3) b+lowDigit (4+9*b) c at emission3
  have previous3 : SevenColumn.carry (4+9*b) c=b := by
    have h := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    rw [source2,show R-1-2=R-3 by omega] at h
    exact h.symm
  have reverse3 : SevenColumn.carry (q 3) f=c := by
    have h := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    rw [show R-1-3=R-4 by omega] at h
    exact h.symm
  obtain ⟨source3,carry3,coupled⟩ := accepted51514Last[growing_plus_nine_balance]
    4 b (q 3) c f bbit (by have h := ad.2.2.1 3 (by omega); omega)
    cbit fbit previous3 emission3 reverse3
  have low4 : carry q 4=c := by
    change (q 3+carry q 3)/10=c
    rw [low3]
    exact carry3
  have back : SevenColumn.carry (9+9*c) f=c := by
    simpa only [source3] using reverse3
  have room7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have corners : R=4 ∨ R=5 ∨ R=6 := by omega
      rcases corners with four | five | six
      · have reflected := ad.2.2.2.1 0 (by omega)
        rw [show R-1-0=3 by omega,source0,source3] at reflected
        omega
      · have reflected := ad.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,source1,source3] at reflected
        omega
      · have reflected := ad.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,source2,source3] at reflected
        omega
  exact ⟨room7,tail,a,b,c,f,abit,bbit,cbit,fbit,coupled,
    by rw [prefix_four,source0,source1,source2,source3],
    low1,rfl,low2,rfl,low3,rfl,low4,rfl,back⟩


private theorem even_center_fifth_lower
    (E c f : Nat) (even : E%2=0) (cbit : c<2) (fbit : f<2)
    (coupled : c=0 → f=0) :
    9≤(E+c)%10+(9+9*c+f)%10 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · have f0 := coupled rfl
    subst f
    simp only [Nat.add_zero,Nat.mul_zero,Nat.reduceMod]
    omega
  · rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · have positive : 1≤(E+1)%10 := by omega
      simp only [Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      omega
    · simp only [Nat.mul_one,Nat.reduceAdd,Nat.reduceMod]
      omega

private theorem width_ten_middle_scalar
    (E c f e Y Z : Nat) (bound : E≤18)
    (cbit : c<2) (fbit : f<2) (ebit : e≤1)
    (coupled : c=0 → f=0)
    (forward : e=(E+c)/10) (reverse : f=(E+e)/10)
    (fifth : Y=(E+c)%10+(9+9*c+f)%10) (small : Y≤9)
    (center : Z=2*((E+e)%10)) :
    Y=9 ∧ Z=0 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · have f0 := coupled rfl
    subst f
    simp only [Nat.add_zero,Nat.mul_zero,Nat.reduceMod] at forward fifth
    have upper : E<10 := by omega
    rw [Nat.mod_eq_of_lt upper] at fifth
    have E0 : E=0 := by omega
    have e0 : e=0 := by rw [E0] at forward; exact forward
    have Z0 : Z=0 := by
      simpa only [E0,e0,Nat.reduceAdd,Nat.reduceMod,Nat.mul_zero] using center
    exact ⟨by omega,Z0⟩
  · rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · simp only [Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at fifth
      have upper : E+1<10 := by omega
      rw [Nat.mod_eq_of_lt upper] at fifth
      have E0 : E=0 := by omega
      have e0 : e=0 := by rw [E0] at forward; exact forward
      have Z0 : Z=0 := by
        simpa only [E0,e0,Nat.reduceAdd,Nat.reduceMod,Nat.mul_zero] using center
      exact ⟨by omega,Z0⟩
    · simp only [Nat.mul_one,Nat.reduceAdd,Nat.reduceMod] at fifth
      have lower : 9≤E := by omega
      have e1 : e=1 := by omega
      have reconstruction := Nat.mod_add_div (E+1) 10
      have E9 : E=9 := by omega
      have Z0 : Z=0 := by
        simpa only [E9,e1,Nat.reduceAdd,Nat.reduceMod,Nat.mul_zero] using center
      exact ⟨by omega,Z0⟩


private theorem three_rows_force_oldest_width
    (q v u : Nat → Nat) (n W c f : Nat)
    (adQ : Admissible W q) (adV : Admissible n v) (adU : Admissible n u)
    (width : W+1=n) (room : 7≤W)
    (one : carry q W=1) (zeroV : carry v n=0)
    (mapV : ∀ i,i<n → nextColumns q W i=v i)
    (mapU : ∀ i,i<n → nextColumns v n i=u i)
    (cbit : c<2) (fbit : f<2) (coupled : c=0 → f=0)
    (source3 : q 3=9+9*c)
    (qlow4 : carry q 4=c) (qfar4 : carry q (W-4)=f)
    (vlow4 : carry v 4=1) (vfar4 : carry v (n-4)=0)
    (ulow4 : carry u 4=0) (ufar4 : carry u (n-4)=1) :
    11≤W := by
  have v4 : v 4=(q 4+c)%10+(9+9*c+f)%10 := by
    have h := accepted51514Ten[growing_emission] q W 4 adQ
      (by decide) (by omega) one
    rw [qlow4,source3,qfar4] at h
    exact (mapV 4 (by omega)).symm.trans h
  by_cases wide : 11≤W
  · exact wide
  have corners : W=7 ∨ W=8 ∨ W=9 ∨ W=10 := by omega
  rcases corners with seven | eight | nine | ten
  · rw [show n-4=4 by omega,vlow4] at vfar4
    omega
  · have reflected := adQ.2.2.2.1 3 (by omega)
    rw [show W-1-3=4 by omega] at reflected
    have q4 : q 4=9+9*c := reflected.symm.trans source3
    have fc : f=c := by
      rw [show W-4=4 by omega,qlow4] at qfar4
      exact qfar4.symm
    have v4high : v 4=18 := by
      rw [q4,fc] at v4
      rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod] at v4 <;> exact v4
    rw [show n-4=5 by omega] at vfar4
    change (v 4+carry v 4)/10=0 at vfar4
    rw [v4high,vlow4] at vfar4
    omega
  · have even := adQ.2.2.2.2 4 (by omega) (by omega)
    have lower : 9≤v 4 := by
      rw [v4]
      exact even_center_fifth_lower (q 4) c f even cbit fbit coupled
    have upper := adV.2.2.1 4 (by omega)
    have reflected := adV.2.2.2.1 4 (by omega)
    rw [show n-1-4=5 by omega] at reflected
    have v5 : v 5=v 4 := reflected.symm
    have low5 : carry v 5=1 := by
      change (v 4+carry v 4)/10=1
      rw [vlow4]
      omega
    rw [show n-4=6 by omega] at vfar4
    change (v 5+carry v 5)/10=0 at vfar4
    rw [v5,low5] at vfar4
    omega
  · have reflected := adQ.2.2.2.1 4 (by omega)
    rw [show W-1-4=5 by omega] at reflected
    have q5 : q 5=q 4 := reflected.symm
    have ebit := carry_bounded q W adQ.2.2.1 5 (by omega)
    have forward : carry q 5=(q 4+c)/10 := by
      change (q 4+carry q 4)/10=(q 4+c)/10
      rw [qlow4]
    have reverse : f=(q 4+carry q 5)/10 := by
      rw [show W-4=6 by omega] at qfar4
      change (q 5+carry q 5)/10=f at qfar4
      rw [q5] at qfar4
      exact qfar4.symm
    have v5 : v 5=2*((q 4+carry q 5)%10) := by
      have h := accepted51514Ten[growing_emission] q W 5 adQ
        (by decide) (by omega) one
      rw [q5,show W-5=5 by omega] at h
      have result := (mapV 5 (by omega)).symm.trans h
      omega
    have reverseV := (folded_carry_transition v n 4 (by omega) adV.2.2.2.1).2
    rw [vfar4] at reverseV
    have small : v 4≤9 := by omega
    obtain ⟨v4nine,v5zero⟩ := width_ten_middle_scalar
      (q 4) c f (carry q 5) (v 4) (v 5)
      (adQ.2.2.1 4 (by omega)) cbit fbit ebit coupled
      forward reverse v4 small v5
    have lowV5 : carry v 5=1 := by
      change (v 4+carry v 4)/10=1
      rw [v4nine,vlow4]
    have farV5 : carry v (n-5)=0 := by
      rw [v4nine,show n-1-4=n-5 by omega] at reverseV
      omega
    have u4 : u 4=9 := by
      have h := folded_emission_no_overflow v n 4 (by omega) adV.2.2.2.1 zeroV
      rw [v4nine,vlow4,show n-1-4=n-5 by omega,farV5] at h
      exact (mapU 4 (by omega)).symm.trans h
    have u5 : u 5=2 := by
      have h := folded_emission_no_overflow v n 5 (by omega) adV.2.2.2.1 zeroV
      rw [v5zero,lowV5,show n-1-5=5 by omega,lowV5] at h
      exact (mapU 5 (by omega)).symm.trans h
    have reflectedU := adU.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,u4] at reflectedU
    have u6 : u 6=9 := reflectedU.symm
    rw [show n-4=7 by omega] at ufar4
    change (u 6+(u 5+(u 4+carry u 4)/10)/10)/10=1 at ufar4
    rw [u6,u5,u4,ulow4] at ufar4
    omega


def FiveOneFifteenFourteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[5,1,15,14] ∧
  12≤n ∧ 6≤t ∧ ∃ (u v w : Nat → Nat) (W a b c f : Nat),
    Canonical (orbit 196 (t-1)) u n ∧
    Admissible n (columnSum u n) ∧
    Canonical (orbit 196 (t-2)) v n ∧
    Admissible n (columnSum v n) ∧
    Canonical (orbit 196 (t-3)) w W ∧
    Admissible W (columnSum w W) ∧
    11≤W ∧
    3≤t-3 ∧
    W+1=n ∧
    nextWidth (columnSum u n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum u n) n i=columnSum d n i) ∧
    carry (columnSum u n) n=0 ∧
    NoOverflow [5,1,15,14] (wordPrefix (columnSum u n) 4) 0 0 ∧
    wordPrefix (columnSum u n) 4=[2,10,17,6] ∧
    carry (columnSum u n) 1=0 ∧
    carry (columnSum u n) (n-1)=1 ∧
    carry (columnSum u n) 2=1 ∧
    carry (columnSum u n) (n-2)=1 ∧
    carry (columnSum u n) 3=1 ∧
    carry (columnSum u n) (n-3)=0 ∧
    carry (columnSum u n) 4=0 ∧
    carry (columnSum u n) (n-4)=1 ∧
    actualState n (columnSum u n) 1=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum u n) 2=⟨0,1,1,-1,true⟩ ∧
    actualState n (columnSum u n) 3=⟨0,1,0,-1,true⟩ ∧
    actualState n (columnSum u n) 4=⟨0,0,1,-1,true⟩ ∧
    nextWidth (columnSum v n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum v n) n i=columnSum u n i) ∧
    carry (columnSum v n) n=0 ∧
    NoOverflow [2,10,17,6] (wordPrefix (columnSum v n) 4) 0 0 ∧
    wordPrefix (columnSum v n) 4=[1,5,8,13] ∧
    carry (columnSum v n) 1=0 ∧
    carry (columnSum v n) (n-1)=0 ∧
    carry (columnSum v n) 2=0 ∧
    carry (columnSum v n) (n-2)=0 ∧
    carry (columnSum v n) 3=0 ∧
    carry (columnSum v n) (n-3)=1 ∧
    carry (columnSum v n) 4=1 ∧
    carry (columnSum v n) (n-4)=0 ∧
    actualState n (columnSum v n) 1=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum v n) 2=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum v n) 3=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum v n) 4=⟨0,1,0,-1,true⟩ ∧
    nextWidth (columnSum w W) W=n ∧
    (∀ i,i<n → nextColumns (columnSum w W) W i=columnSum v n i) ∧
    carry (columnSum w W) W=1 ∧
    OverflowTail [5,8,13] (segment (columnSum w W) 1 3) 10 1 1 ∧
    a<2 ∧
    b<2 ∧
    c<2 ∧
    f<2 ∧
    (c=0 → b=0 ∧ f=0) ∧
    wordPrefix (columnSum w W) 4=[10,4+9*a,4+9*b,9+9*c] ∧
    carry (columnSum w W) 1=1 ∧
    carry (columnSum w W) (W-1)=a ∧
    carry (columnSum w W) 2=a ∧
    carry (columnSum w W) (W-2)=b ∧
    carry (columnSum w W) 3=b ∧
    carry (columnSum w W) (W-3)=c ∧
    carry (columnSum w W) 4=c ∧
    carry (columnSum w W) (W-4)=f ∧
    SevenColumn.carry (9+9*c) f=c ∧
    actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState W (columnSum w W) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
    actualState W (columnSum w W) 3=⟨1,b,c,Int.ofNat ((4+9*b+c)%10),true⟩ ∧
    actualState W (columnSum w W) 4=⟨1,c,f,Int.ofNat ((9+9*c+f)%10),true⟩



theorem previous_five_one_fifteen_fourteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) :
    FiveOneFifteenFourteenEarlierAt t n d := by
  have head3 := first_three_of_four (columnSum d n) 5 1 15 14 head
  have room5 := accepted51514Ten[actual_room_five_of_three]
    t n 5 1 15 d can head3 (by decide) (by decide)
  obtain ⟨u,U,canU,widthU,nextU,mapU,zeroU,noU⟩ :=
    actual_nongrowing_four_relation t n 5 1 15 14 d room5 can head
      five_one_fifteen_fourteen_mode
  subst U
  have adU : Admissible n (columnSum u n) := canonical_admissible _ _ _ canU
  have imageU := (image_four (columnSum u n) n n d (by omega) mapU).trans head
  obtain ⟨sourceU,low1U,far1U,low2U,far2U,low3U,far3U,low4U,far4U⟩ :=
    nongrowing_five_one_fifteen_fourteen_ports (columnSum u n) n adU
      (by omega) zeroU imageU
  obtain ⟨v,V,canV,widthV,nextV,mapV,zeroV,noV⟩ :=
    actual_nongrowing_four_relation (t-1) n 2 10 17 6 u room5 canU sourceU
      two_ten_seventeen_six_mode
  subst V
  have canVFixed : Canonical (orbit 196 (t-2)) v n := by
    simpa only [show t-1-1=t-2 by omega] using canV
  have adV : Admissible n (columnSum v n) := canonical_admissible _ _ _ canVFixed
  have imageV := (image_four (columnSum v n) n n u (by omega) mapV).trans sourceU
  obtain ⟨sourceV,low1V,far1V,low2V,far2V,low3V,far3V,low4V,far4V⟩ :=
    nongrowing_two_ten_seventeen_six_ports (columnSum v n) n adV
      (by omega) zeroV imageV
  have clockV := actual_width_five_three (t-2) n v room5 canVFixed
  have headV0 : columnSum v n 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceV
  obtain ⟨w,W,canW,nextW,mapW,oneW⟩ :=
    actual_head_one_growing_predecessor (t-2) n v
      (by omega) (by omega) canVFixed headV0
  let q := columnSum w W
  have adW : Admissible W q := canonical_admissible _ _ _ canW
  change nextWidth q W=n at nextW
  change carry q W=1 at oneW
  have maximum : nextWidth q W≤W+1 := by
    unfold nextWidth
    split <;> omega
  have roomW4 : 4≤W := by omega
  have imageW := (image_four q W n v (by omega) mapW).trans sourceV
  obtain ⟨roomW7,tail,a,b,c,f,abit,bbit,cbit,fbit,coupled,
      sourceW,low1W,far1W,low2W,far2W,low3W,far3W,low4W,far4W,backW⟩ :=
    growing_one_five_eight_thirteen_ports q W adW roomW4 oneW imageW
  have widthW : W+1=n := by
    simpa only [nextWidth,oneW,if_neg (by decide : ¬(1:Nat)=0)] using nextW
  have canWFixed : Canonical (orbit 196 (t-3)) w W := by
    simpa only [show t-2-1=t-3 by omega] using canW
  have clockW := actual_width_five_three (t-3) W w (by omega) canWFixed
  have source0W : q 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceW
  have source1W : q 1=4+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceW
  have source2W : q 2=4+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) sourceW
  have source3W : q 3=9+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) sourceW
  have roomW11 := three_rows_force_oldest_width q (columnSum v n)
    (columnSum u n) n W c f adW adV adU widthW roomW7 oneW zeroV
    mapW mapV cbit fbit (fun h => (coupled h).2)
    source3W low4W far4W low4V far4V low4U far4U
  have cut1U := accepted51514Ten[nongrowing_next_cut]
    (columnSum u n) n 0 0 1 zeroU low1U far1U
  have cut2U := accepted51514Ten[nongrowing_next_cut]
    (columnSum u n) n 1 1 1 zeroU low2U far2U
  have cut3U := accepted51514Ten[nongrowing_next_cut]
    (columnSum u n) n 2 1 0 zeroU low3U far3U
  have cut4U := accepted51514Ten[nongrowing_next_cut]
    (columnSum u n) n 3 0 1 zeroU low4U far4U
  have cut1V := accepted51514Ten[nongrowing_next_cut]
    (columnSum v n) n 0 0 0 zeroV low1V far1V
  have cut2V := accepted51514Ten[nongrowing_next_cut]
    (columnSum v n) n 1 0 0 zeroV low2V far2V
  have cut3V := accepted51514Ten[nongrowing_next_cut]
    (columnSum v n) n 2 0 1 zeroV low3V far3V
  have cut4V := accepted51514Ten[nongrowing_next_cut]
    (columnSum v n) n 3 1 0 zeroV low4V far4V
  have cut1W := accepted51514Ten[growing_next_cut]
    q W 0 1 a a adW (by omega) oneW low1W far1W
    (by rw [source0W]; omega)
  have cut2W := accepted51514Ten[growing_next_cut]
    q W 1 a b ((4+9*a+b)%10) adW (by omega) oneW low2W far2W
    (by rw [source1W])
  have cut3W := accepted51514Ten[growing_next_cut]
    q W 2 b c ((4+9*b+c)%10) adW (by omega) oneW low3W far3W
    (by rw [source2W])
  have cut4W := accepted51514Ten[growing_next_cut]
    q W 3 c f ((9+9*c+f)%10) adW (by omega) oneW low4W far4W
    (by rw [source3W])
  exact ⟨can,head,by omega,by omega,u,v,w,W,a,b,c,f,
    canU,adU,canVFixed,adV,canWFixed,adW,
    roomW11,clockW,widthW,nextU,mapU,zeroU,
    noU,sourceU,low1U,far1U,low2U,far2U,
    low3U,far3U,low4U,far4U,cut1U,cut2U,
    cut3U,cut4U,nextV,mapV,zeroV,noV,
    sourceV,low1V,far1V,low2V,far2V,low3V,
    far3V,low4V,far4V,cut1V,cut2V,cut3V,
    cut4V,nextW,mapW,oneW,tail,abit,
    bbit,cbit,fbit,coupled,sourceW,low1W,
    far1W,low2W,far2W,low3W,far3W,low4W,
    far4W,backW,cut1W,cut2W,cut3W,cut4W⟩

end Direct196Overflow.BFiveOneFifteenFourteenReturn

#print axioms Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt
#print axioms Direct196Overflow.BFiveOneFifteenFourteenReturn.previous_five_one_fifteen_fourteen
