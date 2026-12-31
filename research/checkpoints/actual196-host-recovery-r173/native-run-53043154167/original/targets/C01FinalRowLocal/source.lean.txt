import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode

/-! SOURCE_ONLY_UNCOMPILED. Continued exact local relations for the SAME
actual C01 final row. Original carry relations and both nine branches remain. -/
namespace P196.Actual196NongrowthAdjacency.C01FinalRowLocal
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nine_zero_one_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 9=lowDigit A 0+lowDigit A z) :
    (A=9 ∧ z=1 ∧ SevenColumn.carry A 0=0) ∨
    (A=14 ∧ z=1 ∧ SevenColumn.carry A 0=1) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem nine_one_one_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 9=lowDigit A 1+lowDigit A z) :
    A=14 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem eighteen_one_zero_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=0)
    (emit : 18=lowDigit A 1+lowDigit A z) :
    A=8 ∧ z=1 ∧ SevenColumn.carry A 1=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem eighteen_one_one_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=1)
    (emit : 18=lowDigit A 1+lowDigit A z) :
    A=18 ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem final_row_growing_dead
    (s : List Nat) (tail : OverflowTail [4,9,9,10,18] s 9 0 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  have aOne : a=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have valueA : A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [valueA] at third reverseA
  rw [aOne] at reverseA
  change 9=lowDigit B 1+lowDigit 14 b at third
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨valueB,lowerB⟩ := growing_source_balance 5 4 1 B b c
    (by decide) (by decide) (by decide) hB hb hc reverseA third reverseB
  rw [valueA] at fourth
  change 9=lowDigit C (SevenColumn.carry B 1)+lowDigit B c at fourth
  rw [lowerB,valueB] at fourth
  rw [valueB] at reverseB
  obtain ⟨D,d,_s4,_list4,hD,hd,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨valueC,lowerC⟩ := growing_source_balance 4 5 b C c d
    (by decide) (by decide) hb hC hc hd reverseB fourth reverseC
  rw [valueA] at fifth
  change 10=lowDigit D (SevenColumn.carry C (SevenColumn.carry B 1))+lowDigit C d at fifth
  rw [lowerB,lowerC,valueC] at fifth
  rw [valueC] at reverseC
  obtain ⟨E,e,_s5,_list5,_hE,he,reverseD,sixth,_tail5⟩ := overflow_uncons tail4
  obtain ⟨valueD,lowerD⟩ := growing_source_balance 5 5 c D d e
    (by decide) (by decide) hc hD hd he reverseC fifth reverseD
  rw [valueA] at sixth
  change 18=lowDigit E (SevenColumn.carry D (SevenColumn.carry C (SevenColumn.carry B 1)))+lowDigit D e at sixth
  rw [lowerB,lowerC,lowerD,valueD] at sixth
  rw [valueD] at reverseD
  have bounds := growing_output_bounds 5 d 18 E e
    hd he reverseD sixth
  omega

theorem final_row_nongrowing_sources
    (s : List Nat) (no : NoOverflow [10,4,9,9,10,18] s 0 0) :
    s=[5,2,4,9,15,8] ∨ s=[5,2,4,14,14,18] := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 10 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=5 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 4 A2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=2 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nine_zero_ports A3 z3 bound3 bit3 rev3 emit3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  rcases nine_zero_one_ports A4 z4 bound4 bit4 rev4 emit4 with
    ⟨value4,upper4,lower4⟩ | ⟨value4,upper4,lower4⟩
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 10 A5 0 1 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=15 at value5
    change z5=0 at upper5
    change SevenColumn.carry A5 0=1 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := eighteen_one_zero_ports A6 z6 bound6 bit6 rev6 emit6
    rw [lower6,upper6] at tail6
    apply Or.inl
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 10 A5 1 1 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=14 at value5
    change z5=1 at upper5
    change SevenColumn.carry A5 1=1 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := eighteen_one_one_ports A6 z6 bound6 bit6 rev6 emit6
    rw [lower6,upper6] at tail6
    apply Or.inr
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem second_arm_nongrowing_dead
    (s : List Nat) (no : NoOverflow [5,2,4,14,14,18] s 0 0) : False := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 5 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=2 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 2 A2 0 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=11 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 4 A3 1 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=1 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=0 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := nongrowing_inverse_unique 14 A4 0 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 rev4 emit4
  change A4=17 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 0=1 at lower4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 14 A5 1 0 z5
    (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
  change A5=6 at value5
  change z5=1 at upper5
  change SevenColumn.carry A5 1=0 at lower5
  rw [lower5,upper5] at tail5
  obtain ⟨A6,z6,_s6,_list6,bound6,bit6,rev6,emit6,_tail6⟩ := nongrowing_uncons tail5
  exact c01NeutralPrivate[eighteen_low_zero_high_one_impossible]
    A6 z6 bound6 bit6 rev6 emit6

theorem first_arm_nongrowing_sources
    (s : List Nat) (no : NoOverflow [5,2,4,9,15,8] s 0 0) :
    s=[2,11,1,9,17,13] ∨ s=[2,11,1,14,17,3] := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 5 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=2 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 2 A2 0 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=11 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 4 A3 1 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=1 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=0 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  rcases nine_zero_one_ports A4 z4 bound4 bit4 rev4 emit4 with
    ⟨value4,upper4,lower4⟩ | ⟨value4,upper4,lower4⟩
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 15 A5 0 1 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=17 at value5
    change z5=1 at upper5
    change SevenColumn.carry A5 0=1 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 8 A6 1 1 z6
      (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
    change A6=13 at value6
    change z6=1 at upper6
    change SevenColumn.carry A6 1=1 at lower6
    rw [lower6,upper6] at tail6
    apply Or.inl
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 15 A5 1 1 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=17 at value5
    change z5=0 at upper5
    change SevenColumn.carry A5 1=1 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 8 A6 1 0 z6
      (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
    change A6=3 at value6
    change z6=1 at upper6
    change SevenColumn.carry A6 1=0 at lower6
    rw [lower6,upper6] at tail6
    apply Or.inr
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem middle_nine_nongrowing_source
    (s : List Nat) (no : NoOverflow [2,11,1,9,17,13] s 0 0) :
    s=[1,5,10,14,8,6] := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 2 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=1 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 11 A2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=5 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 1 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=10 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := nine_one_one_ports A4 z4 bound4 bit4 rev4 emit4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 17 A5 1 0 z5
    (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
  change A5=8 at value5
  change z5=0 at upper5
  change SevenColumn.carry A5 1=0 at lower5
  rw [lower5,upper5] at tail5
  obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 13 A6 0 0 z6
    (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
  change A6=6 at value6
  change z6=1 at upper6
  change SevenColumn.carry A6 0=0 at lower6
  rw [lower6,upper6] at tail6
  cases tail6
  rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem middle_fourteen_nongrowing_source
    (s : List Nat) (no : NoOverflow [2,11,1,14,17,3] s 0 0) :
    s=[1,5,10,16,18,1] := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 2 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=1 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 11 A2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=5 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 1 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=10 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := nongrowing_inverse_unique 14 A4 1 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 rev4 emit4
  change A4=16 at value4
  change z4=1 at upper4
  change SevenColumn.carry A4 1=1 at lower4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 17 A5 1 1 z5
    (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
  change A5=18 at value5
  change z5=0 at upper5
  change SevenColumn.carry A5 1=1 at lower5
  rw [lower5,upper5] at tail5
  obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 3 A6 1 0 z6
    (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
  change A6=1 at value6
  change z6=0 at upper6
  change SevenColumn.carry A6 1=0 at lower6
  rw [lower6,upper6] at tail6
  cases tail6
  rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

private theorem growing_five_ten_prefix
    (A B a b c : Nat) (hA : A<19) (hB : B<19)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (outer : SevenColumn.carry 10 a=1)
    (second : 5=lowDigit A 1+lowDigit 10 a)
    (reverseA : SevenColumn.carry A b=a)
    (third : 10=lowDigit B (SevenColumn.carry A 1)+lowDigit A b)
    (reverseB : SevenColumn.carry B c=b) :
    A=4+9*a ∧ B=6+9*b ∧
    SevenColumn.carry A 1=a ∧ SevenColumn.carry B a=b := by
  obtain ⟨valueA,lowerA⟩ := growing_source_balance 1 4 1 A a b
    (by decide) (by decide) (by decide) hA ha hb outer second reverseA
  rw [lowerA,valueA] at third
  rw [valueA] at reverseA
  obtain ⟨valueB,lowerB⟩ := growing_source_balance 4 6 a B b c
    (by decide) (by decide) ha hB hb hc reverseA third reverseB
  exact ⟨valueA,valueB,lowerA,lowerB⟩

private theorem sixteen_after_six
    (C b c : Nat) (hC : C<19) (hb : b<2) (hc : c<2)
    (emit : 16=lowDigit C b+lowDigit (6+9*b) c) :
    b=0 ∧ C=9 ∧ c=1 := by
  rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
  · rw [bZero] at emit
    simp only [SevenColumn.lowDigit] at emit
    refine ⟨bZero,?_,?_⟩ <;> omega
  · rw [bOne] at emit
    simp only [SevenColumn.lowDigit] at emit
    omega

theorem middle_fourteen_growing_dead
    (s : List Nat) (tail : OverflowTail [5,10,16,18,1] s 10 1 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨_valueA,valueB,lowerA,lowerB⟩ :=
    growing_five_ten_prefix A B a b c hA hB ha hb hc outer second reverseA third reverseB
  rw [lowerA,lowerB,valueB] at fourth
  obtain ⟨bZero,valueC,cOne⟩ := sixteen_after_six C b c hC hb hc fourth
  rw [lowerA,lowerB,bZero,valueC,cOne] at tail3
  change OverflowTail [18,1] s3 9 0 1 at tail3
  obtain ⟨D,d,_s4,_list4,_hD,hd,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have dOne : d=1 := by
    simp only [SevenColumn.carry] at reverseC
    omega
  rw [dOne] at fifth
  have digitBound : lowDigit D 0<10 := Nat.mod_lt _ (by decide)
  change 18=lowDigit D 0+0 at fifth
  omega

private theorem eight_after_eight
    (D c d e : Nat) (hD : D<19) (hc : c<2) (hd : d<2) (he : e<2)
    (emit : 8=lowDigit D c+lowDigit (8+9*c) d)
    (reverseD : SevenColumn.carry D e=d) :
    (D=0 ∧ d=0 ∧ SevenColumn.carry D c=0) ∨
    (c=1 ∧ D=9 ∧ d=1 ∧ SevenColumn.carry D c=1) := by
  rcases (show c=0 ∨ c=1 by omega) with cZero | cOne
  · rw [cZero] at emit
    rcases (show d=0 ∨ d=1 by omega) with dZero | dOne
    · rw [dZero] at emit reverseD
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseD emit
      have valueD : D=0 := by omega
      apply Or.inl
      refine ⟨valueD,dZero,?_⟩
      rw [valueD,cZero]
      decide
    · rw [dOne] at emit
      simp only [SevenColumn.lowDigit] at emit
      omega
  · rw [cOne] at emit
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseD emit
    rcases (show d=0 ∨ d=1 by omega) with dZero | dOne
    · have valueD : D=0 := by omega
      apply Or.inl
      refine ⟨valueD,dZero,?_⟩
      rw [valueD,cOne]
      decide
    · have valueD : D=9 := by omega
      apply Or.inr
      refine ⟨cOne,valueD,dOne,?_⟩
      rw [valueD,cOne]
      decide

private theorem six_after_zero
    (E e f : Nat) (hE : E<19) (he : e<2) (hf : f<2)
    (emit : 6=lowDigit E 0+lowDigit 0 e)
    (reverseE : SevenColumn.carry E f=e) : E=6+9*e := by
  rcases (show e=0 ∨ e=1 by omega) with eZero | eOne
  · rw [eZero] at emit reverseE
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at emit reverseE
    omega
  · rw [eOne] at emit reverseE
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at emit reverseE
    omega

private theorem six_after_nine
    (E e f : Nat) (hE : E<19) (he : e<2) (hf : f<2)
    (reverseNine : SevenColumn.carry 9 e=1)
    (emit : 6=lowDigit E 1+lowDigit 9 e)
    (reverseE : SevenColumn.carry E f=e) : E=15 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseNine emit reverseE
  omega

theorem middle_nine_growing_sources
    (s : List Nat) (tail : OverflowTail [5,10,14,8,6] s 10 1 1) :
    (∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
      s=[4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ s=[4+9*a,6+9*b,17,9,15]) := by
  obtain ⟨A,a,s1,list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,s2,list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,s3,list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨valueA,valueB,lowerA,lowerB⟩ :=
    growing_five_ten_prefix A B a b c hA hB ha hb hc outer second reverseA third reverseB
  rw [lowerA,lowerB,valueB] at fourth
  rw [valueB] at reverseB
  obtain ⟨D,d,s4,list4,hD,hd,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨valueC,lowerC⟩ := growing_source_balance 6 8 b C c d
    (by decide) (by decide) hb hC hc hd reverseB fourth reverseC
  rw [lowerA,lowerB,lowerC,valueC] at fifth
  obtain ⟨E,e,s5,list5,hE,he,reverseD,sixth,tail5⟩ := overflow_uncons tail4
  obtain ⟨f,hf,reverseE⟩ := tail5.outer_carry
  rcases eight_after_eight D c d e hD hc hd he fifth reverseD with
    ⟨valueD,dZero,lowerD⟩ | ⟨cOne,valueD,dOne,lowerD⟩
  · rw [lowerA,lowerB,lowerC,lowerD,valueD] at sixth
    have valueE := six_after_zero E e f hE he hf sixth reverseE
    apply Or.inl
    refine ⟨a,b,c,e,ha,hb,hc,he,?_⟩
    cases tail5
    rw [list1,list2,list3,list4,list5,valueA,valueB,valueC,valueD,valueE]
  · rw [valueD,dOne] at reverseD
    rw [lowerA,lowerB,lowerC,lowerD,valueD] at sixth
    have valueE := six_after_nine E e f hE he hf reverseD sixth reverseE
    have Cvalue : C=17 := by omega
    apply Or.inr
    refine ⟨a,b,ha,hb,?_⟩
    cases tail5
    rw [list1,list2,list3,list4,list5,valueA,valueB,Cvalue,valueD,valueE]

#print axioms final_row_growing_dead
#print axioms final_row_nongrowing_sources
#print axioms second_arm_nongrowing_dead
#print axioms first_arm_nongrowing_sources
#print axioms middle_nine_nongrowing_source
#print axioms middle_fourteen_nongrowing_source
#print axioms middle_fourteen_growing_dead
#print axioms middle_nine_growing_sources
end P196.Actual196NongrowthAdjacency.C01FinalRowLocal
