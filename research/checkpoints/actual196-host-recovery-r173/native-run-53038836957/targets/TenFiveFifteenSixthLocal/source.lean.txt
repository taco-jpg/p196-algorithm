import P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode

/-! SOURCE_ONLY_UNCOMPILED. Exact local six-column relations for the retained
C01 actual-history branch. Both coefficient-nine source alternatives remain.
Every step uses the original NoOverflow/OverflowTail relation. -/
namespace P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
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

private theorem nine_one_zero_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=0)
    (emit : 9=lowDigit A 1+lowDigit A z) :
    (A=4 ∧ z=0 ∧ SevenColumn.carry A 1=0) ∨
    (A=9 ∧ z=0 ∧ SevenColumn.carry A 1=1) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem eighteen_zero_ports
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (rev : SevenColumn.carry A z=0)
    (emit : 18=lowDigit A 0+lowDigit A z) :
    A=9 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem c01_nongrowing_six_sources
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [10,5,15,17,9,7+n] s 0 0) :
    s=[5,2,17,18,4,3+n] ∨ s=[5,2,17,18,9,3] := by
  obtain ⟨A1,z1,s1,list1,bound1,bit1,rev1,emit1,tail1⟩ := nongrowing_uncons no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique 10 A1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 rev1 emit1
  change A1=5 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,bound2,bit2,rev2,emit2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique 5 A2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 rev2 emit2
  change A2=2 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,bound3,bit3,rev3,emit3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 15 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=17 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := nongrowing_inverse_unique 17 A4 1 1 z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 rev4 emit4
  change A4=18 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 1=1 at lower4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  rcases nine_one_zero_ports A5 z5 bound5 bit5 rev5 emit5 with
    ⟨value5,upper5,lower5⟩ | ⟨value5,upper5,lower5⟩
  · rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6raw,_upper6,_lower6⟩ := nongrowing_inverse_unique (7+n) A6 0 0 z6
      (by omega) (by omega) (by omega) bound6 (by decide) bit6 rev6 emit6
    have value6 : A6=3+n := by omega
    apply Or.inl
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]
  · rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6raw,_upper6,_lower6⟩ := nongrowing_inverse_unique (7+n) A6 1 0 z6
      (by omega) (by omega) (by omega) bound6 (by decide) bit6 rev6 emit6
    have value6 : A6=3 := by omega
    apply Or.inr
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem first_arm_nongrowing_source
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [5,2,17,18,4,3+n] s 0 0) :
    s=[2,11,8,9,2,1+n] := by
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
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 17 A3 1 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=8 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 1=0 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := eighteen_zero_ports A4 z4 bound4 bit4 rev4 emit4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 4 A5 0 0 z5
    (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
  change A5=2 at value5
  change z5=0 at upper5
  change SevenColumn.carry A5 0=0 at lower5
  rw [lower5,upper5] at tail5
  obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨value6raw,_upper6,_lower6⟩ := nongrowing_inverse_unique (3+n) A6 0 0 z6
    (by omega) (by omega) (by omega) bound6 (by decide) bit6 rev6 emit6
  have value6 : A6=1+n := by omega
  cases tail6
  rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem second_arm_nongrowing_source
    (s : List Nat) (no : NoOverflow [5,2,17,18,9,3] s 0 0) :
    s=[2,11,8,9,4,11] := by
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
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 17 A3 1 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=8 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 1=0 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨value4,upper4,lower4⟩ := eighteen_zero_ports A4 z4 bound4 bit4 rev4 emit4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨value5,upper5,lower5⟩ := nine_zero_ports A5 z5 bound5 bit5 rev5 emit5
  rw [lower5,upper5] at tail5
  obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
  obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 3 A6 0 1 z6
    (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
  change A6=11 at value6
  change z6=1 at upper6
  change SevenColumn.carry A6 0=1 at lower6
  rw [lower6,upper6] at tail6
  cases tail6
  rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem first_middle_nongrowing_sources
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [2,11,8,9,2,1+n] s 0 0) :
    s=[1,5,14,4,1,n] ∨ s=[1,5,14,9,0,10+n] := by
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
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 8 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=14 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  rcases nine_one_zero_ports A4 z4 bound4 bit4 rev4 emit4 with
    ⟨value4,upper4,lower4⟩ | ⟨value4,upper4,lower4⟩
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 2 A5 0 0 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=1 at value5
    change z5=0 at upper5
    change SevenColumn.carry A5 0=0 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6raw,_upper6,_lower6⟩ := nongrowing_inverse_unique (1+n) A6 0 0 z6
      (by omega) (by omega) (by omega) bound6 (by decide) bit6 rev6 emit6
    have value6 : A6=n := by omega
    apply Or.inl
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 2 A5 1 0 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=0 at value5
    change z5=1 at upper5
    change SevenColumn.carry A5 1=0 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6raw,_upper6,_lower6⟩ := nongrowing_inverse_unique (1+n) A6 0 1 z6
      (by omega) (by omega) (by omega) bound6 (by decide) bit6 rev6 emit6
    have value6 : A6=10+n := by omega
    apply Or.inr
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]

theorem second_middle_nongrowing_sources
    (s : List Nat) (no : NoOverflow [2,11,8,9,4,11] s 0 0) :
    s=[1,5,14,4,2,5] ∨ s=[1,5,14,9,1,15] := by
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
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique 8 A3 0 1 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 rev3 emit3
  change A3=14 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,bound4,bit4,rev4,emit4,tail4⟩ := nongrowing_uncons tail3
  rcases nine_one_zero_ports A4 z4 bound4 bit4 rev4 emit4 with
    ⟨value4,upper4,lower4⟩ | ⟨value4,upper4,lower4⟩
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 4 A5 0 0 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=2 at value5
    change z5=0 at upper5
    change SevenColumn.carry A5 0=0 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 11 A6 0 0 z6
      (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
    change A6=5 at value6
    change z6=1 at upper6
    change SevenColumn.carry A6 0=0 at lower6
    rw [lower6,upper6] at tail6
    apply Or.inl
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]
  · rw [lower4,upper4] at tail4
    obtain ⟨A5,z5,s5,list5,bound5,bit5,rev5,emit5,tail5⟩ := nongrowing_uncons tail4
    obtain ⟨value5,upper5,lower5⟩ := nongrowing_inverse_unique 4 A5 1 0 z5
      (by decide) (by decide) (by decide) bound5 (by decide) bit5 rev5 emit5
    change A5=1 at value5
    change z5=1 at upper5
    change SevenColumn.carry A5 1=0 at lower5
    rw [lower5,upper5] at tail5
    obtain ⟨A6,z6,s6,list6,bound6,bit6,rev6,emit6,tail6⟩ := nongrowing_uncons tail5
    obtain ⟨value6,upper6,lower6⟩ := nongrowing_inverse_unique 11 A6 0 1 z6
      (by decide) (by decide) (by decide) bound6 (by decide) bit6 rev6 emit6
    change A6=15 at value6
    change z6=1 at upper6
    change SevenColumn.carry A6 0=1 at lower6
    rw [lower6,upper6] at tail6
    apply Or.inr
    cases tail6
    rw [list1,list2,list3,list4,list5,list6,value1,value2,value3,value4,value5,value6]


private theorem growing_five_fourteen_prefix
    (A B a b : Nat) (hA : A<19) (hB : B<19) (ha : a<2) (hb : b<2)
    (outer : SevenColumn.carry 10 a=1)
    (second : 5=lowDigit A 1+lowDigit 10 a)
    (reverseA : SevenColumn.carry A b=a)
    (third : 14=lowDigit B (SevenColumn.carry A 1)+lowDigit A b) :
    A=4 ∧ a=0 ∧ B=9 ∧ b=1 ∧ SevenColumn.carry A 1=0 := by
  obtain ⟨valueA,lowerA⟩ := growing_source_balance 1 4 1 A a b
    (by decide) (by decide) (by decide) hA ha hb outer second reverseA
  rw [lowerA,valueA] at third
  have selected : a=0 ∧ B=9 ∧ b=1 := by
    rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
    · rw [aZero] at third
      simp only [SevenColumn.lowDigit] at third
      omega
    · rw [aOne] at third
      simp only [SevenColumn.lowDigit] at third
      omega
  obtain ⟨aZero,valueB,bOne⟩ := selected
  have Avalue : A=4 := by omega
  refine ⟨Avalue,aZero,valueB,bOne,?_⟩
  rw [lowerA,aZero]

theorem growing_four_small_fifth_dead
    (V : Nat) (s : List Nat) (small : V≤2)
    (tail : OverflowTail [5,14,4,V] s 10 1 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨_valueA,_aZero,valueB,bOne,lowerA⟩ :=
    growing_five_fourteen_prefix A B a b hA hB ha hb outer second reverseA third
  rw [lowerA,valueB,bOne] at tail2
  change OverflowTail [4,V] s2 9 0 1 at tail2
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,d,_s4,_list4,_hD,hd,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have cOne : c=1 := by
    simp only [SevenColumn.carry] at reverseB
    omega
  have valueC : C=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseC fourth
    omega
  rw [valueC] at fifth
  change V=lowDigit D 1+lowDigit 14 d at fifth
  have lower : 4≤lowDigit 14 d := by
    simp only [SevenColumn.lowDigit]
    omega
  omega

private theorem growing_nine_last_bounds
    (p V : Nat) (s : List Nat) (hp : p<2)
    (tail : OverflowTail [5,14,9,p,V] s 10 1 1) :
    V≤p+10 ∧ (p=0 → 10≤V → V=10 ∧ s=[4,9,9,10,18]) := by
  obtain ⟨A,a,s1,list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,s2,list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨valueA,_aZero,valueB,bOne,lowerA⟩ :=
    growing_five_fourteen_prefix A B a b hA hB ha hb outer second reverseA third
  rw [lowerA,valueB,bOne] at tail2
  change OverflowTail [9,p,V] s2 9 0 1 at tail2
  obtain ⟨C,c,s3,list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  have cOne : c=1 := by
    simp only [SevenColumn.carry] at reverseB
    omega
  have valueC : C=9 := by
    simp only [SevenColumn.lowDigit] at fourth
    omega
  rw [valueC,cOne] at tail3
  change OverflowTail [p,V] s3 9 0 1 at tail3
  obtain ⟨D,d,s4,list4,hD,hd,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨E,e,s5,list5,hE,he,reverseD,sixth,tail5⟩ := overflow_uncons tail4
  have dOne : d=1 := by
    simp only [SevenColumn.carry] at reverseC
    omega
  have valueD : D=10+p := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseD fifth
    omega
  rw [valueD] at sixth
  have lowerD : SevenColumn.carry (10+p) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [lowerD] at sixth
  have delay : lowDigit (10+p) e=p+e := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [delay] at sixth
  have digitBound : lowDigit E 1<10 := Nat.mod_lt _ (by decide)
  have bound : V≤p+10 := by omega
  refine ⟨bound,?_⟩
  intro pZero large
  have valueV : V=10 := by omega
  have eOne : e=1 := by omega
  obtain ⟨f,hf,reverseE⟩ := tail5.outer_carry
  have valueE : E=18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseE sixth
    omega
  have Dvalue : D=10 := by omega
  refine ⟨valueV,?_⟩
  cases tail5
  rw [list1,list2,list3,list4,list5,valueA,valueB,valueC,Dvalue,valueE]

theorem growing_nine_one_fifteen_dead
    (s : List Nat) (tail : OverflowTail [5,14,9,1,15] s 10 1 1) : False := by
  have bound := (growing_nine_last_bounds 1 15 s (by decide) tail).1
  omega

theorem growing_nine_zero_sixth_selection
    (n : Nat) (s : List Nat) (_hn : n<2)
    (tail : OverflowTail [5,14,9,0,10+n] s 10 1 1) :
    n=0 ∧ s=[4,9,9,10,18] := by
  have selected := (growing_nine_last_bounds 0 (10+n) s (by decide) tail).2
    rfl (by omega)
  exact ⟨by omega,selected.2⟩

#print axioms c01_nongrowing_six_sources
#print axioms first_arm_nongrowing_source
#print axioms second_arm_nongrowing_source
#print axioms first_middle_nongrowing_sources
#print axioms second_middle_nongrowing_sources
#print axioms growing_four_small_fifth_dead
#print axioms growing_nine_one_fifteen_dead
#print axioms growing_nine_zero_sixth_selection
end P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
