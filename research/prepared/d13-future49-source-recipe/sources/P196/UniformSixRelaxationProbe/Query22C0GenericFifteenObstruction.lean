import P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix
import P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
import P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion
import P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary

/-! Generic physical M15 obstruction on the SAME arrays.
The row12 low bit is not selected. The shared two-mode prefix retains
both its zero and nine fibres. Existing M15 numerical blocks are reused
with a minimal prefix ancestor; their exact extraction is recorded
separately. The complete original low-specific sources remain unchanged.
The core's adjacent-port exclusion is explicit and is supplied by the
existing accepted physical theorem in the original35/+13 adapter. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
open Query22C0GenericDepthTwelvePrefix Query22C0LaterTailPropagation
open Query22C0OneOneSeamProjection Query22C0SurvivorSeamIntersection
open Query22C0NineTailModeIntersection Query22C0SeventeenOneLateTailProfile
open Query22C0LateSevenPost20Exclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private structure FifteenPrefixPorts (A L H : Nat → Nat → Nat) : Prop where
  prefix : PrefixProfile A L H
  coefficient1311 : A 13 11=7
  upper1312 : A 13 12≤10
  high1311 : H 13 11=0
  high1411 : H 14 11=1
  low_correlation : L 13 11+L 15 10=1


private structure FifteenDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenPrefixPorts A L H
  selected : A 14 11=15
  correlated : CorrelatedTuple A L H 15 15 1 11 7
  inlet1311 : L 13 11=1
  initial_modes :
    (A 13 12=9 ∧ L 13 12=1 ∧ A 14 12=9) ∨
    (A 13 12=10 ∧ A 14 12=L 13 12)
  coefficient1412 : A 14 12=0 ∨ A 14 12=1 ∨ A 14 12=9
  step1411 : A 15 11=5+L 14 11+(A 14 12+1)%10
  coefficient1511 : A 15 11=5 ∨ A 15 11=6 ∨ A 15 11=7
  coefficient1510 : A 15 10=14
  inlet1510 : L 15 10=0
  high1510 : H 15 10=1
  coefficient1610 : A 16 10=8
  high1610 : H 16 10=0
  step1511 : A 16 11=2*A 15 11+L 15 11+1
  range1611 : 11≤A 16 11 ∧ A 16 11≤16
  inlet1610 : L 16 10=1
  step1610 : A 17 10=2*A 15 11+L 15 11
  range1710 : 10≤A 17 10 ∧ A 17 10≤15
  step1710 : A 18 10+19=4*A 15 11+2*L 15 11+L 17 10
  range1810 : 1≤A 18 10 ∧ A 18 10≤12

private theorem fifteen_depth_twelve_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (later : LaterTailIntersection A L H)
    (one : L 18 7=1) (second : L 18 8=1)
    (correlated : CorrelatedTuple A L H 15 15 1 11 7)
    (prefix : PrefixProfile A L H) : FifteenDepthTwelveProfile A L H := by
  have selected : A 14 11=15 := correlated.1
  have ports := later.ports
  have modes : OneOneModes A L := by
    rcases later.modes with zz | zo | oz | oo
    · have zero : L 18 7=0 := zz.1
      omega
    · have zero : L 18 7=0 := zo.1
      omega
    · have zero : L 18 8=0 := oz.2.1
      omega
    · exact oo.2.2
  have carry : L 13 11+L 15 10=1 := by
    have value := prefix.coefficient1311
    rcases modes with six | eight | seven
    · have other := six.1
      omega
    · have other := eight.1
      omega
    · exact seven.2.1
  have h1311 : H 13 11=0 := by
    simpa only [prefix.coefficient1311,ports.high1310] using
      (extra.high11 13 (by decide))
  have h1411 : H 14 11=1 := by
    simpa only [selected,ports.high1410] using
      (extra.high11 14 (by decide))
  have z : FifteenPrefixPorts A L H :=
    ⟨prefix,prefix.coefficient1311,prefix.upper1312,h1311,h1411,carry⟩
  have l1311 : L 13 11=1 := by
    have step := ports.step13
    have a := z.coefficient1311
    omega
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have low13 : L 13 11=(A 13 12+L 13 12)/10 :=
    twelfth.low10 13 (by decide)
  have digits13 : A 13 12=9 ∨ A 13 12=10 := by
    have upper := z.upper1312
    omega
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  have modes :
      (A 13 12=9 ∧ L 13 12=1 ∧ A 14 12=9) ∨
      (A 13 12=10 ∧ A 14 12=L 13 12) := by
    rcases digits13 with nine | ten
    · have one : L 13 12=1 := by omega
      have next : A 14 12=9 := by
        simpa only [nine,one,z.high1311] using odd13
      exact Or.inl ⟨nine,one,next⟩
    · have rem : (10+L 13 12)%10=L 13 12 := by omega
      have next : A 14 12=L 13 12 := by
        simpa only [ten,z.high1311,rem,Nat.add_zero] using odd13
      exact Or.inr ⟨ten,next⟩
  have digits14 : A 14 12=0 ∨ A 14 12=1 ∨ A 14 12=9 := by
    rcases modes with nine | ten
    · exact Or.inr (Or.inr nine.2.2)
    · have eqn := ten.2; omega
  have bit1411 := (r.bounds 14 (by decide) 11).2.1
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have low14 : L 14 11=(A 14 12+L 14 12)/10 :=
    twelfth.low10 14 (by decide)
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have rem14 : (15+L 14 11)%10=5+L 14 11 := by omega
  have step14 : A 15 11=5+L 14 11+(A 14 12+1)%10 := by
    simpa only [selected,z.high1411,rem14] using even14
  have digits15 : A 15 11=5 ∨ A 15 11=6 ∨ A 15 11=7 := by
    rcases digits14 with zero | one | nine
    · rw [zero] at low14 step14
      change A 15 11=5+L 14 11+1 at step14
      omega
    · rw [one] at low14 step14
      change A 15 11=5+L 14 11+2 at step14
      omega
    · rw [nine] at step14
      change A 15 11=5+L 14 11 at step14
      omega
  have a1510 : A 15 10=14 := by
    have step := ports.step14
    have first := one
    omega
  have l1510 : L 15 10=0 := by have sum := z.low_correlation; omega
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have h1510 : H 15 10=1 := by
    simpa only [a1510,ports.high159] using high15
  have a1610 : A 16 10=8 := by
    simpa only [a1510,l1510] using ports.step15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have h1610 : H 16 10=0 := by
    have bit := (r.bounds 16 (by decide) 9).2.2
    omega
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bounds15 : 5≤A 15 11 ∧ A 15 11≤7 := by
    rcases digits15 with five | six | seven <;> constructor <;> omega
  have smallLow : A 15 11+L 15 11<10 := by omega
  have smallHigh : A 15 11+1<10 := by omega
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  rw [h1510,Nat.mod_eq_of_lt smallLow,Nat.mod_eq_of_lt smallHigh] at odd15
  have step15 : A 16 11=2*A 15 11+L 15 11+1 := by omega
  have range16 : 11≤A 16 11 ∧ A 16 11≤16 := by constructor <;> omega
  have bit1611 := (r.bounds 16 (by decide) 11).2.1
  have low16 : L 16 10=(A 16 11+L 16 11)/10 :=
    extra.low10 16 (by decide)
  have l1610 : L 16 10=1 := by omega
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  rw [a1610,l1610,h1610,Nat.add_zero] at even16
  change A 17 10=9+(A 16 11)%10 at even16
  have rem16 : A 16 11%10+10=A 16 11 := by omega
  have step16 : A 17 10=2*A 15 11+L 15 11 := by omega
  have range17 : 10≤A 17 10 ∧ A 17 10≤15 := by constructor <;> omega
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have rem17Low : (A 17 10+L 17 10)%10+10=A 17 10+L 17 10 := by omega
  have rem17High : (A 17 10+1)%10+10=A 17 10+1 := by omega
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  rw [correlated.2.2.1] at odd17
  have step17 : A 18 10+19=4*A 15 11+2*L 15 11+L 17 10 := by omega
  have range18 : 1≤A 18 10 ∧ A 18 10≤12 := by constructor <;> omega
  exact ⟨z,selected,correlated,l1311,modes,digits14,step14,digits15,
    a1510,l1510,h1510,a1610,h1610,step15,range16,l1610,step16,range17,step17,range18⟩

private theorem nine_tail_range (x b l s f : Nat)
    (upper : x≤12) (bitb : b≤1) (bitf : f≤1)
    (carry : l=(x+b)/10) (step : s=1+l+(x+1)%10)
    (nextCarry : 1=(s+f)/10) :
    (x=7 ∨ x=8) ∧ l=0 ∧ s=x+2 := by
  have bitl : l≤1 := by omega
  by_cases small : x≤8
  · have zero : l=0 := by omega
    have rem : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [zero,rem] at step
    exact ⟨by omega,zero,by omega⟩
  · by_cases nine : x=9
    · rw [nine] at step
      change s=1+l at step
      omega
    · have rem : (x+1)%10+10=x+1 := by omega
      omega

private structure FifteenMiddleProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenDepthTwelveProfile A L H
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  inlet198 : L 19 8=1
  coefficient207 : A 20 7=9
  high207 : H 20 7=0
  coefficient208 : A 20 8=16
  inlet207 : L 20 7=1
  coefficient217 : A 21 7=6
  inlet217 : L 21 7=0
  high216 : H 21 6=1
  coefficient227 : A 22 7=13
  inlet226 : L 22 6=1
  high226 : H 22 6=0
  coefficient236 : A 23 6=6
  left_bit : L 26 4=0
  high189 : H 18 9=1
  high198 : H 19 8=0
  inlet189 : L 18 9=0
  coefficient1511 : A 15 11=6
  inlet1511 : L 15 11=1
  coefficient1611 : A 16 11=14
  coefficient1710 : A 17 10=13
  coefficient1810 : A 18 10=7+L 17 10
  coefficient199 : A 19 9=9+L 17 10
  zero_tail : L 17 10=0 → L 19 9=1

private theorem fifteen_middle_seam_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (p : FifteenDepthTwelveProfile A L H) : FifteenMiddleProfile A L H := by
  have a198 : A 19 8=7 := p.correlated.2.2.2.2.1
  have bit198 := (r.bounds 19 (by decide) 8).2.1
  have low197 : L 19 7=(A 19 8+L 19 8)/10 :=
    r.low 19 (by decide) 7 (by decide) (by decide)
  have l197 : L 19 7=0 := by omega
  have low196 : L 19 6=(A 19 7+L 19 7)/10 :=
    r.low 19 (by decide) 6 (by decide) (by decide)
  have l196 : L 19 6=0 := by
    simpa only [early.coefficient197,l197] using low196
  have odd196 : A 20 6=(A 19 6+L 19 6)%10+(A 19 6+H 19 5)%10 :=
    r.odd 19 (by decide) (by decide) 6 (by decide) (by decide)
  have small206 : A 20 6≤1 := by
    rw [early.coefficient196,l196] at odd196
    have bit := (r.bounds 19 (by decide) 5).2.2
    omega
  have high206 : H 20 6=(A 20 6+H 20 5)/10 :=
    r.high 20 (by decide) 6 (by decide) (by decide)
  have h206 : H 20 6=0 := by
    have bit := (r.bounds 20 (by decide) 5).2.2
    omega
  have odd197 : A 20 7=(A 19 7+L 19 7)%10+(A 19 7+H 19 6)%10 :=
    r.odd 19 (by decide) (by decide) 7 (by decide) (by decide)
  have a207 : A 20 7=9 := by
    simpa only [early.coefficient197,l197,early.high196] using odd197
  have high207 : H 20 7=(A 20 7+H 20 6)/10 :=
    r.high 20 (by decide) 7 (by decide) (by decide)
  have h207 : H 20 7=0 := by simpa only [a207,h206] using high207
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have rem198 : (7+L 19 8)%10=7+L 19 8 := Nat.mod_eq_of_lt (by omega)
  have form208 : A 20 8=15+L 19 8 := by
    rw [a198,early.high197,rem198] at odd198
    omega
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have low207 : L 20 7=(A 20 8+L 20 8)/10 :=
    r.low 20 (by decide) 7 (by decide) (by decide)
  have l207 : L 20 7=1 := by omega
  have even207 : A 21 7=(A 20 7+L 20 7)%10+(A 20 8+H 20 7)%10 :=
    r.even 20 (by decide) (by decide) 7 (by decide) (by decide)
  have nineOne : (9+1 : Nat)%10=0 := by decide
  simp only [a207,l207,h207,nineOne,Nat.zero_add,Nat.add_zero] at even207
  have rem208 : A 20 8%10+10=A 20 8 := by omega
  have form217 : A 21 7=5+L 19 8 := by omega
  have high216 : H 21 6=(A 21 6+H 21 5)/10 :=
    r.high 21 (by decide) 6 (by decide) (by decide)
  have h216 : H 21 6=1 := by
    have a := early.coefficient216
    have bit := (r.bounds 21 (by decide) 5).2.2
    omega
  have bit217 := (r.bounds 21 (by decide) 7).2.1
  have lowSmall : A 21 7+L 21 7<10 := by omega
  have highSmall : A 21 7+1<10 := by omega
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h216,Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at odd217
  have form227 : A 22 7=11+2*L 19 8+L 21 7 := by omega
  have bit227 := (r.bounds 22 (by decide) 7).2.1
  have low226 : L 22 6=(A 22 7+L 22 7)/10 :=
    r.low 22 (by decide) 6 (by decide) (by decide)
  have l226 : L 22 6=1 := by omega
  have high226 : H 22 6=(A 22 6+H 22 5)/10 :=
    r.high 22 (by decide) 6 (by decide) (by decide)
  have h226 : H 22 6=0 := by
    have a := early.coefficient226
    have bit := (r.bounds 22 (by decide) 5).2.2
    omega
  have even226 : A 23 6=(A 22 6+L 22 6)%10+(A 22 7+H 22 6)%10 :=
    r.even 22 (by decide) (by decide) 6 (by decide) (by decide)
  rw [early.coefficient226,l226,h226,Nat.add_zero] at even226
  change A 23 6=3+A 22 7%10 at even226
  have rem227 : A 22 7%10+10=A 22 7 := by omega
  have form236 : A 23 6+7=A 22 7 := by omega
  have seam : A 23 6=6+2*L 26 4 := third.left_seam.2.1
  have selection : L 19 8=1 ∧ L 21 7=0 ∧ L 26 4=0 := by
    constructor
    · omega
    · constructor <;> omega
  have a208 : A 20 8=16 := by omega
  have a217 : A 21 7=6 := by omega
  have a227 : A 22 7=13 := by omega
  have a236 : A 23 6=6 := by omega
  have a189 : A 18 9=11 := p.correlated.2.2.2.1
  have high189 : H 18 9=(A 18 9+H 18 8)/10 :=
    r.high 18 (by decide) 9 (by decide) (by decide)
  have h189 : H 18 9=1 := by
    have bit := (r.bounds 18 (by decide) 8).2.2
    omega
  have high198 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have h198 : H 19 8=0 := by
    simpa only [a198,early.high197] using high198
  have bit189 := (r.bounds 18 (by decide) 9).2.1
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit199 := (r.bounds 19 (by decide) 9).2.1
  have low189 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have rem189 : (11+L 18 9)%10=1+L 18 9 := by omega
  have form199 : A 19 9=1+L 18 9+(A 18 10+1)%10 := by
    simpa only [a189,h189,rem189] using even189
  have low198 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have tail := nine_tail_range (A 18 10) (L 18 10) (L 18 9) (A 19 9) (L 19 9)
    p.range1810.2 bit1810 bit199 low189 form199
    (by simpa only [selection.1] using low198)
  have range18 : 7≤A 18 10 ∧ A 18 10≤8 := by
    rcases tail.1 with seven | eight <;> constructor <;> omega
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have middle : A 15 11=6 ∧ L 15 11=1 := by
    have step := p.step1710
    rcases p.coefficient1511 with five | six | seven
    · omega
    · exact ⟨six,by omega⟩
    · omega
  have a1611 : A 16 11=14 := by
    simpa only [middle.1,middle.2] using p.step1511
  have a1710 : A 17 10=13 := by
    simpa only [middle.1,middle.2] using p.step1610
  have a1810 : A 18 10=7+L 17 10 := by
    have step := p.step1710
    have a := middle.1
    have v := middle.2
    omega
  have a199 : A 19 9=9+L 17 10 := by
    have next := tail.2.2
    omega
  have zeroTail : L 17 10=0 → L 19 9=1 := by
    intro zero
    have one := selection.1
    omega
  exact ⟨p,third,early,selection.1,a207,h207,a208,l207,a217,selection.2.1,
    h216,a227,l226,h226,a236,selection.2.2,h189,h198,tail.2.1,
    middle.1,middle.2,a1611,a1710,a1810,a199,zeroTail⟩

private structure FifteenLateRowsProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenMiddleProfile A L H
  late : LateRowsProfile A L H
  high208 : H 20 8=1
  zero_rows : L 17 10=0 →
    L 19 9=1 ∧ A 20 9=9 ∧ L 20 8=L 20 9 ∧
      A 21 8=6+L 20 9 ∧ L 20 9+L 28 4=1
  one_rows : L 17 10=1 →
    L 19 9=0 ∧ A 20 9=0 ∧ L 20 8=0 ∧ LateSevenRows A L

private theorem fifteen_late_rows_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenMiddleProfile A L H) :
    FifteenLateRowsProfile A L H := by
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have bit199 := (r.bounds 19 (by decide) 9).2.1
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have high208 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have h208 : H 20 8=1 := by
    simpa only [p.coefficient208,p.high207] using high208
  have odd199 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have low208 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have rem208 : (16+L 20 8)%10=6+L 20 8 := by omega
  have zeroStep : L 17 10=0 →
      A 20 9=9 ∧ L 20 8=L 20 9 ∧ A 21 8=6+L 20 9 := by
    intro zero
    have l199 := p.zero_tail zero
    have a199 : A 19 9=9 := by
      have eq := p.coefficient199
      omega
    have a209 : A 20 9=9 := by
      simpa only [a199,l199,p.high198] using odd199
    have l208 : L 20 8=L 20 9 := by omega
    have step := even208
    rw [p.coefficient208,h208,a209,rem208] at step
    change A 21 8=6+L 20 8+0 at step
    exact ⟨a209,l208,by omega⟩
  have oneStep : L 17 10=1 →
      A 20 9=L 19 9 ∧ L 20 8=0 ∧ A 21 8=7+L 19 9 := by
    intro one
    have a199 : A 19 9=10 := by
      have eq := p.coefficient199
      omega
    have rem199 : (10+L 19 9)%10=L 19 9 := by omega
    have step := odd199
    rw [a199,p.high198,rem199] at step
    change A 20 9=L 19 9+0 at step
    have a209 : A 20 9=L 19 9 := by omega
    have l208 : L 20 8=0 := by omega
    have remNext : (L 19 9+1)%10=L 19 9+1 := Nat.mod_eq_of_lt (by omega)
    have next := even208
    rw [p.coefficient208,h208,a209,l208,remNext] at next
    change A 21 8=6+(L 19 9+1) at next
    exact ⟨a209,l208,by omega⟩
  have range218 : 5≤A 21 8 ∧ A 21 8≤8 := by
    have modes : L 17 10=0 ∨ L 17 10=1 := by omega
    rcases modes with zero | one
    · have step := zeroStep zero
      constructor <;> omega
    · have step := oneStep one
      constructor <;> omega
  have later := late_rows_core r p.third p.early p.coefficient217 p.inlet217 range218
  have zeroRows : L 17 10=0 →
      L 19 9=1 ∧ A 20 9=9 ∧ L 20 8=L 20 9 ∧
        A 21 8=6+L 20 9 ∧ L 20 9+L 28 4=1 := by
    intro zero
    have step := zeroStep zero
    have correlation : L 20 9+L 28 4=1 := by
      rcases later.branches with six | seven
      · have z := six.1
        have g := six.2.2.1
        omega
      · have z := seven.1
        have g := seven.2.2.1
        omega
    exact ⟨p.zero_tail zero,step.1,step.2.1,step.2.2,correlation⟩
  have oneRows : L 17 10=1 →
      L 19 9=0 ∧ A 20 9=0 ∧ L 20 8=0 ∧ LateSevenRows A L := by
    intro one
    have step := oneStep one
    rcases later.branches with six | seven
    · have z := six.1
      omega
    · have z := seven.1
      exact ⟨by omega,by omega,step.2.1,seven⟩
  exact ⟨p,later,h208,zeroRows,oneRows⟩

private theorem fifteen_ten_tail_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenLateRowsProfile A L H)
    (one : L 17 10=1) : False := by
  have selected := p.one_rows one
  have seven : LateSevenRows A L := selected.2.2.2
  have l199 : L 19 9=0 := selected.1
  have a209 : A 20 9=0 := selected.2.1
  have a1810 : A 18 10=8 := by
    have eq := p.original.coefficient1810
    omega
  have a199 : A 19 9=10 := by
    have eq := p.original.coefficient199
    omega
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=0 := by
    simpa only [a1810,p.original.high189] using high1810
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1810 : (8+L 18 10)%10=8+L 18 10 := Nat.mod_eq_of_lt (by omega)
  have lower1910 : 8≤A 19 10 := by
    rw [a1810,h1810,rem1810] at even1810
    omega
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have small1910 : A 19 10+L 19 10<10 := by omega
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=1 := by
    simpa only [a199,p.original.high198] using high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [h199,Nat.mod_eq_of_lt small1910] at odd1910
  have modes2010 : A 20 10=9 ∨ A 20 10=17 ∨ A 20 10=18 := by
    have modes : A 19 10=8 ∨ A 19 10=9 := by omega
    rcases modes with eight | nine
    · rw [eight] at odd1910
      change A 20 10=8+L 19 10+9 at odd1910
      omega
    · rw [nine] at odd1910
      change A 20 10=9+L 19 10+0 at odd1910
      omega
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=0 := by
    simpa only [a209,p.high208] using high209
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have low209 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  have rem209 : L 20 9%10=L 20 9 := Nat.mod_eq_of_lt (by omega)
  rw [a209,h209,Nat.zero_add,Nat.add_zero,rem209] at even209
  have lower219 : 8≤A 21 9 := by
    rcases modes2010 with nine | seventeen | eighteen
    · rw [nine] at even209
      change A 21 9=L 20 9+9 at even209
      omega
    · rw [seventeen] at even209
      change A 21 9=L 20 9+7 at even209
      omega
    · rw [eighteen] at even209
      change A 21 9=L 20 9+8 at even209
      omega
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=0 := p.late.inlet218
  have small219 : A 21 9+L 21 9<10 := by omega
  have high217 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by
    simpa only [p.original.coefficient217,p.original.high216] using high217
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    simpa only [seven.1,h217] using high218
  have odd219 : A 22 9=(A 21 9+L 21 9)%10+(A 21 9+H 21 8)%10 :=
    r.odd 21 (by decide) (by decide) 9 (by decide) (by decide)
  have small219base : A 21 9<10 := by omega
  rw [h218,Nat.add_zero,Nat.mod_eq_of_lt small219,
    Nat.mod_eq_of_lt small219base] at odd219
  have range229 : 16≤A 22 9 ∧ A 22 9≤18 := by
    constructor <;> omega
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have l228 : L 22 8=1 := by omega
  have a228 : A 22 8=14 := seven.2.2.2.1
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 7).2.2
    omega
  have even228 : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
    r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  rw [a228,l228,h228] at even228
  change A 23 8=5+(A 22 9+1)%10 at even228
  have rem229 : (A 22 9+1)%10+10=A 22 9+1 := by omega
  have lower238 : 12≤A 23 8 := by omega
  have l237 : L 23 7=0 := seven.2.2.2.2.2.1
  have low237 : L 23 7=(A 23 8+L 23 8)/10 :=
    r.low 23 (by decide) 7 (by decide) (by decide)
  omega

private structure FifteenNineTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenLateRowsProfile A L H
  inlet1710 : L 17 10=0
  coefficient1810 : A 18 10=7
  coefficient199 : A 19 9=9
  inlet199 : L 19 9=1
  coefficient209 : A 20 9=9
  inlet208 : L 20 8=L 20 9
  coefficient218 : A 21 8=6+L 20 9
  right_correlation : L 20 9+L 28 4=1

private theorem fifteen_nine_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenMiddleProfile A L H) :
    FifteenNineTailProfile A L H := by
  have attached := fifteen_late_rows_core r p
  have bit := (r.bounds 17 (by decide) 10).2.1
  have zero : L 17 10=0 := by
    by_cases hzero : L 17 10=0
    · exact hzero
    · have one : L 17 10=1 := by omega
      exact False.elim (fifteen_ten_tail_excluded r attached one)
  have selected := attached.zero_rows zero
  have a1810 : A 18 10=7 := by
    have eq := p.coefficient1810
    omega
  have a199 : A 19 9=9 := by
    have eq := p.coefficient199
    omega
  exact ⟨attached,zero,a1810,a199,selected.1,selected.2.1,
    selected.2.2.1,selected.2.2.2.1,selected.2.2.2.2⟩

private theorem fifteen_zero_carry_dual_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenNineTailProfile A L H)
    (zero : L 20 9=0) :
    A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧
      L 21 9=0 ∧ H 21 9=0 := by
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by
    simpa only [p.coefficient209,p.original.high208] using high209
  have a218 : A 21 8=6 := by
    have eq := p.coefficient218
    omega
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    have bit := (r.bounds 21 (by decide) 7).2.2
    omega
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=0 := p.original.late.inlet218
  have small219 : A 21 9+L 21 9<10 := by omega
  have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [p.coefficient209,zero,h209] at even209
  change A 21 9=9+(A 20 10+1)%10 at even209
  have bound2010 := (r.bounds 20 (by decide) 10).1
  have a2010 : A 20 10=9 := by omega
  have a219 : A 21 9=9 := by omega
  have l219 : L 21 9=0 := by omega
  have high219 : H 21 9=(A 21 9+H 21 8)/10 :=
    r.high 21 (by decide) 9 (by decide) (by decide)
  have h219 : H 21 9=0 := by
    simpa only [a219,h218] using high219
  exact ⟨a2010,zero,h209,l219,h219⟩

private structure FifteenSevenTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenNineTailProfile A L H
  inlet209 : L 20 9=1
  right_bit : L 28 4=0
  seven : LateSevenRows A L

private theorem fifteen_seven_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenNineTailProfile A L H)
    (no_adjacent : ¬ (A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧
      L 21 9=0 ∧ H 21 9=0)) : FifteenSevenTailProfile A L H := by
  have nonzero : L 20 9≠0 := by
    intro zero
    exact no_adjacent (fifteen_zero_carry_dual_ports r p zero)
  have one209 : L 20 9=1 := by
    have bit := (r.bounds 20 (by decide) 9).2.1
    omega
  have zero284 : L 28 4=0 := by
    have corr := p.right_correlation
    omega
  have seven : LateSevenRows A L := by
    rcases p.original.late.branches with six | seven
    · have bad : L 28 4=1 := six.2.2.1
      omega
    · exact seven
  exact ⟨p,one209,zero284,seven⟩

private theorem residual_scalar
    (a e x f g z u y h k q v s l : Nat)
    (acases : a=9 ∨ a=10)
    (be : e≤1) (bf : f≤1) (bg : g≤1) (bu : u≤1)
    (bh : h≤1) (bk : k≤1) (bv : v≤1) (bl : l≤1) (bq : q≤18)
    (low15 : 1=(a+e)/10) (odd15 : x=(a+e)%10+a%10)
    (low16 : f=(x+g)/10) (even16 : z=(14+f)%10+(x+1)%10)
    (low17 : 0=(z+u)/10) (odd17 : y=(z+u)%10+(z+1)%10)
    (low18 : k=(y+h)/10) (even18 : q=(7+k)%10+y%10)
    (low19 : 1=(q+v)/10) (odd19 : s=(q+v)%10+q%10)
    (low20 : 1=(s+l)/10) :
    (q=9 ∧ v=1 ∧ s=9 ∧ l=1 ∧ z=5 ∧ u=0 ∧ y=11 ∧ k=1) ∨
    (a=9 ∧ e=1 ∧ x=9 ∧ f=0 ∧ g=0 ∧ z=4 ∧ u=0 ∧
      y=9 ∧ k=h ∧ q=16+k) := by
  have qchoice : q=9 ∨ 14≤q := by omega
  have smallZU : z+u<10 := by omega
  have rem14 : (14+f)%10=4+f := by omega
  have rem7 : (7+k)%10=7+k := Nat.mod_eq_of_lt (by omega)
  rw [rem14] at even16
  rw [rem7] at even18
  rcases acases with nine | ten
  · have eone : e=1 := by omega
    have xnine : x=9 := by simpa only [nine,eone] using odd15
    have zform : z=4+f := by simpa only [xnine] using even16
    have remZU : (z+u)%10=z+u := Nat.mod_eq_of_lt smallZU
    have remZ : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [remZU,remZ] at odd17
    have yform : y=9+2*f+u := by omega
    by_cases fzero : f=0
    · have gzero : g=0 := by omega
      have uzero : u=0 := by
        by_cases zero : u=0
        · exact zero
        · have uone : u=1 := by omega
          have yten : y=10 := by omega
          have kone : k=1 := by omega
          have qeight : q=8 := by simpa only [kone,yten] using even18
          omega
      have ynine : y=9 := by omega
      have kh : k=h := by omega
      have qform : q=16+k := by
        rw [ynine] at even18
        change q=7+k+9 at even18
        omega
      exact Or.inr ⟨nine,eone,xnine,fzero,gzero,by omega,uzero,ynine,kh,qform⟩
    · have fone : f=1 := by omega
      have kone : k=1 := by omega
      have remY : y%10+10=y := by omega
      have qform : q=9+u := by omega
      have qnine : q=9 := by
        rcases qchoice with exactNine | large
        · exact exactNine
        · omega
      have vone : v=1 := by omega
      have snine : s=9 := by simpa only [qnine,vone] using odd19
      have lone : l=1 := by omega
      exact Or.inl ⟨qnine,vone,snine,lone,by omega,by omega,by omega,kone⟩
  · have remE : (10+e)%10=e := by omega
    have xe : x=e := by
      rw [ten,remE] at odd15
      change x=e+0 at odd15
      omega
    have fzero : f=0 := by omega
    have remX : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    rw [fzero,remX] at even16
    have zform : z=5+e := by omega
    have remZU : (z+u)%10=z+u := Nat.mod_eq_of_lt smallZU
    have remZ : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [remZU,remZ] at odd17
    have yform : y=11+2*e+u := by omega
    have kone : k=1 := by omega
    have remY : y%10+10=y := by omega
    have qform : q=9+2*e+u := by omega
    have qnine : q=9 := by
      rcases qchoice with exactNine | large
      · exact exactNine
      · omega
    have vone : v=1 := by omega
    have snine : s=9 := by simpa only [qnine,vone] using odd19
    have lone : l=1 := by omega
    exact Or.inl ⟨qnine,vone,snine,lone,by omega,by omega,by omega,kone⟩

private def NinePredecessorRows (A L : Nat → Nat → Nat) : Prop :=
  A 19 10=9 ∧ L 19 10=1 ∧ A 20 10=9 ∧ L 20 10=1 ∧
  A 17 11=5 ∧ L 17 11=0 ∧ A 18 11=11 ∧ L 18 10=1

private def LargePredecessorRows (A L : Nat → Nat → Nat) : Prop :=
  A 15 12=9 ∧ L 15 12=1 ∧ A 16 12=9 ∧ L 16 11=0 ∧
  L 16 12=0 ∧ A 17 11=4 ∧ L 17 11=0 ∧ A 18 11=9 ∧
  L 18 10=L 18 11 ∧ A 19 10=16+L 18 10

private structure FifteenPredecessorProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenSevenTailProfile A L H
  coefficient1512 : A 15 12=9 ∨ A 15 12=10
  high1511 : H 15 11=0
  high1611 : H 16 11=1
  high1710 : H 17 10=1
  high1810 : H 18 10=0
  high199 : H 19 9=0
  branches : NinePredecessorRows A L ∨ LargePredecessorRows A L

private theorem fifteen_predecessor_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : FifteenSevenTailProfile A L H) :
    FifteenPredecessorProfile A L H := by
  have mid := p.original.original.original
  have base := mid.original
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have high1412 : H 14 12=(A 14 12+H 14 11)/10 :=
    twelfth.high11 14 (by decide)
  have low1411 : L 14 11=(A 14 12+L 14 12)/10 :=
    twelfth.low10 14 (by decide)
  have even1412 : A 15 12=(A 14 12+L 14 12)%10+(A 14 13+H 14 12)%10 :=
    twelfth.even11 14 (by decide) (by decide)
  have upper1512 : A 15 12≤10 := by
    rcases base.coefficient1412 with zero | one | nine
    · have h1412 : H 14 12=0 := by
        simpa only [zero,base.original.high1411] using high1412
      have remLow : L 14 12%10=L 14 12 := Nat.mod_eq_of_lt (by omega)
      have remHigh : A 14 13%10<10 := Nat.mod_lt _ (by decide)
      rw [zero,h1412,Nat.zero_add,Nat.add_zero,remLow] at even1412
      omega
    · have step := base.step1411
      have value := mid.coefficient1511
      rw [one] at step
      change A 15 11=5+L 14 11+2 at step
      omega
    · have step := base.step1411
      have value := mid.coefficient1511
      rw [nine] at step
      change A 15 11=5+L 14 11+0 at step
      have l1411 : L 14 11=1 := by omega
      have l1412 : L 14 12=1 := by omega
      have h1412 : H 14 12=1 := by
        simpa only [nine,base.original.high1411] using high1412
      rw [nine,l1412,h1412] at even1412
      change A 15 12=0+(A 14 13+1)%10 at even1412
      have rem : (A 14 13+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
  have bit1512 := (r.bounds 15 (by decide) 12).2.1
  have low1511 : L 15 11=(A 15 12+L 15 12)/10 :=
    twelfth.low10 15 (by decide)
  have one1511 : 1=(A 15 12+L 15 12)/10 := by
    simpa only [mid.inlet1511] using low1511
  have acases : A 15 12=9 ∨ A 15 12=10 := by omega
  have h1511 : H 15 11=0 := by
    simpa only [mid.coefficient1511,base.high1510] using
      (extra.high11 15 (by decide))
  have h1611 : H 16 11=1 := by
    simpa only [mid.coefficient1611,base.high1610] using
      (extra.high11 16 (by decide))
  have h1710 : H 17 10=1 := by
    simpa only [mid.coefficient1710,base.correlated.2.2.1] using
      (r.high 17 (by decide) 10 (by decide) (by decide))
  have h1810 : H 18 10=0 := by
    simpa only [p.original.coefficient1810,mid.high189] using
      (r.high 18 (by decide) 10 (by decide) (by decide))
  have h199 : H 19 9=0 := by
    simpa only [p.original.coefficient199,mid.high198] using
      (r.high 19 (by decide) 9 (by decide) (by decide))
  have selected := residual_scalar
    (A 15 12) (L 15 12) (A 16 12) (L 16 11) (L 16 12)
    (A 17 11) (L 17 11) (A 18 11) (L 18 11) (L 18 10)
    (A 19 10) (L 19 10) (A 20 10) (L 20 10)
    acases bit1512 (r.bounds 16 (by decide) 11).2.1
    (r.bounds 16 (by decide) 12).2.1 (r.bounds 17 (by decide) 11).2.1
    (r.bounds 18 (by decide) 11).2.1 (r.bounds 18 (by decide) 10).2.1
    (r.bounds 19 (by decide) 10).2.1 (r.bounds 20 (by decide) 10).2.1
    (r.bounds 19 (by decide) 10).1 one1511
    (by simpa only [h1511,Nat.add_zero] using
      (twelfth.odd11 15 (by decide) (by decide)))
    (twelfth.low10 16 (by decide))
    (by simpa only [mid.coefficient1611,h1611] using
      (extra.even11 16 (by decide) (by decide)))
    (by simpa only [p.original.inlet1710] using (extra.low10 17 (by decide)))
    (by simpa only [h1710] using (extra.odd11 17 (by decide) (by decide)))
    (extra.low10 18 (by decide))
    (by simpa only [p.original.coefficient1810,h1810,Nat.add_zero] using
      (r.even 18 (by decide) (by decide) 10 (by decide) (by decide)))
    (by simpa only [p.original.inlet199] using
      (r.low 19 (by decide) 9 (by decide) (by decide)))
    (by simpa only [h199,Nat.add_zero] using
      (r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)))
    (by simpa only [p.inlet209] using
      (r.low 20 (by decide) 9 (by decide) (by decide)))
  exact ⟨p,acases,h1511,h1611,h1710,h1810,h199,selected⟩

private structure FifteenNineCorner (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenPredecessorProfile A L H
  selected : NinePredecessorRows A L
  coefficient1911 : A 19 11=9
  inlet1911 : L 19 11=1
  coefficient2011 : A 20 11=9
  inlet2011 : L 20 11=1
  high1910 : H 19 10=0
  high1911 : H 19 11=0
  high2010 : H 20 10=1
  high2011 : H 20 11=1
  range2012 : 9≤A 20 12 ∧ A 20 12≤17
  upper2111 : A 21 11≤8

private theorem fifteen_nine_corner_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : FifteenPredecessorProfile A L H)
    (nine : NinePredecessorRows A L) : FifteenNineCorner A L H := by
  have n := p.original.original
  have a1910 : A 19 10=9 := nine.1
  have l1910 : L 19 10=1 := nine.2.1
  have a2010 : A 20 10=9 := nine.2.2.1
  have l2010 : L 20 10=1 := nine.2.2.2.1
  have a1811 : A 18 11=11 := nine.2.2.2.2.2.2.1
  have h1811 : H 18 11=1 := by
    simpa only [a1811,p.high1810] using (extra.high11 18 (by decide))
  have even1811 : A 19 11=(A 18 11+L 18 11)%10+(A 18 12+H 18 11)%10 :=
    extra.even11 18 (by decide) (by decide)
  have bit1811 := (r.bounds 18 (by decide) 11).2.1
  have remLow : (11+L 18 11)%10=1+L 18 11 := by omega
  rw [a1811,h1811,remLow] at even1811
  have remHigh : (A 18 12+1)%10<10 := Nat.mod_lt _ (by decide)
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2011 := (r.bounds 20 (by decide) 11).2.1
  have low1910 : L 19 10=(A 19 11+L 19 11)/10 :=
    extra.low10 19 (by decide)
  have low2010 : L 20 10=(A 20 11+L 20 11)/10 :=
    extra.low10 20 (by decide)
  have h1910 : H 19 10=0 := by
    simpa only [a1910,p.high199] using
      (r.high 19 (by decide) 10 (by decide) (by decide))
  have odd1911 : A 20 11=(A 19 11+L 19 11)%10+(A 19 11+H 19 10)%10 :=
    extra.odd11 19 (by decide) (by decide)
  rw [h1910,Nat.add_zero] at odd1911
  have a1911 : A 19 11=9 := by omega
  have l1911 : L 19 11=1 := by omega
  have a2011 : A 20 11=9 := by
    simpa only [a1911,l1911] using odd1911
  have l2011 : L 20 11=1 := by omega
  have h1911 : H 19 11=0 := by
    simpa only [a1911,h1910] using (extra.high11 19 (by decide))
  have h209 : H 20 9=1 := by
    simpa only [n.coefficient209,n.original.high208] using
      (r.high 20 (by decide) 9 (by decide) (by decide))
  have h2010 : H 20 10=1 := by
    simpa only [a2010,h209] using
      (r.high 20 (by decide) 10 (by decide) (by decide))
  have h2011 : H 20 11=1 := by
    simpa only [a2011,h2010] using (extra.high11 20 (by decide))
  have low1911 : L 19 11=(A 19 12+L 19 12)/10 :=
    twelfth.low10 19 (by decide)
  have odd1912 : A 20 12=(A 19 12+L 19 12)%10+(A 19 12+H 19 11)%10 :=
    twelfth.odd11 19 (by decide) (by decide)
  rw [h1911,Nat.add_zero] at odd1912
  have bound1912 := (r.bounds 19 (by decide) 12).1
  have bit1912 := (r.bounds 19 (by decide) 12).2.1
  have upper2012 : A 20 12≤17 := by
    by_cases nineValue : A 19 12=9
    · have one : L 19 12=1 := by omega
      have next : A 20 12=9 := by
        simpa only [nineValue,one] using odd1912
      omega
    · have lower : 10≤A 19 12 := by omega
      have remLow : (A 19 12+L 19 12)%10+10=A 19 12+L 19 12 := by omega
      have remHigh : A 19 12%10+10=A 19 12 := by omega
      omega
  have low2011 : L 20 11=(A 20 12+L 20 12)/10 :=
    twelfth.low10 20 (by decide)
  have bit2012 := (r.bounds 20 (by decide) 12).2.1
  have range2012 : 9≤A 20 12 ∧ A 20 12≤17 := by
    constructor <;> omega
  have even2011 : A 21 11=(A 20 11+L 20 11)%10+(A 20 12+H 20 11)%10 :=
    extra.even11 20 (by decide) (by decide)
  rw [a2011,l2011,h2011] at even2011
  change A 21 11=0+(A 20 12+1)%10 at even2011
  have upper2111 : A 21 11≤8 := by omega
  exact ⟨p,nine,a1911,l1911,a2011,l2011,h1910,h1911,h2010,h2011,
    range2012,upper2111⟩

private structure FifteenSeventeenCorner (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenPredecessorProfile A L H
  selected : LargePredecessorRows A L
  high1612 : H 16 12=1
  coefficient1712 : A 17 12=9
  inlet1712 : L 17 12=0
  high1711 : H 17 11=0
  coefficient1812 : A 18 12=18
  inlet1811 : L 18 11=1
  inlet1810 : L 18 10=1
  high1811 : H 18 11=0
  coefficient1910 : A 19 10=17
  coefficient1911 : A 19 11=8
  inlet1910 : L 19 10=0
  high1910 : H 19 10=1
  coefficient2010 : A 20 10=14
  coefficient2011 : A 20 11=17+L 19 11
  inlet2010 : L 20 10=1
  coefficient219 : A 21 9=5
  coefficient2110 : A 21 10=13+L 19 11
  inlet219 : L 21 9=1
  coefficient229 : A 22 9=11
  coefficient238 : A 23 8=7

private theorem fifteen_seventeen_corner_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : FifteenPredecessorProfile A L H)
    (large : LargePredecessorRows A L) : FifteenSeventeenCorner A L H := by
  have n := p.original.original
  have saved := large
  rcases saved with ⟨_,_,a1612,_,l1612,a1711,l1711,a1811,relation,qform⟩
  have h1612 : H 16 12=1 := by
    simpa only [a1612,p.high1611] using (twelfth.high11 16 (by decide))
  have even1612 : A 17 12=(A 16 12+L 16 12)%10+(A 16 13+H 16 12)%10 :=
    twelfth.even11 16 (by decide) (by decide)
  rw [a1612,l1612,h1612] at even1612
  change A 17 12=9+(A 16 13+1)%10 at even1612
  have low1711 : L 17 11=(A 17 12+L 17 12)/10 :=
    twelfth.low10 17 (by decide)
  have a1712 : A 17 12=9 := by omega
  have l1712 : L 17 12=0 := by omega
  have h1711 : H 17 11=0 := by
    simpa only [a1711,p.high1710] using (extra.high11 17 (by decide))
  have a1812 : A 18 12=18 := by
    simpa only [a1712,l1712,h1711] using
      (twelfth.odd11 17 (by decide) (by decide))
  have low1811 : L 18 11=(A 18 12+L 18 12)/10 :=
    twelfth.low10 18 (by decide)
  have l1811 : L 18 11=1 := by
    have bit := (r.bounds 18 (by decide) 12).2.1
    omega
  have l1810 : L 18 10=1 := by omega
  have a1910 : A 19 10=17 := by omega
  have h1811 : H 18 11=0 := by
    simpa only [a1811,p.high1810] using (extra.high11 18 (by decide))
  have a1911 : A 19 11=8 := by
    simpa only [a1811,l1811,a1812,h1811] using
      (extra.even11 18 (by decide) (by decide))
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have low1910 : L 19 10=(A 19 11+L 19 11)/10 :=
    extra.low10 19 (by decide)
  have l1910 : L 19 10=0 := by omega
  have a2010 : A 20 10=14 := by
    simpa only [a1910,l1910,p.high199] using
      (r.odd 19 (by decide) (by decide) 10 (by decide) (by decide))
  have h1910 : H 19 10=1 := by
    simpa only [a1910,p.high199] using
      (r.high 19 (by decide) 10 (by decide) (by decide))
  have odd1911 : A 20 11=(A 19 11+L 19 11)%10+(A 19 11+H 19 10)%10 :=
    extra.odd11 19 (by decide) (by decide)
  have rem1911 : (8+L 19 11)%10=8+L 19 11 := Nat.mod_eq_of_lt (by omega)
  rw [a1911,h1910,rem1911] at odd1911
  change A 20 11=8+L 19 11+9 at odd1911
  have form2011 : A 20 11=17+L 19 11 := by omega
  have low2010 : L 20 10=(A 20 11+L 20 11)/10 :=
    extra.low10 20 (by decide)
  have l2010 : L 20 10=1 := by
    have bit := (r.bounds 20 (by decide) 11).2.1
    omega
  have h209 : H 20 9=1 := by
    simpa only [n.coefficient209,n.original.high208] using
      (r.high 20 (by decide) 9 (by decide) (by decide))
  have a219 : A 21 9=5 := by
    simpa only [n.coefficient209,p.original.inlet209,a2010,h209] using
      (r.even 20 (by decide) (by decide) 9 (by decide) (by decide))
  have h2010 : H 20 10=1 := by
    simpa only [a2010,h209] using
      (r.high 20 (by decide) 10 (by decide) (by decide))
  have even2010 : A 21 10=(A 20 10+L 20 10)%10+(A 20 11+H 20 10)%10 :=
    r.even 20 (by decide) (by decide) 10 (by decide) (by decide)
  have rem2011 : (A 20 11+1)%10=8+L 19 11 := by omega
  rw [a2010,l2010,h2010,rem2011] at even2010
  change A 21 10=5+(8+L 19 11) at even2010
  have form2110 : A 21 10=13+L 19 11 := by omega
  have low219 : L 21 9=(A 21 10+L 21 10)/10 :=
    r.low 21 (by decide) 9 (by decide) (by decide)
  have l219 : L 21 9=1 := by
    have bit := (r.bounds 21 (by decide) 10).2.1
    omega
  have a218 : A 21 8=7 := p.original.seven.1
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    have bit := (r.bounds 21 (by decide) 7).2.2
    omega
  have a229 : A 22 9=11 := by
    simpa only [a219,l219,h218] using
      (r.odd 21 (by decide) (by decide) 9 (by decide) (by decide))
  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have l228 : L 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 9).2.1
    omega
  have a228 : A 22 8=14 := p.original.seven.2.2.2.1
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 7).2.2
    omega
  have a238 : A 23 8=7 := by
    simpa only [a228,l228,a229,h228] using
      (r.even 22 (by decide) (by decide) 8 (by decide) (by decide))
  exact ⟨p,large,h1612,a1712,l1712,h1711,a1812,l1811,l1810,h1811,
    a1910,a1911,l1910,h1910,a2010,form2011,l2010,a219,form2110,l219,a229,a238⟩

private structure SevenTerminalPorts (A L : Nat → Nat → Nat) : Prop where
  coefficient276 : A 27 6=6
  inlet276 : L 27 6=1
  coefficient286 : A 28 6=14
  inlet285 : L 28 5=1
  lower277 : 9≤A 27 7

private theorem late_seven_terminal_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (late : LateRowsProfile A L H)
    (seven : LateSevenRows A L) : SevenTerminalPorts A L := by
  have a266 : A 26 6=5 := seven.2.2.2.2.2.2.2.2.2
  have right : L 28 4=0 := seven.2.2.1
  have a275 : A 27 5=11 := by
    have eq := late.third.left_fifth.2.2.2.1
    omega
  have l275 : L 27 5=0 := by
    have eq := late.third.left_fifth.2.2.2.2.1
    omega
  have a285 : A 28 5=2 := by
    have eq := late.third.left_fifth.2.2.2.2.2
    omega
  have a295 : A 29 5=7 := late.third.middle_fifth.1
  have h266 : H 26 6=0 := by
    have eq := r.high 26 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 26 (by decide) 5).2.2
    omega
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have rem266 : (5+L 26 6)%10=5+L 26 6 := Nat.mod_eq_of_lt (by omega)
  rw [a266,h266,Nat.add_zero,rem266] at even266
  have lower276 : 5≤A 27 6 := by omega
  have low275 : L 27 5=(A 27 6+L 27 6)/10 :=
    r.low 27 (by decide) 5 (by decide) (by decide)
  have small276 : A 27 6+L 27 6<10 := by omega
  have h275 : H 27 5=1 := by
    have eq := r.high 27 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 27 (by decide) 4).2.2
    omega
  have h285 : H 28 5=0 := by
    have eq := r.high 28 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 28 (by decide) 4).2.2
    omega
  have odd276 : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
    r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
  have low285 : L 28 5=(A 28 6+L 28 6)/10 :=
    r.low 28 (by decide) 5 (by decide) (by decide)
  have even285 : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
    r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
  have bit285 := (r.bounds 28 (by decide) 5).2.1
  have bit286 := (r.bounds 28 (by decide) 6).2.1
  have rem285 : (2+L 28 5)%10=2+L 28 5 := Nat.mod_eq_of_lt (by omega)
  rw [a295,a285,h285,Nat.add_zero,rem285] at even285
  have upper276 : A 27 6≤8 := by
    by_cases nine : A 27 6=9
    · have zero : L 27 6=0 := by omega
      have next : A 28 6=9 := by
        simpa only [nine,zero,h275] using odd276
      rw [next] at even285
      change 7=2+L 28 5+9 at even285
      omega
    · omega
  have remLow : (A 27 6+L 27 6)%10=A 27 6+L 27 6 :=
    Nat.mod_eq_of_lt small276
  have remHigh : (A 27 6+1)%10=A 27 6+1 := Nat.mod_eq_of_lt (by omega)
  rw [h275,remLow,remHigh] at odd276
  have bit276 := (r.bounds 27 (by decide) 6).2.1
  have range286 : 11≤A 28 6 ∧ A 28 6≤18 := by constructor <;> omega
  have one285 : L 28 5=1 := by omega
  have next : A 28 6=14 := by omega
  have a276 : A 27 6=6 := by omega
  have l276 : L 27 6=1 := by omega
  have low276 := r.low 27 (by decide) 6 (by decide) (by decide)
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have lower277 : 9≤A 27 7 := by omega
  exact ⟨a276,l276,next,one285,lower277⟩

private structure SeventeenTailEquations (A L H : Nat → Nat → Nat) : Prop where
  original : FifteenSeventeenCorner A L H
  terminal : SevenTerminalPorts A L
  coefficient248 : A 24 8=14+L 23 8
  high238 : H 23 8=0
  high247 : H 24 7=1
  high248 : H 24 8=1
  coefficient257 : A 25 7=14+L 23 8
  high257 : H 25 7=1
  carry257 : L 25 7+L 23 8=1
  carry266 : L 26 6+L 23 8=1
  coefficient267 : A 26 7=10+L 23 8
  high267 : H 26 7=1
  coefficient2210 : A 22 10=6+2*L 19 11+L 21 10
  high228 : H 22 8=1
  step239 : A 23 9=1+L 22 9+(A 22 10+1)%10

private theorem fifteen_seventeen_tail_equations {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenSeventeenCorner A L H) :
    SeventeenTailEquations A L H := by
  have late := p.original.original.original.original.late
  have seven := p.original.original.seven
  have terminal := late_seven_terminal_ports r late seven
  have a237 : A 23 7=9 := seven.2.2.2.2.1
  have a247 : A 24 7=18 := seven.2.2.2.2.2.2.1
  have a256 : A 25 6=12 := seven.2.2.2.2.2.2.2.1
  have a266 : A 26 6=5 := seven.2.2.2.2.2.2.2.2.2
  have h236 : H 23 6=0 := by
    have eq := r.high 23 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 23 (by decide) 5).2.2
    have val := late.coefficient236
    omega
  have h237 : H 23 7=0 := by
    simpa only [a237,h236] using
      (r.high 23 (by decide) 7 (by decide) (by decide))
  have h238 : H 23 8=0 := by
    simpa only [p.coefficient238,h237] using
      (r.high 23 (by decide) 8 (by decide) (by decide))
  have bit238 := (r.bounds 23 (by decide) 8).2.1
  have rem238 : (7+L 23 8)%10=7+L 23 8 := Nat.mod_eq_of_lt (by omega)
  have odd238 := r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
  rw [p.coefficient238,h237,rem238] at odd238
  change A 24 8=7+L 23 8+7 at odd238
  have a248 : A 24 8=14+L 23 8 := by omega
  have h247 : H 24 7=1 := by
    have eq := r.high 24 (by decide) 7 (by decide) (by decide)
    have bit := (r.bounds 24 (by decide) 6).2.2
    omega
  have h248 : H 24 8=1 := by
    have eq := r.high 24 (by decide) 8 (by decide) (by decide)
    omega
  have l247 : L 24 7=1 := by
    have eq := r.low 24 (by decide) 7 (by decide) (by decide)
    have bit := (r.bounds 24 (by decide) 8).2.1
    omega
  have even247 := r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
  have rem248 : (A 24 8+1)%10=5+L 23 8 := by omega
  rw [a247,l247,h247,rem248] at even247
  change A 25 7=9+(5+L 23 8) at even247
  have a257 : A 25 7=14+L 23 8 := by omega
  have h256 : H 25 6=1 := by
    have eq := r.high 25 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 25 (by decide) 5).2.2
    omega
  have h257 : H 25 7=1 := by
    have eq := r.high 25 (by decide) 7 (by decide) (by decide)
    omega
  have bit257 := (r.bounds 25 (by decide) 7).2.1
  have odd257 := r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
  have rem257 : (A 25 7+L 25 7)%10=4+L 23 8+L 25 7 := by omega
  have remHigh257 : (A 25 7+1)%10=5+L 23 8 := by omega
  rw [h256,rem257,remHigh257] at odd257
  have form267 : A 26 7=9+2*L 23 8+L 25 7 := by omega
  have h266 : H 26 6=0 := by
    have eq := r.high 26 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 26 (by decide) 5).2.2
    omega
  have even266 := r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have rem266 : (5+L 26 6)%10=5+L 26 6 := Nat.mod_eq_of_lt (by omega)
  rw [terminal.coefficient276,a266,h266,Nat.add_zero,rem266] at even266
  have carry257 : L 25 7+L 23 8=1 := by omega
  have carry266 : L 26 6+L 23 8=1 := by omega
  have a267 : A 26 7=10+L 23 8 := by omega
  have h267 : H 26 7=1 := by
    have eq := r.high 26 (by decide) 7 (by decide) (by decide)
    omega
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2110 := (r.bounds 21 (by decide) 10).2.1
  have h219 : H 21 9=0 := by
    have eq := r.high 21 (by decide) 9 (by decide) (by decide)
    have bit := (r.bounds 21 (by decide) 8).2.2
    have val := p.coefficient219
    omega
  have odd2110 := r.odd 21 (by decide) (by decide) 10 (by decide) (by decide)
  have rem2110 : (A 21 10+L 21 10)%10=3+L 19 11+L 21 10 := by
    have val := p.coefficient2110
    omega
  have remHigh2110 : A 21 10%10=3+L 19 11 := by
    have val := p.coefficient2110
    omega
  rw [h219,Nat.add_zero,rem2110,remHigh2110] at odd2110
  have a2210 : A 22 10=6+2*L 19 11+L 21 10 := by omega
  have a228 : A 22 8=14 := seven.2.2.2.1
  have h228 : H 22 8=1 := by
    have eq := r.high 22 (by decide) 8 (by decide) (by decide)
    have bit := (r.bounds 22 (by decide) 7).2.2
    omega
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have even229 := r.even 22 (by decide) (by decide) 9 (by decide) (by decide)
  have rem229 : (11+L 22 9)%10=1+L 22 9 := by omega
  rw [p.coefficient229,h228,rem229] at even229
  exact ⟨p,terminal,a248,h238,h247,h248,a257,h257,carry257,carry266,
    a267,h267,a2210,h228,even229⟩

private theorem fifteen_seventeen_zero_upper_forces_carry {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : FifteenSeventeenCorner A L H)
    (zero : L 19 11=0) : L 21 10=1 := by
  have h1812 : H 18 12=1 := by
    simpa only [p.coefficient1812,p.high1811] using
      (twelfth.high11 18 (by decide))
  have bit1812 := (r.bounds 18 (by decide) 12).2.1
  have even1812 : A 19 12=(A 18 12+L 18 12)%10+(A 18 13+H 18 12)%10 :=
    twelfth.even11 18 (by decide) (by decide)
  have rem1812 : (18+L 18 12)%10=8+L 18 12 := by omega
  rw [p.coefficient1812,h1812,rem1812] at even1812
  have lower1912 : 8≤A 19 12 := by omega
  have low1911 : L 19 11=(A 19 12+L 19 12)/10 :=
    twelfth.low10 19 (by decide)
  have small1912 : A 19 12+L 19 12<10 := by omega
  have h1911 : H 19 11=0 := by
    simpa only [p.coefficient1911,p.high1910] using
      (extra.high11 19 (by decide))
  have odd1912 : A 20 12=(A 19 12+L 19 12)%10+(A 19 12+H 19 11)%10 :=
    twelfth.odd11 19 (by decide) (by decide)
  have remLow : (A 19 12+L 19 12)%10=A 19 12+L 19 12 :=
    Nat.mod_eq_of_lt small1912
  have remHigh : A 19 12%10=A 19 12 := Nat.mod_eq_of_lt (by omega)
  rw [h1911,Nat.add_zero,remLow,remHigh] at odd1912
  have range2012 : 16≤A 20 12 ∧ A 20 12≤18 := by constructor <;> omega
  have low2011 : L 20 11=(A 20 12+L 20 12)/10 :=
    twelfth.low10 20 (by decide)
  have bit2012 := (r.bounds 20 (by decide) 12).2.1
  have l2011 : L 20 11=1 := by omega
  have a2011 : A 20 11=17 := by
    have eq := p.coefficient2011
    omega
  have h2011 : H 20 11=1 := by
    have eq := extra.high11 20 (by decide)
    have bit := (r.bounds 20 (by decide) 10).2.2
    omega
  have even2011 : A 21 11=(A 20 11+L 20 11)%10+(A 20 12+H 20 11)%10 :=
    extra.even11 20 (by decide) (by decide)
  rw [a2011,l2011,h2011] at even2011
  change A 21 11=8+(A 20 12+1)%10 at even2011
  have range2111 : 15≤A 21 11 ∧ A 21 11≤17 := by constructor <;> omega
  have low2110 := extra.low10 21 (by decide)
  have bit2111 := (r.bounds 21 (by decide) 11).2.1
  omega

private theorem fifteen_seventeen_carry2110_zero {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : SeventeenTailEquations A L H) : L 21 10=0 := by
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2110 := (r.bounds 21 (by decide) 10).2.1
  have bit2210 := (r.bounds 22 (by decide) 10).2.1
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have bit239 := (r.bounds 23 (by decide) 9).2.1
  have bit238 := (r.bounds 23 (by decide) 8).2.1
  have bit249 := (r.bounds 24 (by decide) 9).2.1
  have bit248 := (r.bounds 24 (by decide) 8).2.1
  have bit258 := (r.bounds 25 (by decide) 8).2.1
  have bit268 := (r.bounds 26 (by decide) 8).2.1
  have bit267 := (r.bounds 26 (by decide) 7).2.1
  have low229 : L 22 9=(A 22 10+L 22 10)/10 :=
    r.low 22 (by decide) 9 (by decide) (by decide)
  have low238 : L 23 8=(A 23 9+L 23 9)/10 :=
    r.low 23 (by decide) 8 (by decide) (by decide)
  have odd239 : A 24 9=(A 23 9+L 23 9)%10+(A 23 9+H 23 8)%10 :=
    r.odd 23 (by decide) (by decide) 9 (by decide) (by decide)
  rw [p.high238,Nat.add_zero] at odd239
  have low248 : L 24 8=(A 24 9+L 24 9)/10 :=
    r.low 24 (by decide) 8 (by decide) (by decide)
  have even248 : A 25 8=(A 24 8+L 24 8)%10+(A 24 9+H 24 8)%10 :=
    r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
  have rem248 : (A 24 8+L 24 8)%10=4+L 23 8+L 24 8 := by
    have eq := p.coefficient248
    omega
  rw [p.high248,rem248] at even248
  have low257 : L 25 7=(A 25 8+L 25 8)/10 :=
    r.low 25 (by decide) 7 (by decide) (by decide)
  have odd258 : A 26 8=(A 25 8+L 25 8)%10+(A 25 8+H 25 7)%10 :=
    r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
  rw [p.high257] at odd258
  have low267 : L 26 7=(A 26 8+L 26 8)/10 :=
    r.low 26 (by decide) 7 (by decide) (by decide)
  have even267 : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
    r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have rem267 : (A 26 7+L 26 7)%10=L 23 8+L 26 7 := by
    have eq := p.coefficient267
    omega
  rw [p.high267,rem267] at even267
  have lower := p.terminal.lower277
  have impossible : L 21 10=1 → False := by
    intro one2110
    by_cases zero1911 : L 19 11=0
    · have a2210 : A 22 10=7 := by
        have eq := p.coefficient2210
        omega
      have l229 : L 22 9=0 := by omega
      have a239 : A 23 9=9 := by
        simpa only [a2210,l229] using p.step239
      have carry : L 23 8=L 23 9 := by omega
      by_cases zero239 : L 23 9=0
      · have l238 : L 23 8=0 := by omega
        have a249 : A 24 9=18 := by
          simpa only [a239,zero239] using odd239
        have l248 : L 24 8=1 := by omega
        have a258 : A 25 8=14 := by
          simpa only [l238,l248,a249] using even248
        have remLow : (14+L 25 8)%10=4+L 25 8 := by omega
        rw [a258,remLow] at odd258
        change A 26 8=4+L 25 8+5 at odd258
        have a268 : A 26 8=9+L 25 8 := by omega
        have remHigh : (A 26 8+1)%10=L 25 8 := by omega
        rw [l238,remHigh] at even267
        omega
      · have one239 : L 23 9=1 := by omega
        have l238 : L 23 8=1 := by omega
        have a249 : A 24 9=9 := by
          simpa only [a239,one239] using odd239
        have a258 : A 25 8=5+L 24 8 := by
          rw [l238,a249] at even248
          change A 25 8=4+1+L 24 8+0 at even248
          omega
        have remLow : (A 25 8+L 25 8)%10=A 25 8+L 25 8 :=
          Nat.mod_eq_of_lt (by omega)
        have remHigh : (A 25 8+1)%10=A 25 8+1 := Nat.mod_eq_of_lt (by omega)
        rw [remLow,remHigh] at odd258
        have a268 : A 26 8=11+2*L 24 8+L 25 8 := by omega
        have l267 : L 26 7=1 := by omega
        have remLast : (A 26 8+1)%10=2+2*L 24 8+L 25 8 := by omega
        rw [l238,l267,remLast] at even267
        omega
    · have one1911 : L 19 11=1 := by omega
      have a2210 : A 22 10=9 := by
        have eq := p.coefficient2210
        omega
      have a239 : A 23 9=1+L 22 9 := by
        have eq := p.step239
        rw [a2210] at eq
        change A 23 9=1+L 22 9+0 at eq
        omega
      have l238 : L 23 8=0 := by omega
      have remLow : (A 23 9+L 23 9)%10=A 23 9+L 23 9 :=
        Nat.mod_eq_of_lt (by omega)
      have remHigh : A 23 9%10=A 23 9 := Nat.mod_eq_of_lt (by omega)
      rw [remLow,remHigh] at odd239
      have a249 : A 24 9=2+2*L 22 9+L 23 9 := by omega
      have l248 : L 24 8=0 := by omega
      have remNext : (A 24 9+1)%10=A 24 9+1 := Nat.mod_eq_of_lt (by omega)
      rw [l238,l248,remNext] at even248
      have a258 : A 25 8=7+2*L 22 9+L 23 9 := by omega
      have l257 : L 25 7=1 := by
        have eq := p.carry257
        omega
      have l229 : L 22 9=1 := by omega
      have a258' : A 25 8=9+L 23 9 := by omega
      by_cases zero239 : L 23 9=0
      · have nine : A 25 8=9 := by omega
        have one258 : L 25 8=1 := by omega
        have a268 : A 26 8=0 := by
          simpa only [nine,one258] using odd258
        have l267 : L 26 7=0 := by omega
        have a277 : A 27 7=1 := by
          simpa only [l238,l267,a268] using even267
        omega
      · have one239 : L 23 9=1 := by omega
        have ten : A 25 8=10 := by omega
        have remLow : (10+L 25 8)%10=L 25 8 := by omega
        rw [ten,remLow] at odd258
        change A 26 8=L 25 8+1 at odd258
        have l267 : L 26 7=0 := by omega
        have remLast : (A 26 8+1)%10=A 26 8+1 := Nat.mod_eq_of_lt (by omega)
        rw [l238,l267,remLast] at even267
        omega
  by_cases zero : L 21 10=0
  · exact zero
  · have one : L 21 10=1 := by omega
    exact False.elim (impossible one)

private structure FifteenSeventeenPostTwentyProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenTailEquations A L H
  inlet1911 : L 19 11=1
  inlet2110 : L 21 10=0
  coefficient2210 : A 22 10=8
  inlet229 : L 22 9=0
  coefficient239 : A 23 9=10
  inlet239 : L 23 9=1
  inlet238 : L 23 8=1
  coefficient249 : A 24 9=1
  inlet248 : L 24 8=0
  coefficient258 : A 25 8=7
  inlet258 : L 25 8=1
  coefficient268 : A 26 8=16
  inlet267 : L 26 7=1
  coefficient277 : A 27 7=9
  inlet277 : L 27 7=1

private theorem fifteen_seventeen_post20_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : FifteenSeventeenCorner A L H) :
    FifteenSeventeenPostTwentyProfile A L H := by
  have tail := fifteen_seventeen_tail_equations r p
  have zero2110 := fifteen_seventeen_carry2110_zero r tail
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have one1911 : L 19 11=1 := by
    by_cases zero : L 19 11=0
    · have forced := fifteen_seventeen_zero_upper_forces_carry r extra twelfth p zero
      omega
    · omega
  have a2210 : A 22 10=8 := by
    have eq := tail.coefficient2210
    omega
  have bit2210 := (r.bounds 22 (by decide) 10).2.1
  have low229 := r.low 22 (by decide) 9 (by decide) (by decide)
  have l229 : L 22 9=0 := by omega
  have a239 : A 23 9=10 := by
    simpa only [a2210,l229] using tail.step239
  have bit239 := (r.bounds 23 (by decide) 9).2.1
  have low238 := r.low 23 (by decide) 8 (by decide) (by decide)
  have l238 : L 23 8=1 := by omega
  have odd239 := r.odd 23 (by decide) (by decide) 9 (by decide) (by decide)
  have rem239 : (10+L 23 9)%10=L 23 9 := by omega
  rw [a239,tail.high238,rem239] at odd239
  change A 24 9=L 23 9+0 at odd239
  have a249 : A 24 9=L 23 9 := by omega
  have low248 := r.low 24 (by decide) 8 (by decide) (by decide)
  have bit249 := (r.bounds 24 (by decide) 9).2.1
  have l248 : L 24 8=0 := by omega
  have a248 : A 24 8=15 := by
    have eq := tail.coefficient248
    omega
  have even248 := r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
  have remHigh249 : (A 24 9+1)%10=L 23 9+1 := by omega
  rw [a248,l248,tail.high248,remHigh249] at even248
  change A 25 8=5+(L 23 9+1) at even248
  have a258 : A 25 8=6+L 23 9 := by omega
  have bit258 := (r.bounds 25 (by decide) 8).2.1
  have odd258 := r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
  have remLow258 : (A 25 8+L 25 8)%10=A 25 8+L 25 8 :=
    Nat.mod_eq_of_lt (by omega)
  have remHigh258 : (A 25 8+1)%10=A 25 8+1 := Nat.mod_eq_of_lt (by omega)
  rw [tail.high257,remLow258,remHigh258] at odd258
  have a268 : A 26 8=13+2*L 23 9+L 25 8 := by omega
  have low267 := r.low 26 (by decide) 7 (by decide) (by decide)
  have bit268 := (r.bounds 26 (by decide) 8).2.1
  have l267 : L 26 7=1 := by omega
  have a267 : A 26 7=11 := by
    have eq := tail.coefficient267
    omega
  have even267 := r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have remHigh268 : (A 26 8+1)%10=4+2*L 23 9+L 25 8 := by omega
  rw [a267,l267,tail.high267,remHigh268] at even267
  change A 27 7=2+(4+2*L 23 9+L 25 8) at even267
  have lower := tail.terminal.lower277
  have one239 : L 23 9=1 := by omega
  have one258 : L 25 8=1 := by omega
  have exact249 : A 24 9=1 := by omega
  have exact258 : A 25 8=7 := by omega
  have exact268 : A 26 8=16 := by omega
  have exact277 : A 27 7=9 := by omega
  have low276 := r.low 27 (by decide) 6 (by decide) (by decide)
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have terminalCarry := tail.terminal.inlet276
  have one277 : L 27 7=1 := by omega
  exact ⟨tail,one1911,zero2110,a2210,l229,a239,one239,l238,
    exact249,l248,exact258,one258,exact268,l267,exact277,one277⟩

private theorem fifteen_nine_corner_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : FifteenNineCorner A L H) : False := by
  have seven := p.original.original
  have nine := seven.original
  have attached := nine.original
  have middle := attached.original
  exact late_seven_nine_corner_excluded r extra attached.late seven.seven
    middle.coefficient217 nine.coefficient209 attached.high208 seven.inlet209
    p.selected.2.2.1 p.selected.2.2.2.1 p.coefficient2011 p.upper2111

private theorem fifteen_seventeen_post20_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FifteenSeventeenPostTwentyProfile A L H) : False := by
  have tail := p.original
  have corner := tail.original
  have seven := corner.original.original
  have late := seven.original.original.late
  have a276 : A 27 6=6 := tail.terminal.coefficient276
  have a286 : A 28 6=14 := tail.terminal.coefficient286
  have h276 : H 27 6=0 := by
    have eq := r.high 27 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 27 (by decide) 5).2.2
    omega
  have a287 : A 28 7=9 := by
    simpa only [p.coefficient277,p.inlet277,h276] using
      (r.odd 27 (by decide) (by decide) 7 (by decide) (by decide))
  have h286 : H 28 6=1 := by
    have eq := r.high 28 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 28 (by decide) 5).2.2
    omega
  have even286 : A 29 6=(A 28 6+L 28 6)%10+(A 28 7+H 28 6)%10 :=
    r.even 28 (by decide) (by decide) 6 (by decide) (by decide)
  have bit286 := (r.bounds 28 (by decide) 6).2.1
  have rem286 : (14+L 28 6)%10=4+L 28 6 := by omega
  rw [a286,a287,h286,rem286] at even286
  change A 29 6=4+L 28 6+0 at even286
  have retained : A 29 6=7 := late.third.middle_sixth.2.2.1
  omega

/-- The complete one-one M15 correlation is incompatible with the actual
twelfth laws and the explicit physical adjacent-port obstruction. Neither
row12 low mode is selected; the prefix retains both possible fibres. -/
theorem one_one_fifteen_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (later : BothModeNinthProfile A L H) (full : ShiftedBoundarySeam A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (one : L 18 7=1) (second : L 18 8=1) (selected : A 14 11=15)
    (no_adjacent : ¬ (A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧
      L 21 9=0 ∧ H 21 9=0)) : False := by
  have correlated : CorrelatedTuple A L H 15 15 1 11 7 := by
    have all := nine_tail_one_one_correlations later.intersection full one second
    rcases all with twelve | sixteen | fourteen | fifteen
    · have other := twelve.1
      omega
    · have other := sixteen.1
      omega
    · have other := fourteen.1
      omega
    · exact fifteen
  have modes : A 12 11=7 ∨ A 12 11=16 := by
    rcases later.modes with low | high
    · have eq := low.2
      exact Or.inl (by omega)
    · have eq := high.2
      exact Or.inr (by omega)
  have next : A 13 11=7 := by
    have step := later.intersection.ports.step13
    have bit := (r.bounds 13 (by decide) 11).2.1
    omega
  have prefix := row_twelve_prefix_core r extra twelfth modes next
  have base := fifteen_depth_twelve_core
    r extra twelfth later.intersection one second correlated prefix
  have middle := fifteen_middle_seam_core r third early base
  have nine := fifteen_nine_tail_core r middle
  have seven := fifteen_seven_tail_core r nine no_adjacent
  have predecessor := fifteen_predecessor_core r extra twelfth seven
  rcases predecessor.branches with small | large
  · exact fifteen_nine_corner_excluded r extra
      (fifteen_nine_corner_core r extra twelfth predecessor small)
  · exact fifteen_seventeen_post20_excluded r
      (fifteen_seventeen_post20_core r extra twelfth
        (fifteen_seventeen_corner_core r extra twelfth predecessor large))

/-- The original First228 observed35/+13 hypotheses exclude M15 when the
actual first seam bit is one, independently of L(12,10). The accepted
physical adjacent-boundary theorem supplies the only non-array premise
used by the generic core. -/
theorem first228_one_first_fifteen_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fifteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=15) : False := by

  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; omega)
  have twelfth : TwelfthBoundary A L H :=
    fields_twelfth_boundary E laws rotation t c (Nat.le_refl _) hc heven ho
  change L 18 7=1 at one
  change A 14 11=15 at fifteen
  have profiles := observed_one_one_profile r extra values inlets
  rcases profiles.2.original.branches with nine | seven
  · have later := nine.original.later
    have full := profiles.2.original.seam
    by_cases zero : L 18 8=0
    · have coefficients := nine_tail_one_zero_coefficient r later.intersection full one zero
      rcases coefficients with twelve | thirteen | seventeen <;> omega
    · have second : L 18 8=1 := by
        have bit := (r.bounds 18 (by decide) 8).2.1
        omega
      have no_adjacent : ¬ (A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧
        L 21 9=0 ∧ H 21 9=0) := by
        intro dual
        have margin : origin (t+20)≤c-10 := by
          have bound := ho (t+20) (by omega) (by omega)
          omega
        have nextColumn : c-10+1=c-9 := by
          have bound := ho (t+20) (by omega) (by omega)
          omega
        apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
          Q hQ rotation (t+20) (c-10) (by omega) margin (by omega)
        · exact dual.1
        · simpa only [L,nextColumn] using dual.2.1
        · simpa only [H,nextColumn] using dual.2.2.1
        · simpa only [L,nextColumn,Nat.add_assoc] using dual.2.2.2.1
        · simpa only [H,nextColumn,Nat.add_assoc] using dual.2.2.2.2
      have third :=
        Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
      have early := shifted_early_profile r values inlets
      exact one_one_fifteen_excluded_core
        r extra twelfth later full third early one second fifteen no_adjacent
  · have zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
    omega

#print axioms UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.one_one_fifteen_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.first228_one_first_fifteen_excluded
end UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction
