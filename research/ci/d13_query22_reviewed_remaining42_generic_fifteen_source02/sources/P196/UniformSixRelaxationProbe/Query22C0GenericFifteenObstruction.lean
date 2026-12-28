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
  have initialModes : OneOneModes A L := by
    rcases later.modes with zz | zo | oz | oo
    · have zero : L 18 7=0 := zz.1
      ((try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have zero : L 18 7=0 := zo.1
      ((try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have zero : L 18 8=0 := oz.2.1
      ((try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear one); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · exact oo.2.2
  have carry : L 13 11+L 15 10=1 := by
    have value := prefix.coefficient1311
    rcases initialModes with six | eight | seven
    · have other := six.1
      ((try clear six); (try clear eight); (try clear seven); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear one); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have other := eight.1
      ((try clear six); (try clear eight); (try clear seven); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear one); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    ((try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear prefix); (try clear correlated); (try clear second); (try clear one); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have low13 : L 13 11=(A 13 12+L 13 12)/10 :=
    twelfth.low10 13 (by decide)
  have digits13 : A 13 12=9 ∨ A 13 12=10 := by
    have upper := z.upper1312
    ((try clear digits13); (try clear a); (try clear step); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear one); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  have modes :
      (A 13 12=9 ∧ L 13 12=1 ∧ A 14 12=9) ∨
      (A 13 12=10 ∧ A 14 12=L 13 12) := by
    rcases digits13 with nine | ten
    · have one : L 13 12=1 := by ((try clear one); (try clear ten); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear a); (try clear step); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
      have next : A 14 12=9 := by
        simpa only [nine,one,z.high1311] using odd13
      exact Or.inl ⟨nine,one,next⟩
    · have rem : (10+L 13 12)%10=L 13 12 := by ((try clear rem); (try clear next); (try clear one); (try clear nine); (try clear ten); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
      have next : A 14 12=L 13 12 := by
        simpa only [ten,z.high1311,rem,Nat.add_zero] using odd13
      exact Or.inr ⟨ten,next⟩
  have digits14 : A 14 12=0 ∨ A 14 12=1 ∨ A 14 12=9 := by
    rcases modes with nine | ten
    · exact Or.inr (Or.inr nine.2.2)
    · have eqn := ten.2; ((try clear nine); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear one); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1411 := (r.bounds 14 (by decide) 11).2.1
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have low14 : L 14 11=(A 14 12+L 14 12)/10 :=
    twelfth.low10 14 (by decide)
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have rem14 : (15+L 14 11)%10=5+L 14 11 := by ((try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear eqn); (try clear nine); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear one); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zero); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have step14 : A 15 11=5+L 14 11+(A 14 12+1)%10 := by
    simpa only [selected,z.high1411,rem14] using even14
  have digits15 : A 15 11=5 ∨ A 15 11=6 ∨ A 15 11=7 := by
    rcases digits14 with zero | one | nine
    · rw [zero] at low14 step14
      change A 15 11=5+L 14 11+1 at step14
      ((try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear rem14); (try clear even14); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · rw [one] at low14 step14
      change A 15 11=5+L 14 11+2 at step14
      ((try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear rem14); (try clear even14); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · rw [nine] at step14
      change A 15 11=5+L 14 11 at step14
      ((try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear step); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a1510 : A 15 10=14 := by
    have step := ports.step14
    have first := one
    ((try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have l1510 : L 15 10=0 := by have sum := z.low_correlation; ((try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    ((try clear h1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bounds15 : 5≤A 15 11 ∧ A 15 11≤7 := by
    rcases digits15 with caseValue | caseValue | caseValue <;> constructor <;> ((try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have smallLow : A 15 11+L 15 11<10 := by ((try clear smallLow); (try clear caseValue); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have smallHigh : A 15 11+1<10 := by ((try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  rw [h1510,Nat.mod_eq_of_lt smallLow,Nat.mod_eq_of_lt smallHigh] at odd15
  have step15 : A 16 11=2*A 15 11+L 15 11+1 := by ((try clear step15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have range16 : 11≤A 16 11 ∧ A 16 11≤16 := by constructor <;> ((try clear range16); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1611 := (r.bounds 16 (by decide) 11).2.1
  have low16 : L 16 10=(A 16 11+L 16 11)/10 :=
    extra.low10 16 (by decide)
  have l1610 : L 16 10=1 := by ((try clear l1610); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  rw [a1610,l1610,h1610,Nat.add_zero] at even16
  change A 17 10=9+(A 16 11)%10 at even16
  have rem16 : A 16 11%10+10=A 16 11 := by ((try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have step16 : A 17 10=2*A 15 11+L 15 11 := by ((try clear step16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have range17 : 10≤A 17 10 ∧ A 17 10≤15 := by constructor <;> ((try clear range17); (try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have rem17Low : (A 17 10+L 17 10)%10+10=A 17 10+L 17 10 := by ((try clear rem17Low); (try clear step16); (try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have rem17High : (A 17 10+1)%10+10=A 17 10+1 := by ((try clear rem17High); (try clear rem17Low); (try clear bit1710); (try clear step16); (try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  rw [correlated.2.2.1] at odd17
  have step17 : A 18 10+19=4*A 15 11+2*L 15 11+L 17 10 := by ((try clear step17); (try clear bit1710); (try clear range17); (try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bounds15); (try clear bit1511); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  have range18 : 1≤A 18 10 ∧ A 18 10≤12 := by constructor <;> ((try clear range18); (try clear odd17); (try clear rem17High); (try clear rem17Low); (try clear range17); (try clear step16); (try clear rem16); (try clear even16); (try clear l1610); (try clear low16); (try clear bit1611); (try clear range16); (try clear step15); (try clear odd15); (try clear smallHigh); (try clear smallLow); (try clear caseValue); (try clear bit); (try clear h1610); (try clear high16); (try clear a1610); (try clear h1510); (try clear high15); (try clear sum); (try clear l1510); (try clear first); (try clear step); (try clear a1510); (try clear zero); (try clear one); (try clear nine); (try clear digits15); (try clear step14); (try clear rem14); (try clear even14); (try clear low14); (try clear bit1412); (try clear bit1411); (try clear eqn); (try clear ten); (try clear digits14); (try clear next); (try clear rem); (try clear modes); (try clear odd13); (try clear upper); (try clear digits13); (try clear low13); (try clear bit1312); (try clear a); (try clear l1311); (try clear z); (try clear h1411); (try clear h1311); (try clear other); (try clear six); (try clear eight); (try clear seven); (try clear value); (try clear carry); (try clear zz); (try clear zo); (try clear oz); (try clear oo); (try clear initialModes); (try clear ports); (try clear selected); (try clear prefix); (try clear correlated); (try clear second); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
  exact ⟨z,selected,correlated,l1311,modes,digits14,step14,digits15,
    a1510,l1510,h1510,a1610,h1610,step15,range16,l1610,step16,range17,step17,range18⟩

private theorem nine_tail_range (x b l s f : Nat)
    (upper : x≤12) (bitb : b≤1) (bitf : f≤1)
    (carry : l=(x+b)/10) (step : s=1+l+(x+1)%10)
    (nextCarry : 1=(s+f)/10) :
    (x=7 ∨ x=8) ∧ l=0 ∧ s=x+2 := by
  have bitl : l≤1 := by ((try clear bitl); (try clear nextCarry); (try clear step); (try clear bitf); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)
  by_cases small : x≤8
  · have zero : l=0 := by ((try clear zero); (try clear bitl); (try clear nextCarry); (try clear step); (try clear bitf); (try clear upper); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)
    have rem : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by ((try clear rem); (try clear zero); (try clear bitl); (try clear nextCarry); (try clear step); (try clear carry); (try clear bitf); (try clear bitb); (try clear upper); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega))
    rw [zero,rem] at step
    exact ⟨by ((try clear rem); (try clear zero); (try clear bitl); (try clear carry); (try clear bitb); (try clear upper); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega),zero,by ((try clear rem); (try clear zero); (try clear small); (try clear bitl); (try clear nextCarry); (try clear carry); (try clear bitf); (try clear bitb); (try clear upper); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)⟩
  · by_cases nine : x=9
    · rw [nine] at step
      change s=1+l at step
      ((try clear nine); (try clear rem); (try clear zero); (try clear small); (try clear carry); (try clear bitb); (try clear upper); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)
    · have rem : (x+1)%10+10=x+1 := by ((try clear rem); (try clear zero); (try clear bitl); (try clear nextCarry); (try clear step); (try clear carry); (try clear bitf); (try clear bitb); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)
      ((try clear nine); (try clear zero); (try clear small); (try clear carry); (try clear bitb); (try clear x); (try clear b); (try clear l); (try clear s); (try clear f); omega)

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
  have l197 : L 19 7=0 := by ((try clear l197); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have low196 : L 19 6=(A 19 7+L 19 7)/10 :=
    r.low 19 (by decide) 6 (by decide) (by decide)
  have l196 : L 19 6=0 := by
    simpa only [early.coefficient197,l197] using low196
  have odd196 : A 20 6=(A 19 6+L 19 6)%10+(A 19 6+H 19 5)%10 :=
    r.odd 19 (by decide) (by decide) 6 (by decide) (by decide)
  have small206 : A 20 6≤1 := by
    rw [early.coefficient196,l196] at odd196
    have bit := (r.bounds 19 (by decide) 5).2.2
    ((try clear small206); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have high206 : H 20 6=(A 20 6+H 20 5)/10 :=
    r.high 20 (by decide) 6 (by decide) (by decide)
  have h206 : H 20 6=0 := by
    have bit := (r.bounds 20 (by decide) 5).2.2
    ((try clear h206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have odd197 : A 20 7=(A 19 7+L 19 7)%10+(A 19 7+H 19 6)%10 :=
    r.odd 19 (by decide) (by decide) 7 (by decide) (by decide)
  have a207 : A 20 7=9 := by
    simpa only [early.coefficient197,l197,early.high196] using odd197
  have high207 : H 20 7=(A 20 7+H 20 6)/10 :=
    r.high 20 (by decide) 7 (by decide) (by decide)
  have h207 : H 20 7=0 := by simpa only [a207,h206] using high207
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have rem198 : (7+L 19 8)%10=7+L 19 8 := Nat.mod_eq_of_lt (by ((try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear bit); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega))
  have form208 : A 20 8=15+L 19 8 := by
    rw [a198,early.high197,rem198] at odd198
    ((try clear form208); (try clear rem198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear bit); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have low207 : L 20 7=(A 20 8+L 20 8)/10 :=
    r.low 20 (by decide) 7 (by decide) (by decide)
  have l207 : L 20 7=1 := by ((try clear l207); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear bit); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have even207 : A 21 7=(A 20 7+L 20 7)%10+(A 20 8+H 20 7)%10 :=
    r.even 20 (by decide) (by decide) 7 (by decide) (by decide)
  have nineOne : (9+1 : Nat)%10=0 := by decide
  simp only [a207,l207,h207,nineOne,Nat.zero_add,Nat.add_zero] at even207
  have rem208 : A 20 8%10+10=A 20 8 := by ((try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear bit); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have form217 : A 21 7=5+L 19 8 := by ((try clear form217); (try clear nineOne); (try clear l207); (try clear low207); (try clear bit208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear bit); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have high216 : H 21 6=(A 21 6+H 21 5)/10 :=
    r.high 21 (by decide) 6 (by decide) (by decide)
  have h216 : H 21 6=1 := by
    have a := early.coefficient216
    have bit := (r.bounds 21 (by decide) 5).2.2
    ((try clear h216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have bit217 := (r.bounds 21 (by decide) 7).2.1
  have lowSmall : A 21 7+L 21 7<10 := by ((try clear lowSmall); (try clear bit); (try clear a); (try clear h216); (try clear high216); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have highSmall : A 21 7+1<10 := by ((try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear bit); (try clear a); (try clear h216); (try clear high216); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h216,Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at odd217
  have form227 : A 22 7=11+2*L 19 8+L 21 7 := by ((try clear form227); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear bit); (try clear a); (try clear h216); (try clear high216); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have bit227 := (r.bounds 22 (by decide) 7).2.1
  have low226 : L 22 6=(A 22 7+L 22 7)/10 :=
    r.low 22 (by decide) 6 (by decide) (by decide)
  have l226 : L 22 6=1 := by ((try clear l226); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit); (try clear a); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have high226 : H 22 6=(A 22 6+H 22 5)/10 :=
    r.high 22 (by decide) 6 (by decide) (by decide)
  have h226 : H 22 6=0 := by
    have a := early.coefficient226
    have bit := (r.bounds 22 (by decide) 5).2.2
    ((try clear h226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have even226 : A 23 6=(A 22 6+L 22 6)%10+(A 22 7+H 22 6)%10 :=
    r.even 22 (by decide) (by decide) 6 (by decide) (by decide)
  rw [early.coefficient226,l226,h226,Nat.add_zero] at even226
  change A 23 6=3+A 22 7%10 at even226
  have rem227 : A 22 7%10+10=A 22 7 := by ((try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have form236 : A 23 6+7=A 22 7 := by ((try clear form236); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have seam : A 23 6=6+2*L 26 4 := third.left_seam.2.1
  have selection : L 19 8=1 ∧ L 21 7=0 ∧ L 26 4=0 := by
    constructor
    · ((try clear selection); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
    · constructor <;> ((try clear selection); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a208 : A 20 8=16 := by ((try clear a208); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a217 : A 21 7=6 := by ((try clear a217); (try clear a208); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a227 : A 22 7=13 := by ((try clear a227); (try clear a217); (try clear a208); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a236 : A 23 6=6 := by ((try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear form236); (try clear rem227); (try clear even226); (try clear bit); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a189 : A 18 9=11 := p.correlated.2.2.2.1
  have high189 : H 18 9=(A 18 9+H 18 8)/10 :=
    r.high 18 (by decide) 9 (by decide) (by decide)
  have h189 : H 18 9=1 := by
    have bit := (r.bounds 18 (by decide) 8).2.2
    ((try clear h189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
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
  have rem189 : (11+L 18 9)%10=1+L 18 9 := by ((try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have form199 : A 19 9=1+L 18 9+(A 18 10+1)%10 := by
    simpa only [a189,h189,rem189] using even189
  have low198 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have tail := nine_tail_range (A 18 10) (L 18 10) (L 18 9) (A 19 9) (L 19 9)
    p.range1810.2 bit1810 bit199 low189 form199
    (by simpa only [selection.1] using low198)
  have range18 : 7≤A 18 10 ∧ A 18 10≤8 := by
    rcases tail.1 with caseValue | caseValue <;> constructor <;> ((try clear range18); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have middle : A 15 11=6 ∧ L 15 11=1 := by
    have step := p.step1710
    rcases p.coefficient1511 with five | six | seven
    · ((try clear six); (try clear seven); (try clear middle); (try clear caseValue); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
    · exact ⟨six,by ((try clear five); (try clear seven); (try clear middle); (try clear caseValue); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)⟩
    · ((try clear five); (try clear six); (try clear middle); (try clear caseValue); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear a); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a1611 : A 16 11=14 := by
    simpa only [middle.1,middle.2] using p.step1511
  have a1710 : A 17 10=13 := by
    simpa only [middle.1,middle.2] using p.step1610
  have a1810 : A 18 10=7+L 17 10 := by
    have step := p.step1710
    have a := middle.1
    have v := middle.2
    ((try clear a1810); (try clear a1710); (try clear a1611); (try clear five); (try clear six); (try clear seven); (try clear middle); (try clear bit1710); (try clear bit1511); (try clear caseValue); (try clear range18); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have a199 : A 19 9=9+L 17 10 := by
    have next := tail.2.2
    ((try clear a199); (try clear v); (try clear a); (try clear step); (try clear a1710); (try clear a1611); (try clear five); (try clear six); (try clear seven); (try clear middle); (try clear bit1710); (try clear bit1511); (try clear caseValue); (try clear range18); (try clear tail); (try clear low198); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit199); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
  have zeroTail : L 17 10=0 → L 19 9=1 := by
    intro zero
    have one := selection.1
    ((try clear zeroTail); (try clear next); (try clear v); (try clear a); (try clear step); (try clear a1810); (try clear a1710); (try clear a1611); (try clear five); (try clear six); (try clear seven); (try clear middle); (try clear bit1710); (try clear bit1511); (try clear caseValue); (try clear range18); (try clear tail); (try clear form199); (try clear rem189); (try clear even189); (try clear low189); (try clear bit1810); (try clear bit189); (try clear h198); (try clear high198); (try clear bit); (try clear h189); (try clear high189); (try clear a189); (try clear a236); (try clear a227); (try clear a217); (try clear a208); (try clear selection); (try clear seam); (try clear form236); (try clear rem227); (try clear even226); (try clear h226); (try clear high226); (try clear l226); (try clear low226); (try clear bit227); (try clear form227); (try clear odd217); (try clear highSmall); (try clear lowSmall); (try clear bit217); (try clear h216); (try clear high216); (try clear form217); (try clear rem208); (try clear nineOne); (try clear even207); (try clear l207); (try clear low207); (try clear bit208); (try clear form208); (try clear rem198); (try clear odd198); (try clear h207); (try clear high207); (try clear a207); (try clear odd197); (try clear h206); (try clear high206); (try clear small206); (try clear odd196); (try clear l196); (try clear low196); (try clear l197); (try clear low197); (try clear bit198); (try clear a198); (try clear p); (try clear early); (try clear third); (try clear r); omega)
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
  have rem208 : (16+L 20 8)%10=6+L 20 8 := by ((try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
  have zeroStep : L 17 10=0 →
      A 20 9=9 ∧ L 20 8=L 20 9 ∧ A 21 8=6+L 20 9 := by
    intro zero
    have l199 := p.zero_tail zero
    have a199 : A 19 9=9 := by
      have eq := p.coefficient199
      ((try clear a199); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    have a209 : A 20 9=9 := by
      simpa only [a199,l199,p.high198] using odd199
    have l208 : L 20 8=L 20 9 := by ((try clear l208); (try clear eq); (try clear a199); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    have step := even208
    rw [p.coefficient208,h208,a209,rem208] at step
    change A 21 8=6+L 20 8+0 at step
    exact ⟨a209,l208,by ((try clear a209); (try clear eq); (try clear a199); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)⟩
  have oneStep : L 17 10=1 →
      A 20 9=L 19 9 ∧ L 20 8=0 ∧ A 21 8=7+L 19 9 := by
    intro one
    have a199 : A 19 9=10 := by
      have eq := p.coefficient199
      ((try clear a199); (try clear oneStep); (try clear step); (try clear l208); (try clear a209); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    have rem199 : (10+L 19 9)%10=L 19 9 := by ((try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear step); (try clear l208); (try clear a209); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit1710); (try clear p); (try clear r); omega)
    have step := odd199
    rw [a199,p.high198,rem199] at step
    change A 20 9=L 19 9+0 at step
    have a209 : A 20 9=L 19 9 := by ((try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear l208); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    have l208 : L 20 8=0 := by ((try clear l208); (try clear step); (try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit208); (try clear bit1710); (try clear p); (try clear r); omega)
    have remNext : (L 19 9+1)%10=L 19 9+1 := Nat.mod_eq_of_lt (by ((try clear remNext); (try clear l208); (try clear a209); (try clear step); (try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit1710); (try clear p); (try clear r); omega))
    have next := even208
    rw [p.coefficient208,h208,a209,l208,remNext] at next
    change A 21 8=6+(L 19 9+1) at next
    exact ⟨a209,l208,by ((try clear remNext); (try clear l208); (try clear a209); (try clear step); (try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)⟩
  have range218 : 5≤A 21 8 ∧ A 21 8≤8 := by
    have modes : L 17 10=0 ∨ L 17 10=1 := by ((try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear step); (try clear rem199); (try clear eq); (try clear a199); (try clear one); (try clear oneStep); (try clear l199); (try clear zero); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear p); (try clear r); omega)
    rcases modes with zero | one
    · have step := zeroStep zero
      constructor <;> ((try clear zero); (try clear one); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    · have step := oneStep one
      constructor <;> ((try clear zero); (try clear one); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit1710); (try clear p); (try clear r); omega)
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
        ((try clear six); (try clear seven); (try clear correlation); (try clear zero); (try clear zeroRows); (try clear later); (try clear one); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
      · have z := seven.1
        have g := seven.2.2.1
        ((try clear six); (try clear seven); (try clear correlation); (try clear zero); (try clear zeroRows); (try clear later); (try clear one); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    exact ⟨p.zero_tail zero,step.1,step.2.1,step.2.2,correlation⟩
  have oneRows : L 17 10=1 →
      L 19 9=0 ∧ A 20 9=0 ∧ L 20 8=0 ∧ LateSevenRows A L := by
    intro one
    have step := oneStep one
    rcases later.branches with six | seven
    · have z := six.1
      ((try clear six); (try clear seven); (try clear one); (try clear oneRows); (try clear g); (try clear correlation); (try clear zero); (try clear zeroRows); (try clear later); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega)
    · have z := seven.1
      exact ⟨by ((try clear six); (try clear seven); (try clear one); (try clear oneRows); (try clear g); (try clear correlation); (try clear zero); (try clear zeroRows); (try clear later); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega),by ((try clear six); (try clear seven); (try clear one); (try clear oneRows); (try clear g); (try clear correlation); (try clear zero); (try clear zeroRows); (try clear later); (try clear modes); (try clear range218); (try clear next); (try clear remNext); (try clear l208); (try clear a209); (try clear rem199); (try clear eq); (try clear a199); (try clear oneStep); (try clear l199); (try clear zeroStep); (try clear rem208); (try clear even208); (try clear low208); (try clear odd199); (try clear h208); (try clear high208); (try clear bit209); (try clear bit208); (try clear bit199); (try clear bit1710); (try clear p); (try clear r); omega),step.2.1,seven⟩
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
    ((try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear p); (try clear r); omega)
  have a199 : A 19 9=10 := by
    have eq := p.original.coefficient199
    ((try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear p); (try clear r); omega)
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=0 := by
    simpa only [a1810,p.original.high189] using high1810
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1810 : (8+L 18 10)%10=8+L 18 10 := Nat.mod_eq_of_lt (by ((try clear rem1810); (try clear even1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega))
  have lower1910 : 8≤A 19 10 := by
    rw [a1810,h1810,rem1810] at even1810
    ((try clear lower1910); (try clear rem1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have small1910 : A 19 10+L 19 10<10 := by ((try clear small1910); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=1 := by
    simpa only [a199,p.original.high198] using high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [h199,Nat.mod_eq_of_lt small1910] at odd1910
  have modes2010 : A 20 10=9 ∨ A 20 10=17 ∨ A 20 10=18 := by
    have modes : A 19 10=8 ∨ A 19 10=9 := by ((try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear low199); (try clear bit1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
    rcases modes with eight | nine
    · rw [eight] at odd1910
      change A 20 10=8+L 19 10+9 at odd1910
      ((try clear eight); (try clear nine); (try clear modes); (try clear modes2010); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
    · rw [nine] at odd1910
      change A 20 10=9+L 19 10+0 at odd1910
      ((try clear eight); (try clear modes); (try clear modes2010); (try clear h199); (try clear high199); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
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
  have rem209 : L 20 9%10=L 20 9 := Nat.mod_eq_of_lt (by ((try clear rem209); (try clear even209); (try clear low209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear nine); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega))
  rw [a209,h209,Nat.zero_add,Nat.add_zero,rem209] at even209
  have lower219 : 8≤A 21 9 := by
    rcases modes2010 with nine | seventeen | eighteen
    · rw [nine] at even209
      change A 21 9=L 20 9+9 at even209
      ((try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
    · rw [seventeen] at even209
      change A 21 9=L 20 9+7 at even209
      ((try clear nine); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear bit209); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
    · rw [eighteen] at even209
      change A 21 9=L 20 9+8 at even209
      ((try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=0 := p.late.inlet218
  have small219 : A 21 9+L 21 9<10 := by ((try clear small219); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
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
  have small219base : A 21 9<10 := by ((try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  rw [h218,Nat.add_zero,Nat.mod_eq_of_lt small219,
    Nat.mod_eq_of_lt small219base] at odd219
  have range229 : 16≤A 22 9 ∧ A 22 9≤18 := by
    constructor <;> ((try clear range229); (try clear small219base); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have l228 : L 22 8=1 := by ((try clear l228); (try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear small219); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have a228 : A 22 8=14 := seven.2.2.2.1
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 7).2.2
    ((try clear h228); (try clear l228); (try clear low228); (try clear bit229); (try clear range229); (try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear small219); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have even228 : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
    r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
  rw [a228,l228,h228] at even228
  change A 23 8=5+(A 22 9+1)%10 at even228
  have rem229 : (A 22 9+1)%10+10=A 22 9+1 := by ((try clear rem229); (try clear even228); (try clear bit); (try clear h228); (try clear high228); (try clear a228); (try clear l228); (try clear low228); (try clear bit229); (try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear small219); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have lower238 : 12≤A 23 8 := by ((try clear lower238); (try clear bit); (try clear h228); (try clear high228); (try clear a228); (try clear l228); (try clear low228); (try clear bit229); (try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear small219); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)
  have l237 : L 23 7=0 := seven.2.2.2.2.2.1
  have low237 : L 23 7=(A 23 8+L 23 8)/10 :=
    r.low 23 (by decide) 7 (by decide) (by decide)
  ((try clear rem229); (try clear even228); (try clear bit); (try clear h228); (try clear high228); (try clear a228); (try clear l228); (try clear low228); (try clear bit229); (try clear range229); (try clear small219base); (try clear odd219); (try clear h218); (try clear high218); (try clear h217); (try clear high217); (try clear small219); (try clear l218); (try clear low218); (try clear nine); (try clear seventeen); (try clear eighteen); (try clear lower219); (try clear rem209); (try clear even209); (try clear low209); (try clear bit209); (try clear bit2010); (try clear h209); (try clear high209); (try clear eight); (try clear modes); (try clear modes2010); (try clear odd1910); (try clear h199); (try clear high199); (try clear small1910); (try clear low199); (try clear bit1910); (try clear lower1910); (try clear rem1810); (try clear even1810); (try clear bit1810); (try clear h1810); (try clear high1810); (try clear eq); (try clear a199); (try clear a1810); (try clear a209); (try clear l199); (try clear seven); (try clear selected); (try clear one); (try clear p); (try clear r); omega)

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
    · have one : L 17 10=1 := by ((try clear one); (try clear zero); (try clear attached); (try clear p); (try clear r); omega)
      exact False.elim (fifteen_ten_tail_excluded r attached one)
  have selected := attached.zero_rows zero
  have a1810 : A 18 10=7 := by
    have eq := p.coefficient1810
    ((try clear a1810); (try clear selected); (try clear one); (try clear hzero); (try clear bit); (try clear attached); (try clear p); (try clear r); omega)
  have a199 : A 19 9=9 := by
    have eq := p.coefficient199
    ((try clear a199); (try clear a1810); (try clear selected); (try clear one); (try clear hzero); (try clear bit); (try clear attached); (try clear p); (try clear r); omega)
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
    ((try clear a218); (try clear h209); (try clear high209); (try clear p); (try clear r); omega)
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    have bit := (r.bounds 21 (by decide) 7).2.2
    ((try clear h218); (try clear eq); (try clear h209); (try clear high209); (try clear zero); (try clear p); (try clear r); omega)
  have low218 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=0 := p.original.late.inlet218
  have small219 : A 21 9+L 21 9<10 := by ((try clear small219); (try clear bit); (try clear h218); (try clear high218); (try clear eq); (try clear a218); (try clear h209); (try clear high209); (try clear zero); (try clear p); (try clear r); omega)
  have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [p.coefficient209,zero,h209] at even209
  change A 21 9=9+(A 20 10+1)%10 at even209
  have bound2010 := (r.bounds 20 (by decide) 10).1
  have a2010 : A 20 10=9 := by ((try clear a2010); (try clear l218); (try clear low218); (try clear bit); (try clear h218); (try clear high218); (try clear eq); (try clear a218); (try clear h209); (try clear high209); (try clear zero); (try clear p); (try clear r); omega)
  have a219 : A 21 9=9 := by ((try clear a219); (try clear bound2010); (try clear small219); (try clear l218); (try clear low218); (try clear bit); (try clear h218); (try clear high218); (try clear eq); (try clear a218); (try clear h209); (try clear high209); (try clear zero); (try clear p); (try clear r); omega)
  have l219 : L 21 9=0 := by ((try clear l219); (try clear a2010); (try clear bound2010); (try clear even209); (try clear l218); (try clear low218); (try clear bit); (try clear h218); (try clear high218); (try clear eq); (try clear a218); (try clear h209); (try clear high209); (try clear zero); (try clear p); (try clear r); omega)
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
    ((try clear one209); (try clear zero); (try clear no_adjacent); (try clear p); (try clear r); omega)
  have zero284 : L 28 4=0 := by
    have corr := p.right_correlation
    ((try clear zero284); (try clear bit); (try clear zero); (try clear nonzero); (try clear no_adjacent); (try clear p); (try clear r); omega)
  have seven : LateSevenRows A L := by
    rcases p.original.late.branches with six | seven
    · have bad : L 28 4=1 := six.2.2.1
      ((try clear six); (try clear seven); (try clear corr); (try clear bit); (try clear one209); (try clear zero); (try clear nonzero); (try clear no_adjacent); (try clear p); (try clear r); omega)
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
  have qchoice : q=9 ∨ 14≤q := by ((try clear qchoice); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
  have smallZU : z+u<10 := by ((try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
  have rem14 : (14+f)%10=4+f := by ((try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
  have rem7 : (7+k)%10=7+k := Nat.mod_eq_of_lt (by ((try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega))
  rw [rem14] at even16
  rw [rem7] at even18
  rcases acases with nine | ten
  · have eone : e=1 := by ((try clear eone); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have xnine : x=9 := by simpa only [nine,eone] using odd15
    have zform : z=4+f := by simpa only [xnine] using even16
    have remZU : (z+u)%10=z+u := Nat.mod_eq_of_lt smallZU
    have remZ : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by ((try clear remZ); (try clear remZU); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega))
    rw [remZU,remZ] at odd17
    have yform : y=9+2*f+u := by ((try clear yform); (try clear remZ); (try clear remZU); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    by_cases fzero : f=0
    · have gzero : g=0 := by ((try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have uzero : u=0 := by
        by_cases zero : u=0
        · exact zero
        · have uone : u=1 := by ((try clear uone); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
          have yten : y=10 := by ((try clear yten); (try clear zero); (try clear uzero); (try clear gzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
          have kone : k=1 := by ((try clear kone); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
          have qeight : q=8 := by simpa only [kone,yten] using even18
          ((try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have ynine : y=9 := by ((try clear ynine); (try clear qeight); (try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear gzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have kh : k=h := by ((try clear kh); (try clear qeight); (try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have qform : q=16+k := by
        rw [ynine] at even18
        change q=7+k+9 at even18
        ((try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      exact Or.inr ⟨nine,eone,xnine,fzero,gzero,by ((try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),uzero,ynine,kh,qform⟩
    · have fone : f=1 := by ((try clear fone); (try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear kone); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have kone : k=1 := by ((try clear kone); (try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have remY : y%10+10=y := by ((try clear remY); (try clear kone); (try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have qform : q=9+u := by ((try clear qform); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have qnine : q=9 := by
        rcases qchoice with exactNine | large
        · exact exactNine
        · ((try clear exactNine); (try clear qnine); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have vone : v=1 := by ((try clear vone); (try clear exactNine); (try clear large); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      have snine : s=9 := by simpa only [qnine,vone] using odd19
      have lone : l=1 := by ((try clear lone); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
      exact Or.inl ⟨qnine,vone,snine,lone,by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear remY); (try clear kone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),kone⟩
  · have remE : (10+e)%10=e := by ((try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have xe : x=e := by
      rw [ten,remE] at odd15
      change x=e+0 at odd15
      ((try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear fzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have fzero : f=0 := by ((try clear fzero); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have remX : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by ((try clear remX); (try clear fzero); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega))
    rw [fzero,remX] at even16
    have zform : z=5+e := by ((try clear zform); (try clear remX); (try clear fzero); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear remZ); (try clear remZU); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have remZU : (z+u)%10=z+u := Nat.mod_eq_of_lt smallZU
    have remZ : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by ((try clear remZ); (try clear remZU); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear yform); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega))
    rw [remZU,remZ] at odd17
    have yform : y=11+2*e+u := by ((try clear yform); (try clear remZ); (try clear remZU); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have kone : k=1 := by ((try clear kone); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have remY : y%10+10=y := by ((try clear remY); (try clear kone); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have qform : q=9+2*e+u := by ((try clear qform); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have qnine : q=9 := by
      rcases qchoice with exactNine | large
      · exact exactNine
      · ((try clear exactNine); (try clear qnine); (try clear remY); (try clear kone); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear vone); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bg); (try clear bf); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have vone : v=1 := by ((try clear vone); (try clear exactNine); (try clear large); (try clear qform); (try clear remY); (try clear kone); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear lone); (try clear snine); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    have snine : s=9 := by simpa only [qnine,vone] using odd19
    have lone : l=1 := by ((try clear lone); (try clear vone); (try clear exactNine); (try clear large); (try clear qnine); (try clear qform); (try clear remY); (try clear kone); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega)
    exact Or.inl ⟨qnine,vone,snine,lone,by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear remY); (try clear kone); (try clear yform); (try clear remZ); (try clear remZU); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear remY); (try clear kone); (try clear yform); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),by ((try clear lone); (try clear snine); (try clear vone); (try clear exactNine); (try clear large); (try clear remY); (try clear kone); (try clear remZ); (try clear remZU); (try clear zform); (try clear remX); (try clear fzero); (try clear xe); (try clear remE); (try clear fone); (try clear kh); (try clear ynine); (try clear qeight); (try clear yten); (try clear uone); (try clear zero); (try clear uzero); (try clear gzero); (try clear xnine); (try clear eone); (try clear nine); (try clear ten); (try clear rem7); (try clear rem14); (try clear smallZU); (try clear qchoice); (try clear low20); (try clear odd19); (try clear low19); (try clear even18); (try clear low18); (try clear odd17); (try clear low17); (try clear even16); (try clear low16); (try clear odd15); (try clear low15); (try clear bq); (try clear bl); (try clear bv); (try clear bk); (try clear bh); (try clear bu); (try clear bg); (try clear bf); (try clear be); (try clear acases); (try clear a); (try clear e); (try clear x); (try clear f); (try clear g); (try clear z); (try clear u); (try clear y); (try clear h); (try clear k); (try clear q); (try clear v); (try clear s); (try clear l); omega),kone⟩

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
      have remLow : L 14 12%10=L 14 12 := Nat.mod_eq_of_lt (by ((try clear remLow); (try clear h1412); (try clear zero); (try clear one); (try clear nine); (try clear upper1512); (try clear even1412); (try clear low1411); (try clear high1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega))
      have remHigh : A 14 13%10<10 := Nat.mod_lt _ (by decide)
      rw [zero,h1412,Nat.zero_add,Nat.add_zero,remLow] at even1412
      ((try clear remLow); (try clear h1412); (try clear zero); (try clear one); (try clear nine); (try clear upper1512); (try clear low1411); (try clear high1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have step := base.step1411
      have value := mid.coefficient1511
      rw [one] at step
      change A 15 11=5+L 14 11+2 at step
      ((try clear remHigh); (try clear remLow); (try clear h1412); (try clear zero); (try clear one); (try clear nine); (try clear upper1512); (try clear even1412); (try clear low1411); (try clear high1412); (try clear bit1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have step := base.step1411
      have value := mid.coefficient1511
      rw [nine] at step
      change A 15 11=5+L 14 11+0 at step
      have l1411 : L 14 11=1 := by ((try clear l1411); (try clear remHigh); (try clear remLow); (try clear h1412); (try clear zero); (try clear one); (try clear nine); (try clear upper1512); (try clear even1412); (try clear low1411); (try clear high1412); (try clear bit1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      have l1412 : L 14 12=1 := by ((try clear l1412); (try clear value); (try clear step); (try clear remHigh); (try clear remLow); (try clear h1412); (try clear zero); (try clear one); (try clear upper1512); (try clear even1412); (try clear high1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      have h1412 : H 14 12=1 := by
        simpa only [nine,base.original.high1411] using high1412
      rw [nine,l1412,h1412] at even1412
      change A 15 12=0+(A 14 13+1)%10 at even1412
      have rem : (A 14 13+1)%10<10 := Nat.mod_lt _ (by decide)
      ((try clear h1412); (try clear l1412); (try clear l1411); (try clear value); (try clear step); (try clear remHigh); (try clear remLow); (try clear zero); (try clear one); (try clear nine); (try clear upper1512); (try clear low1411); (try clear high1412); (try clear bit1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit1512 := (r.bounds 15 (by decide) 12).2.1
  have low1511 : L 15 11=(A 15 12+L 15 12)/10 :=
    twelfth.low10 15 (by decide)
  have one1511 : 1=(A 15 12+L 15 12)/10 := by
    simpa only [mid.inlet1511] using low1511
  have acases : A 15 12=9 ∨ A 15 12=10 := by ((try clear acases); (try clear low1511); (try clear rem); (try clear h1412); (try clear l1412); (try clear l1411); (try clear value); (try clear step); (try clear remHigh); (try clear remLow); (try clear zero); (try clear one); (try clear nine); (try clear even1412); (try clear low1411); (try clear high1412); (try clear bit1412); (try clear base); (try clear mid); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
  have remLow : (11+L 18 11)%10=1+L 18 11 := by ((try clear remLow); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
  have a1911 : A 19 11=9 := by ((try clear a1911); (try clear h1910); (try clear remLow); (try clear h1811); (try clear a1811); (try clear a2010); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have l1911 : L 19 11=1 := by ((try clear l1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear bit2011); (try clear remHigh); (try clear remLow); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a2011 : A 20 11=9 := by
    simpa only [a1911,l1911] using odd1911
  have l2011 : L 20 11=1 := by ((try clear l2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low1910); (try clear bit1911); (try clear remHigh); (try clear remLow); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    · have one : L 19 12=1 := by ((try clear one); (try clear upper2012); (try clear bound1912); (try clear odd1912); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear remHigh); (try clear remLow); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      have next : A 20 12=9 := by
        simpa only [nineValue,one] using odd1912
      ((try clear one); (try clear nineValue); (try clear upper2012); (try clear bit1912); (try clear bound1912); (try clear odd1912); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear remHigh); (try clear remLow); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have lower : 10≤A 19 12 := by ((try clear lower); (try clear next); (try clear one); (try clear upper2012); (try clear bound1912); (try clear odd1912); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear remHigh); (try clear remLow); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      have remLow : (A 19 12+L 19 12)%10+10=A 19 12+L 19 12 := by ((try clear remLow); (try clear next); (try clear one); (try clear nineValue); (try clear upper2012); (try clear odd1912); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear remHigh); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      have remHigh : A 19 12%10+10=A 19 12 := by ((try clear remHigh); (try clear remLow); (try clear next); (try clear one); (try clear nineValue); (try clear upper2012); (try clear bit1912); (try clear odd1912); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
      ((try clear lower); (try clear next); (try clear one); (try clear nineValue); (try clear upper2012); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low2011 : L 20 11=(A 20 12+L 20 12)/10 :=
    twelfth.low10 20 (by decide)
  have bit2012 := (r.bounds 20 (by decide) 12).2.1
  have range2012 : 9≤A 20 12 ∧ A 20 12≤17 := by
    constructor <;> ((try clear range2012); (try clear remHigh); (try clear remLow); (try clear lower); (try clear next); (try clear one); (try clear nineValue); (try clear bit1912); (try clear bound1912); (try clear odd1912); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have even2011 : A 21 11=(A 20 11+L 20 11)%10+(A 20 12+H 20 11)%10 :=
    extra.even11 20 (by decide) (by decide)
  rw [a2011,l2011,h2011] at even2011
  change A 21 11=0+(A 20 12+1)%10 at even2011
  have upper2111 : A 21 11≤8 := by ((try clear upper2111); (try clear bit2012); (try clear low2011); (try clear remHigh); (try clear remLow); (try clear lower); (try clear next); (try clear one); (try clear nineValue); (try clear upper2012); (try clear bit1912); (try clear bound1912); (try clear odd1912); (try clear low1911); (try clear h2011); (try clear h2010); (try clear h209); (try clear h1911); (try clear l2011); (try clear a2011); (try clear l1911); (try clear a1911); (try clear odd1911); (try clear h1910); (try clear low2010); (try clear low1910); (try clear bit2011); (try clear bit1911); (try clear bit1811); (try clear even1811); (try clear h1811); (try clear a1811); (try clear l2010); (try clear a2010); (try clear l1910); (try clear a1910); (try clear n); (try clear nine); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
  have a1712 : A 17 12=9 := by ((try clear a1712); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have l1712 : L 17 12=0 := by ((try clear l1712); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have h1711 : H 17 11=0 := by
    simpa only [a1711,p.high1710] using (extra.high11 17 (by decide))
  have a1812 : A 18 12=18 := by
    simpa only [a1712,l1712,h1711] using
      (twelfth.odd11 17 (by decide) (by decide))
  have low1811 : L 18 11=(A 18 12+L 18 12)/10 :=
    twelfth.low10 18 (by decide)
  have l1811 : L 18 11=1 := by
    have bit := (r.bounds 18 (by decide) 12).2.1
    ((try clear l1811); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have l1810 : L 18 10=1 := by ((try clear l1810); (try clear bit); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a1910 : A 19 10=17 := by ((try clear a1910); (try clear bit); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have h1811 : H 18 11=0 := by
    simpa only [a1811,p.high1810] using (extra.high11 18 (by decide))
  have a1911 : A 19 11=8 := by
    simpa only [a1811,l1811,a1812,h1811] using
      (extra.even11 18 (by decide) (by decide))
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have low1910 : L 19 10=(A 19 11+L 19 11)/10 :=
    extra.low10 19 (by decide)
  have l1910 : L 19 10=0 := by ((try clear l1910); (try clear h1811); (try clear a1910); (try clear l1810); (try clear bit); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a2010 : A 20 10=14 := by
    simpa only [a1910,l1910,p.high199] using
      (r.odd 19 (by decide) (by decide) 10 (by decide) (by decide))
  have h1910 : H 19 10=1 := by
    simpa only [a1910,p.high199] using
      (r.high 19 (by decide) 10 (by decide) (by decide))
  have odd1911 : A 20 11=(A 19 11+L 19 11)%10+(A 19 11+H 19 10)%10 :=
    extra.odd11 19 (by decide) (by decide)
  have rem1911 : (8+L 19 11)%10=8+L 19 11 := Nat.mod_eq_of_lt (by ((try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear bit); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega))
  rw [a1911,h1910,rem1911] at odd1911
  change A 20 11=8+L 19 11+9 at odd1911
  have form2011 : A 20 11=17+L 19 11 := by ((try clear form2011); (try clear rem1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear bit1911); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear bit); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low2010 : L 20 10=(A 20 11+L 20 11)/10 :=
    extra.low10 20 (by decide)
  have l2010 : L 20 10=1 := by
    have bit := (r.bounds 20 (by decide) 11).2.1
    ((try clear l2010); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
  have rem2011 : (A 20 11+1)%10=8+L 19 11 := by ((try clear rem2011); (try clear even2010); (try clear h2010); (try clear a219); (try clear h209); (try clear bit); (try clear l2010); (try clear low2010); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  rw [a2010,l2010,h2010,rem2011] at even2010
  change A 21 10=5+(8+L 19 11) at even2010
  have form2110 : A 21 10=13+L 19 11 := by ((try clear form2110); (try clear rem2011); (try clear h2010); (try clear a219); (try clear h209); (try clear bit); (try clear l2010); (try clear low2010); (try clear form2011); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear bit1911); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low219 : L 21 9=(A 21 10+L 21 10)/10 :=
    r.low 21 (by decide) 9 (by decide) (by decide)
  have l219 : L 21 9=1 := by
    have bit := (r.bounds 21 (by decide) 10).2.1
    ((try clear l219); (try clear rem2011); (try clear even2010); (try clear h2010); (try clear a219); (try clear h209); (try clear l2010); (try clear low2010); (try clear form2011); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a218 : A 21 8=7 := p.original.seven.1
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    have bit := (r.bounds 21 (by decide) 7).2.2
    ((try clear h218); (try clear l219); (try clear low219); (try clear form2110); (try clear rem2011); (try clear even2010); (try clear h2010); (try clear a219); (try clear h209); (try clear l2010); (try clear low2010); (try clear form2011); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear bit1911); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a229 : A 22 9=11 := by
    simpa only [a219,l219,h218] using
      (r.odd 21 (by decide) (by decide) 9 (by decide) (by decide))
  have low228 : L 22 8=(A 22 9+L 22 9)/10 :=
    r.low 22 (by decide) 8 (by decide) (by decide)
  have l228 : L 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 9).2.1
    ((try clear l228); (try clear h218); (try clear high218); (try clear a218); (try clear l219); (try clear low219); (try clear form2110); (try clear rem2011); (try clear even2010); (try clear h2010); (try clear a219); (try clear h209); (try clear l2010); (try clear low2010); (try clear form2011); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear bit1911); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a228 : A 22 8=14 := p.original.seven.2.2.2.1
  have high228 : H 22 8=(A 22 8+H 22 7)/10 :=
    r.high 22 (by decide) 8 (by decide) (by decide)
  have h228 : H 22 8=1 := by
    have bit := (r.bounds 22 (by decide) 7).2.2
    ((try clear h228); (try clear l228); (try clear low228); (try clear a229); (try clear h218); (try clear high218); (try clear a218); (try clear l219); (try clear low219); (try clear form2110); (try clear rem2011); (try clear even2010); (try clear h2010); (try clear a219); (try clear h209); (try clear l2010); (try clear low2010); (try clear form2011); (try clear rem1911); (try clear odd1911); (try clear h1910); (try clear a2010); (try clear l1910); (try clear low1910); (try clear bit1911); (try clear a1911); (try clear h1811); (try clear a1910); (try clear l1810); (try clear l1811); (try clear low1811); (try clear a1812); (try clear h1711); (try clear l1712); (try clear a1712); (try clear low1711); (try clear even1612); (try clear h1612); (try clear a1612); (try clear l1612); (try clear a1711); (try clear l1711); (try clear a1811); (try clear relation); (try clear qform); (try clear saved); (try clear n); (try clear large); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    ((try clear a275); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have l275 : L 27 5=0 := by
    have eq := late.third.left_fifth.2.2.2.2.1
    ((try clear l275); (try clear a275); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have a285 : A 28 5=2 := by
    have eq := late.third.left_fifth.2.2.2.2.2
    ((try clear a285); (try clear l275); (try clear a275); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have a295 : A 29 5=7 := late.third.middle_fifth.1
  have h266 : H 26 6=0 := by
    have eq : H 26 6=(A 26 6+H 26 5)/10 :=
      r.high 26 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 26 (by decide) 5).2.2
    ((try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear seven); (try clear late); (try clear r); omega)
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have rem266 : (5+L 26 6)%10=5+L 26 6 := Nat.mod_eq_of_lt (by ((try clear rem266); (try clear even266); (try clear bit); (try clear eq); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega))
  rw [a266,h266,Nat.add_zero,rem266] at even266
  have lower276 : 5≤A 27 6 := by ((try clear lower276); (try clear rem266); (try clear bit266); (try clear bit); (try clear eq); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have low275 : L 27 5=(A 27 6+L 27 6)/10 :=
    r.low 27 (by decide) 5 (by decide) (by decide)
  have small276 : A 27 6+L 27 6<10 := by ((try clear small276); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear bit); (try clear eq); (try clear h266); (try clear a295); (try clear a285); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have h275 : H 27 5=1 := by
    have eq : H 27 5=(A 27 5+H 27 4)/10 :=
      r.high 27 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 27 (by decide) 4).2.2
    ((try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have h285 : H 28 5=0 := by
    have eq : H 28 5=(A 28 5+H 28 4)/10 :=
      r.high 28 (by decide) 5 (by decide) (by decide)
    have bit := (r.bounds 28 (by decide) 4).2.2
    ((try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have odd276 : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
    r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
  have low285 : L 28 5=(A 28 6+L 28 6)/10 :=
    r.low 28 (by decide) 5 (by decide) (by decide)
  have even285 : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
    r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
  have bit285 := (r.bounds 28 (by decide) 5).2.1
  have bit286 := (r.bounds 28 (by decide) 6).2.1
  have rem285 : (2+L 28 5)%10=2+L 28 5 := Nat.mod_eq_of_lt (by ((try clear rem285); (try clear bit286); (try clear even285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega))
  rw [a295,a285,h285,Nat.add_zero,rem285] at even285
  have upper276 : A 27 6≤8 := by
    by_cases nine : A 27 6=9
    · have zero : L 27 6=0 := by ((try clear zero); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
      have next : A 28 6=9 := by
        simpa only [nine,zero,h275] using odd276
      rw [next] at even285
      change 7=2+L 28 5+9 at even285
      ((try clear next); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
    · ((try clear next); (try clear zero); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have remLow : (A 27 6+L 27 6)%10=A 27 6+L 27 6 :=
    Nat.mod_eq_of_lt small276
  have remHigh : (A 27 6+1)%10=A 27 6+1 := Nat.mod_eq_of_lt (by ((try clear remHigh); (try clear remLow); (try clear next); (try clear zero); (try clear nine); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega))
  rw [h275,remLow,remHigh] at odd276
  have bit276 := (r.bounds 27 (by decide) 6).2.1
  have range286 : 11≤A 28 6 ∧ A 28 6≤18 := by constructor <;> ((try clear range286); (try clear bit276); (try clear remHigh); (try clear remLow); (try clear next); (try clear zero); (try clear nine); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear low275); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have one285 : L 28 5=1 := by ((try clear one285); (try clear bit276); (try clear remHigh); (try clear remLow); (try clear next); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit285); (try clear even285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have next : A 28 6=14 := by ((try clear next); (try clear bit276); (try clear remHigh); (try clear remLow); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have a276 : A 27 6=6 := by ((try clear a276); (try clear one285); (try clear range286); (try clear remHigh); (try clear remLow); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have l276 : L 27 6=1 := by ((try clear l276); (try clear one285); (try clear range286); (try clear bit276); (try clear remHigh); (try clear remLow); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have lower277 : 9≤A 27 7 := by ((try clear lower277); (try clear a276); (try clear next); (try clear one285); (try clear range286); (try clear bit276); (try clear remHigh); (try clear remLow); (try clear zero); (try clear nine); (try clear upper276); (try clear rem285); (try clear bit286); (try clear bit285); (try clear even285); (try clear low285); (try clear odd276); (try clear bit); (try clear eq); (try clear h285); (try clear h275); (try clear small276); (try clear low275); (try clear lower276); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear a295); (try clear a285); (try clear l275); (try clear a275); (try clear right); (try clear a266); (try clear seven); (try clear late); (try clear r); omega)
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
    have eq : H 23 6=(A 23 6+H 23 5)/10 :=
      r.high 23 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 23 (by decide) 5).2.2
    have val := late.coefficient236
    ((try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h237 : H 23 7=0 := by
    simpa only [a237,h236] using
      (r.high 23 (by decide) 7 (by decide) (by decide))
  have h238 : H 23 8=0 := by
    simpa only [p.coefficient238,h237] using
      (r.high 23 (by decide) 8 (by decide) (by decide))
  have bit238 := (r.bounds 23 (by decide) 8).2.1
  have rem238 : (7+L 23 8)%10=7+L 23 8 := Nat.mod_eq_of_lt (by ((try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear bit); (try clear eq); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega))
  have odd238 : A 24 8=(A 23 8+L 23 8)%10+(A 23 8+H 23 7)%10 :=
    r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
  rw [p.coefficient238,h237,rem238] at odd238
  change A 24 8=7+L 23 8+7 at odd238
  have a248 : A 24 8=14+L 23 8 := by ((try clear a248); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear bit); (try clear eq); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h247 : H 24 7=1 := by
    have eq : H 24 7=(A 24 7+H 24 6)/10 :=
      r.high 24 (by decide) 7 (by decide) (by decide)
    have bit := (r.bounds 24 (by decide) 6).2.2
    ((try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h248 : H 24 8=1 := by
    have eq : H 24 8=(A 24 8+H 24 7)/10 :=
      r.high 24 (by decide) 8 (by decide) (by decide)
    ((try clear h248); (try clear bit); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have l247 : L 24 7=1 := by
    have eq : L 24 7=(A 24 8+L 24 8)/10 :=
      r.low 24 (by decide) 7 (by decide) (by decide)
    have bit := (r.bounds 24 (by decide) 8).2.1
    ((try clear l247); (try clear h248); (try clear h247); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have even247 : A 25 7=(A 24 7+L 24 7)%10+(A 24 8+H 24 7)%10 :=
    r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
  have rem248 : (A 24 8+1)%10=5+L 23 8 := by ((try clear rem248); (try clear even247); (try clear bit); (try clear eq); (try clear l247); (try clear h248); (try clear h247); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  rw [a247,l247,h247,rem248] at even247
  change A 25 7=9+(5+L 23 8) at even247
  have a257 : A 25 7=14+L 23 8 := by ((try clear a257); (try clear rem248); (try clear bit); (try clear eq); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h256 : H 25 6=1 := by
    have eq : H 25 6=(A 25 6+H 25 5)/10 :=
      r.high 25 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 25 (by decide) 5).2.2
    ((try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h257 : H 25 7=1 := by
    have eq : H 25 7=(A 25 7+H 25 6)/10 :=
      r.high 25 (by decide) 7 (by decide) (by decide)
    ((try clear h257); (try clear bit); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have bit257 := (r.bounds 25 (by decide) 7).2.1
  have odd257 : A 26 7=(A 25 7+L 25 7)%10+(A 25 7+H 25 6)%10 :=
    r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
  have rem257 : (A 25 7+L 25 7)%10=4+L 23 8+L 25 7 := by ((try clear rem257); (try clear odd257); (try clear eq); (try clear h257); (try clear bit); (try clear h256); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have remHigh257 : (A 25 7+1)%10=5+L 23 8 := by ((try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear eq); (try clear h257); (try clear bit); (try clear h256); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  rw [h256,rem257,remHigh257] at odd257
  have form267 : A 26 7=9+2*L 23 8+L 25 7 := by ((try clear form267); (try clear remHigh257); (try clear rem257); (try clear bit257); (try clear eq); (try clear h257); (try clear bit); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h266 : H 26 6=0 := by
    have eq : H 26 6=(A 26 6+H 26 5)/10 :=
      r.high 26 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 26 (by decide) 5).2.2
    ((try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have even266 : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
    r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have rem266 : (5+L 26 6)%10=5+L 26 6 := Nat.mod_eq_of_lt (by ((try clear rem266); (try clear even266); (try clear bit); (try clear eq); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega))
  rw [terminal.coefficient276,a266,h266,Nat.add_zero,rem266] at even266
  have carry257 : L 25 7+L 23 8=1 := by ((try clear carry257); (try clear rem266); (try clear bit); (try clear eq); (try clear h266); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have carry266 : L 26 6+L 23 8=1 := by ((try clear carry266); (try clear carry257); (try clear rem266); (try clear bit); (try clear eq); (try clear h266); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have a267 : A 26 7=10+L 23 8 := by ((try clear a267); (try clear carry266); (try clear rem266); (try clear bit266); (try clear even266); (try clear bit); (try clear eq); (try clear h266); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have h267 : H 26 7=1 := by
    have eq : H 26 7=(A 26 7+H 26 6)/10 :=
      r.high 26 (by decide) 7 (by decide) (by decide)
    ((try clear h267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear bit); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear h238); (try clear h237); (try clear val); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2110 := (r.bounds 21 (by decide) 10).2.1
  have h219 : H 21 9=0 := by
    have eq : H 21 9=(A 21 9+H 21 8)/10 :=
      r.high 21 (by decide) 9 (by decide) (by decide)
    have bit := (r.bounds 21 (by decide) 8).2.2
    have val := p.coefficient219
    ((try clear h219); (try clear bit2110); (try clear bit1911); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have odd2110 : A 22 10=(A 21 10+L 21 10)%10+(A 21 10+H 21 9)%10 :=
    r.odd 21 (by decide) (by decide) 10 (by decide) (by decide)
  have rem2110 : (A 21 10+L 21 10)%10=3+L 19 11+L 21 10 := by
    have val := p.coefficient2110
    ((try clear rem2110); (try clear odd2110); (try clear bit); (try clear eq); (try clear h219); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have remHigh2110 : A 21 10%10=3+L 19 11 := by
    have val := p.coefficient2110
    ((try clear remHigh2110); (try clear rem2110); (try clear odd2110); (try clear bit); (try clear eq); (try clear h219); (try clear bit2110); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  rw [h219,Nat.add_zero,rem2110,remHigh2110] at odd2110
  have a2210 : A 22 10=6+2*L 19 11+L 21 10 := by ((try clear a2210); (try clear val); (try clear remHigh2110); (try clear rem2110); (try clear bit); (try clear eq); (try clear h219); (try clear bit2110); (try clear bit1911); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have a228 : A 22 8=14 := seven.2.2.2.1
  have h228 : H 22 8=1 := by
    have eq : H 22 8=(A 22 8+H 22 7)/10 :=
      r.high 22 (by decide) 8 (by decide) (by decide)
    have bit := (r.bounds 22 (by decide) 7).2.2
    ((try clear h228); (try clear a2210); (try clear val); (try clear remHigh2110); (try clear rem2110); (try clear odd2110); (try clear h219); (try clear bit2110); (try clear bit1911); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  have bit229 := (r.bounds 22 (by decide) 9).2.1
  have h229 : H 22 9=1 := by
    simpa only [p.coefficient229,h228] using
      (r.high 22 (by decide) 9 (by decide) (by decide))
  have even229 : A 23 9=(A 22 9+L 22 9)%10+(A 22 10+H 22 9)%10 :=
    r.even 22 (by decide) (by decide) 9 (by decide) (by decide)
  have rem229 : (11+L 22 9)%10=1+L 22 9 := by ((try clear rem229); (try clear even229); (try clear bit); (try clear eq); (try clear h228); (try clear a228); (try clear a2210); (try clear val); (try clear remHigh2110); (try clear rem2110); (try clear odd2110); (try clear h219); (try clear bit2110); (try clear bit1911); (try clear h267); (try clear a267); (try clear carry266); (try clear carry257); (try clear rem266); (try clear bit266); (try clear even266); (try clear h266); (try clear form267); (try clear remHigh257); (try clear rem257); (try clear odd257); (try clear bit257); (try clear h257); (try clear h256); (try clear a257); (try clear rem248); (try clear even247); (try clear l247); (try clear h248); (try clear h247); (try clear a248); (try clear odd238); (try clear rem238); (try clear bit238); (try clear h238); (try clear h237); (try clear h236); (try clear a266); (try clear a256); (try clear a247); (try clear a237); (try clear terminal); (try clear seven); (try clear late); (try clear p); (try clear r); omega)
  rw [p.coefficient229,h229,rem229] at even229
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
  have rem1812 : (18+L 18 12)%10=8+L 18 12 := by ((try clear rem1812); (try clear even1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  rw [p.coefficient1812,h1812,rem1812] at even1812
  have lower1912 : 8≤A 19 12 := by ((try clear lower1912); (try clear rem1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low1911 : L 19 11=(A 19 12+L 19 12)/10 :=
    twelfth.low10 19 (by decide)
  have small1912 : A 19 12+L 19 12<10 := by ((try clear small1912); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have h1911 : H 19 11=0 := by
    simpa only [p.coefficient1911,p.high1910] using
      (extra.high11 19 (by decide))
  have odd1912 : A 20 12=(A 19 12+L 19 12)%10+(A 19 12+H 19 11)%10 :=
    twelfth.odd11 19 (by decide) (by decide)
  have remLow : (A 19 12+L 19 12)%10=A 19 12+L 19 12 :=
    Nat.mod_eq_of_lt small1912
  have remHigh : A 19 12%10=A 19 12 := Nat.mod_eq_of_lt (by ((try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega))
  rw [h1911,Nat.add_zero,remLow,remHigh] at odd1912
  have range2012 : 16≤A 20 12 ∧ A 20 12≤18 := by constructor <;> ((try clear range2012); (try clear remHigh); (try clear remLow); (try clear h1911); (try clear low1911); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low2011 : L 20 11=(A 20 12+L 20 12)/10 :=
    twelfth.low10 20 (by decide)
  have bit2012 := (r.bounds 20 (by decide) 12).2.1
  have l2011 : L 20 11=1 := by ((try clear l2011); (try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear small1912); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a2011 : A 20 11=17 := by
    have eq := p.coefficient2011
    ((try clear a2011); (try clear l2011); (try clear bit2012); (try clear low2011); (try clear range2012); (try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear small1912); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have h2011 : H 20 11=1 := by
    have eq := extra.high11 20 (by decide)
    have bit := (r.bounds 20 (by decide) 10).2.2
    ((try clear h2011); (try clear l2011); (try clear bit2012); (try clear low2011); (try clear range2012); (try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear small1912); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have even2011 : A 21 11=(A 20 11+L 20 11)%10+(A 20 12+H 20 11)%10 :=
    extra.even11 20 (by decide) (by decide)
  rw [a2011,l2011,h2011] at even2011
  change A 21 11=8+(A 20 12+1)%10 at even2011
  have range2111 : 15≤A 21 11 ∧ A 21 11≤17 := by constructor <;> ((try clear range2111); (try clear bit); (try clear eq); (try clear h2011); (try clear a2011); (try clear l2011); (try clear bit2012); (try clear low2011); (try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear small1912); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low2110 := extra.low10 21 (by decide)
  have bit2111 := (r.bounds 21 (by decide) 11).2.1
  ((try clear even2011); (try clear bit); (try clear eq); (try clear h2011); (try clear a2011); (try clear l2011); (try clear bit2012); (try clear low2011); (try clear range2012); (try clear remHigh); (try clear remLow); (try clear odd1912); (try clear h1911); (try clear small1912); (try clear low1911); (try clear lower1912); (try clear rem1812); (try clear even1812); (try clear bit1812); (try clear h1812); (try clear zero); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)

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
    ((try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit249); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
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
    ((try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
  rw [p.high267,rem267] at even267
  have lower := p.terminal.lower277
  have impossible : L 21 10=1 → False := by
    intro one2110
    by_cases zero1911 : L 19 11=0
    · have a2210 : A 22 10=7 := by
        have eq := p.coefficient2210
        ((try clear a2210); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have l229 : L 22 9=0 := by ((try clear l229); (try clear eq); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have a239 : A 23 9=9 := by
        simpa only [a2210,l229] using p.step239
      have carry : L 23 8=L 23 9 := by ((try clear carry); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      by_cases zero239 : L 23 9=0
      · have l238 : L 23 8=0 := by ((try clear l238); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have a249 : A 24 9=18 := by
          simpa only [a239,zero239] using odd239
        have l248 : L 24 8=1 := by ((try clear l248); (try clear l238); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have a258 : A 25 8=14 := by
          simpa only [l238,l248,a249] using even248
        have remLow : (14+L 25 8)%10=4+L 25 8 := by ((try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear l238); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        rw [a258,remLow] at odd258
        change A 26 8=4+L 25 8+5 at odd258
        have a268 : A 26 8=9+L 25 8 := by ((try clear a268); (try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear l238); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have remHigh : (A 26 8+1)%10=L 25 8 := by ((try clear remHigh); (try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear l238); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        rw [l238,remHigh] at even267
        ((try clear remHigh); (try clear a268); (try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear l238); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear rem267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      · have one239 : L 23 9=1 := by ((try clear one239); (try clear remHigh); (try clear a268); (try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear l238); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have l238 : L 23 8=1 := by ((try clear l238); (try clear remHigh); (try clear a268); (try clear remLow); (try clear a258); (try clear l248); (try clear a249); (try clear zero239); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have a249 : A 24 9=9 := by
          simpa only [a239,one239] using odd239
        have a258 : A 25 8=5+L 24 8 := by
          rw [l238,a249] at even248
          change A 25 8=4+1+L 24 8+0 at even248
          ((try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear remHigh); (try clear a268); (try clear remLow); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have remLow : (A 25 8+L 25 8)%10=A 25 8+L 25 8 :=
          Nat.mod_eq_of_lt (by ((try clear remLow); (try clear a249); (try clear l238); (try clear one239); (try clear remHigh); (try clear a268); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
        have remHigh : (A 25 8+1)%10=A 25 8+1 := Nat.mod_eq_of_lt (by ((try clear remHigh); (try clear remLow); (try clear a249); (try clear l238); (try clear one239); (try clear a268); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
        rw [remLow,remHigh] at odd258
        have a268 : A 26 8=11+2*L 24 8+L 25 8 := by ((try clear a268); (try clear remHigh); (try clear remLow); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have l267 : L 26 7=1 := by ((try clear l267); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have remLast : (A 26 8+1)%10=2+2*L 24 8+L 25 8 := by ((try clear remLast); (try clear l267); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        rw [l238,l267,remLast] at even267
        ((try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear rem267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
    · have one1911 : L 19 11=1 := by ((try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear eq); (try clear a2210); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear p); (try clear r); omega)
      have a2210 : A 22 10=9 := by
        have eq := p.coefficient2210
        ((try clear a2210); (try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear a239); (try clear l229); (try clear zero1911); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have a239 : A 23 9=1+L 22 9 := by
        have eq := p.step239
        rw [a2210] at eq
        change A 23 9=1+L 22 9+0 at eq
        ((try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear l238); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have l238 : L 23 8=0 := by ((try clear l238); (try clear eq); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear remLow); (try clear a258); (try clear a249); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have remLow : (A 23 9+L 23 9)%10=A 23 9+L 23 9 :=
        Nat.mod_eq_of_lt (by ((try clear remLow); (try clear l238); (try clear eq); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear remHigh); (try clear a258); (try clear a249); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
      have remHigh : A 23 9%10=A 23 9 := Nat.mod_eq_of_lt (by ((try clear remHigh); (try clear remLow); (try clear l238); (try clear eq); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear a258); (try clear a249); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
      rw [remLow,remHigh] at odd239
      have a249 : A 24 9=2+2*L 22 9+L 23 9 := by ((try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear eq); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear a258); (try clear one239); (try clear l248); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have l248 : L 24 8=0 := by ((try clear l248); (try clear remHigh); (try clear remLow); (try clear l238); (try clear eq); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear a258); (try clear one239); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit238); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have remNext : (A 24 9+1)%10=A 24 9+1 := Nat.mod_eq_of_lt (by ((try clear remNext); (try clear l248); (try clear remHigh); (try clear remLow); (try clear l238); (try clear eq); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear a258); (try clear one239); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
      rw [l238,l248,remNext] at even248
      have a258 : A 25 8=7+2*L 22 9+L 23 9 := by ((try clear a258); (try clear remNext); (try clear l248); (try clear remHigh); (try clear remLow); (try clear l238); (try clear eq); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have l257 : L 25 7=1 := by
        have eq := p.carry257
        ((try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear zero239); (try clear carry); (try clear l229); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have l229 : L 22 9=1 := by ((try clear l229); (try clear eq); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear zero239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      have a258' : A 25 8=9+L 23 9 := by ((try clear a258'); (try clear eq); (try clear l257); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear zero239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      by_cases zero239 : L 23 9=0
      · have nine : A 25 8=9 := by ((try clear nine); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have one258 : L 25 8=1 := by ((try clear one258); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear l267); (try clear a268); (try clear one239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have a268 : A 26 8=0 := by
          simpa only [nine,one258] using odd258
        have l267 : L 26 7=0 := by ((try clear l267); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear one239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have a277 : A 27 7=1 := by
          simpa only [l238,l267,a268] using even267
        ((try clear l267); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear one239); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
      · have one239 : L 23 9=1 := by ((try clear one239); (try clear a277); (try clear l267); (try clear a268); (try clear one258); (try clear nine); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have ten : A 25 8=10 := by ((try clear ten); (try clear a277); (try clear l267); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear remLow); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have remLow : (10+L 25 8)%10=L 25 8 := by ((try clear remLow); (try clear ten); (try clear one239); (try clear a277); (try clear l267); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        rw [ten,remLow] at odd258
        change A 26 8=L 25 8+1 at odd258
        have l267 : L 26 7=0 := by ((try clear l267); (try clear remLow); (try clear ten); (try clear one239); (try clear a277); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear remLast); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
        have remLast : (A 26 8+1)%10=A 26 8+1 := Nat.mod_eq_of_lt (by ((try clear remLast); (try clear l267); (try clear remLow); (try clear ten); (try clear one239); (try clear a277); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega))
        rw [l238,l267,remLast] at even267
        ((try clear remLast); (try clear l267); (try clear remLow); (try clear ten); (try clear one239); (try clear a277); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear rem267); (try clear low267); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit2110); (try clear bit1911); (try clear p); (try clear r); omega)
  by_cases zero : L 21 10=0
  · exact zero
  · have one : L 21 10=1 := by ((try clear one); (try clear remLast); (try clear l267); (try clear remLow); (try clear ten); (try clear one239); (try clear a277); (try clear a268); (try clear one258); (try clear nine); (try clear zero239); (try clear a258'); (try clear l229); (try clear eq); (try clear l257); (try clear a258); (try clear remNext); (try clear l248); (try clear a249); (try clear remHigh); (try clear l238); (try clear a239); (try clear a2210); (try clear one1911); (try clear carry); (try clear zero1911); (try clear one2110); (try clear impossible); (try clear lower); (try clear rem267); (try clear even267); (try clear low267); (try clear odd258); (try clear low257); (try clear rem248); (try clear even248); (try clear low248); (try clear odd239); (try clear low238); (try clear low229); (try clear bit267); (try clear bit268); (try clear bit258); (try clear bit248); (try clear bit249); (try clear bit238); (try clear bit239); (try clear bit229); (try clear bit2210); (try clear bit1911); (try clear p); (try clear r); omega)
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
      ((try clear zero); (try clear one1911); (try clear bit1911); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
    · ((try clear forced); (try clear one1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a2210 : A 22 10=8 := by
    have eq := tail.coefficient2210
    ((try clear a2210); (try clear forced); (try clear zero); (try clear bit1911); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit2210 := (r.bounds 22 (by decide) 10).2.1
  have low229 : L 22 9=(A 22 10+L 22 10)/10 :=
    r.low 22 (by decide) 9 (by decide) (by decide)
  have l229 : L 22 9=0 := by ((try clear l229); (try clear eq); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a239 : A 23 9=10 := by
    simpa only [a2210,l229] using tail.step239
  have bit239 := (r.bounds 23 (by decide) 9).2.1
  have low238 : L 23 8=(A 23 9+L 23 9)/10 :=
    r.low 23 (by decide) 8 (by decide) (by decide)
  have l238 : L 23 8=1 := by ((try clear l238); (try clear l229); (try clear low229); (try clear bit2210); (try clear eq); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have odd239 : A 24 9=(A 23 9+L 23 9)%10+(A 23 9+H 23 8)%10 :=
    r.odd 23 (by decide) (by decide) 9 (by decide) (by decide)
  have rem239 : (10+L 23 9)%10=L 23 9 := by ((try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear eq); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  rw [a239,tail.high238,rem239] at odd239
  change A 24 9=L 23 9+0 at odd239
  have a249 : A 24 9=L 23 9 := by ((try clear a249); (try clear rem239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear eq); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low248 : L 24 8=(A 24 9+L 24 9)/10 :=
    r.low 24 (by decide) 8 (by decide) (by decide)
  have bit249 := (r.bounds 24 (by decide) 9).2.1
  have l248 : L 24 8=0 := by ((try clear l248); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear eq); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a248 : A 24 8=15 := by
    have eq := tail.coefficient248
    ((try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have even248 : A 25 8=(A 24 8+L 24 8)%10+(A 24 9+H 24 8)%10 :=
    r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
  have remHigh249 : (A 24 9+1)%10=L 23 9+1 := by ((try clear remHigh249); (try clear even248); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  rw [a248,l248,tail.high248,remHigh249] at even248
  change A 25 8=5+(L 23 9+1) at even248
  have a258 : A 25 8=6+L 23 9 := by ((try clear a258); (try clear remHigh249); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have bit258 := (r.bounds 25 (by decide) 8).2.1
  have odd258 : A 26 8=(A 25 8+L 25 8)%10+(A 25 8+H 25 7)%10 :=
    r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
  have remLow258 : (A 25 8+L 25 8)%10=A 25 8+L 25 8 :=
    Nat.mod_eq_of_lt (by ((try clear remLow258); (try clear odd258); (try clear remHigh249); (try clear even248); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega))
  have remHigh258 : (A 25 8+1)%10=A 25 8+1 := Nat.mod_eq_of_lt (by ((try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear remHigh249); (try clear even248); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega))
  rw [tail.high257,remLow258,remHigh258] at odd258
  have a268 : A 26 8=13+2*L 23 9+L 25 8 := by ((try clear a268); (try clear remHigh258); (try clear remLow258); (try clear bit258); (try clear remHigh249); (try clear even248); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low267 : L 26 7=(A 26 8+L 26 8)/10 :=
    r.low 26 (by decide) 7 (by decide) (by decide)
  have bit268 := (r.bounds 26 (by decide) 8).2.1
  have l267 : L 26 7=1 := by ((try clear l267); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear eq); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have a267 : A 26 7=11 := by
    have eq := tail.coefficient267
    ((try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have even267 : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
    r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
  have remHigh268 : (A 26 8+1)%10=4+2*L 23 9+L 25 8 := by ((try clear remHigh268); (try clear even267); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  rw [a267,l267,tail.high267,remHigh268] at even267
  change A 27 7=2+(4+2*L 23 9+L 25 8) at even267
  have lower := tail.terminal.lower277
  have one239 : L 23 9=1 := by ((try clear one239); (try clear remHigh268); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have one258 : L 25 8=1 := by ((try clear one258); (try clear one239); (try clear remHigh268); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have exact249 : A 24 9=1 := by ((try clear exact249); (try clear one258); (try clear lower); (try clear remHigh268); (try clear even267); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have exact258 : A 25 8=7 := by ((try clear exact258); (try clear exact249); (try clear one258); (try clear lower); (try clear remHigh268); (try clear even267); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have exact268 : A 26 8=16 := by ((try clear exact268); (try clear exact258); (try clear exact249); (try clear lower); (try clear remHigh268); (try clear even267); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have exact277 : A 27 7=9 := by ((try clear exact277); (try clear exact268); (try clear exact258); (try clear exact249); (try clear lower); (try clear remHigh268); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
  have low276 : L 27 6=(A 27 7+L 27 7)/10 :=
    r.low 27 (by decide) 6 (by decide) (by decide)
  have bit277 := (r.bounds 27 (by decide) 7).2.1
  have terminalCarry := tail.terminal.inlet276
  have one277 : L 27 7=1 := by ((try clear one277); (try clear exact268); (try clear exact258); (try clear exact249); (try clear one258); (try clear one239); (try clear lower); (try clear remHigh268); (try clear even267); (try clear eq); (try clear a267); (try clear l267); (try clear bit268); (try clear low267); (try clear a268); (try clear remHigh258); (try clear remLow258); (try clear odd258); (try clear bit258); (try clear a258); (try clear remHigh249); (try clear even248); (try clear a248); (try clear l248); (try clear bit249); (try clear low248); (try clear a249); (try clear rem239); (try clear odd239); (try clear l238); (try clear low238); (try clear bit239); (try clear a239); (try clear l229); (try clear low229); (try clear bit2210); (try clear a2210); (try clear forced); (try clear zero); (try clear one1911); (try clear bit1911); (try clear zero2110); (try clear tail); (try clear p); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    have eq : H 27 6=(A 27 6+H 27 5)/10 :=
      r.high 27 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 27 (by decide) 5).2.2
    ((try clear h276); (try clear a286); (try clear late); (try clear seven); (try clear corner); (try clear tail); (try clear p); (try clear r); omega)
  have a287 : A 28 7=9 := by
    simpa only [p.coefficient277,p.inlet277,h276] using
      (r.odd 27 (by decide) (by decide) 7 (by decide) (by decide))
  have h286 : H 28 6=1 := by
    have eq : H 28 6=(A 28 6+H 28 5)/10 :=
      r.high 28 (by decide) 6 (by decide) (by decide)
    have bit := (r.bounds 28 (by decide) 5).2.2
    ((try clear h286); (try clear a287); (try clear h276); (try clear a276); (try clear late); (try clear seven); (try clear corner); (try clear tail); (try clear p); (try clear r); omega)
  have even286 : A 29 6=(A 28 6+L 28 6)%10+(A 28 7+H 28 6)%10 :=
    r.even 28 (by decide) (by decide) 6 (by decide) (by decide)
  have bit286 := (r.bounds 28 (by decide) 6).2.1
  have rem286 : (14+L 28 6)%10=4+L 28 6 := by ((try clear rem286); (try clear even286); (try clear bit); (try clear eq); (try clear h286); (try clear a287); (try clear h276); (try clear a286); (try clear a276); (try clear late); (try clear seven); (try clear corner); (try clear tail); (try clear p); (try clear r); omega)
  rw [a286,a287,h286,rem286] at even286
  change A 29 6=4+L 28 6+0 at even286
  have retained : A 29 6=7 := late.third.middle_sixth.2.2.1
  ((try clear rem286); (try clear bit); (try clear eq); (try clear h286); (try clear a287); (try clear h276); (try clear a286); (try clear a276); (try clear late); (try clear seven); (try clear corner); (try clear tail); (try clear p); (try clear r); omega)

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
      ((try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have other := sixteen.1
      ((try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · have other := fourteen.1
      ((try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
    · exact fifteen
  have modes : A 12 11=7 ∨ A 12 11=16 := by
    rcases later.modes with low | high
    · have eq := low.2
      exact Or.inl (by ((try clear low); (try clear high); (try clear modes); (try clear other); (try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear selected); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega))
    · have eq := high.2
      exact Or.inr (by ((try clear low); (try clear high); (try clear modes); (try clear other); (try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear selected); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega))
  have next : A 13 11=7 := by
    have step := later.intersection.ports.step13
    have bit := (r.bounds 13 (by decide) 11).2.1
    ((try clear next); (try clear eq); (try clear low); (try clear high); (try clear modes); (try clear other); (try clear twelve); (try clear sixteen); (try clear fourteen); (try clear fifteen); (try clear all); (try clear correlated); (try clear no_adjacent); (try clear second); (try clear one); (try clear early); (try clear third); (try clear full); (try clear later); (try clear twelfth); (try clear extra); (try clear r); omega)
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
    (by intro u hu hv; have bound := ho u hu hv; ((try clear u); (try clear hu); (try clear hv); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega))
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; ((try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega))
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
      rcases coefficients with caseValue | caseValue | caseValue <;> ((try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear bound); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)
    · have second : L 18 8=1 := by
        have bit := (r.bounds 18 (by decide) 8).2.1
        ((try clear second); (try clear caseValue); (try clear coefficients); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear bound); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)
      have no_adjacent : ¬ (A 20 10=9 ∧ L 20 9=0 ∧ H 20 9=1 ∧
        L 21 9=0 ∧ H 21 9=0) := by
        intro dual
        have margin : origin (t+20)≤c-10 := by
          have bound := ho (t+20) (by ((try clear bound); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear c); (try clear hQ); (try clear Q); omega)) (by ((try clear bound); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear c); (try clear hQ); (try clear Q); omega))
          ((try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)
        have nextColumn : c-10+1=c-9 := by
          have bound := ho (t+20) (by ((try clear bound); (try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear c); (try clear hQ); (try clear Q); omega)) (by ((try clear bound); (try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear c); (try clear hQ); (try clear Q); omega))
          ((try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)
        apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
          Q hQ rotation (t+20) (c-10) (by ((try clear bound); (try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)) margin (by ((try clear bound); (try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear zero); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear one); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega))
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
    ((try clear early); (try clear third); (try clear bound); (try clear nextColumn); (try clear margin); (try clear dual); (try clear no_adjacent); (try clear bit); (try clear second); (try clear caseValue); (try clear coefficients); (try clear full); (try clear later); (try clear nine); (try clear seven); (try clear profiles); (try clear twelfth); (try clear u); (try clear hu); (try clear hv); (try clear extra); (try clear r); (try clear laws); (try clear E); (try clear fifteen); (try clear inlets); (try clear values); (try clear ho); (try clear heven); (try clear hc); (try clear rotation); (try clear t); (try clear c); (try clear hQ); (try clear Q); omega)

#print axioms UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.one_one_fifteen_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.first228_one_first_fifteen_excluded
end UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction
