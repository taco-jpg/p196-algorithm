import P196.UniformCapLeftTailDynamics.TripleCountermodel
import P196.Foundations.LychrelDigitSums

/-! Uncompiled source. The literal mirrored suffix of one actual nongrowth
step has H=false, m=false and exterior u=0. No alternating clock,
uniform six-cycle boundary or saved-core membership is asserted. -/
namespace UniformSixRelaxationProbe.MirroredNongrowthThreeTail
open DecimalDigits FoldedDecimal
open UniformCapLeftTailTriples (ThreeTailStep)
open N76UniformLeftTailTemporal (TwoTailStep)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The original suffix and actual computed successor and inlet. -/
theorem actual_nongrowth_three_tail
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hL : 4≤L) (hc : carry q L=0) :
    ThreeTailStep false false 0
      (q (L-4)) (q (L-3)) (q (L-2)) (q (L-1))
      (carry q (L-4))
      (nextColumns q L (L-3)) (nextColumns q L (L-2))
      (nextColumns q L (L-1)) := by
  let v := q (L-4)
  let w := q (L-3)
  let z := q (L-2)
  let x := q (L-1)
  let inlet := carry q (L-4)
  have h43 : (L-4)+1=L-3 := by omega
  have h32 : (L-3)+1=L-2 := by omega
  have h21 : (L-2)+1=L-1 := by omega
  have h10 : (L-1)+1=L := by omega
  have hr0 : L-1-(L-1)=0 := by omega
  have hr1 : L-1-(L-2)=1 := by omega
  have hr2 : L-1-(L-3)=2 := by omega
  have hs0 : q 0=x := by
    simpa only [Nat.sub_zero] using hq.2.2.2.1 0 hq.1
  have hs1 : q 1=z := by
    have he : L-1-1=L-2 := by omega
    simpa only [he] using hq.2.2.2.1 1 (by omega)
  have hv : v≤18 := hq.2.2.1 (L-4) (by omega)
  have hw : w≤18 := hq.2.2.1 (L-3) (by omega)
  have hz : z≤18 := hq.2.2.1 (L-2) (by omega)
  have hx : x≤18 := hq.2.2.1 (L-1) (by omega)
  have hi : inlet≤1 := carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hc3 : carry q (L-3)=(v+inlet)/10 := by
    have he : carry q ((L-4)+1)=
        (q (L-4)+carry q (L-4))/10 := rfl
    simpa only [h43] using he
  have hc2 : carry q (L-2)=(w+(v+inlet)/10)/10 := by
    have he : carry q ((L-3)+1)=
        (q (L-3)+carry q (L-3))/10 := rfl
    simpa only [h32,hc3] using he
  have hc1 : carry q (L-1)=(z+(w+(v+inlet)/10)/10)/10 := by
    have he : carry q ((L-2)+1)=
        (q (L-2)+carry q (L-2))/10 := rfl
    simpa only [h21,hc2] using he
  have hcEnd : 0=(x+(z+(w+(v+inlet)/10)/10)/10)/10 := by
    have he : carry q ((L-1)+1)=
        (q (L-1)+carry q (L-1))/10 := rfl
    simpa only [h10,hc,hc1] using he
  have hcLow0 : carry q 0=0 := rfl
  have hcLow1 : carry q 1=x/10 := by
    change (q 0+0)/10=x/10
    simpa only [Nat.add_zero] using congrArg (fun n : Nat => n/10) hs0
  have hcLow2 : carry q 2=(z+x/10)/10 := by
    change (q 1+carry q 1)/10=(z+x/10)/10
    rw [hs1,hcLow1]
  have hk : (v+inlet)/10≤1 := by
    rw [←hc3]
    exact carry_bounded q L hq.2.2.1 (L-3) (by omega)
  have hnext : Admissible L (nextColumns q L) := by
    simpa only [nextWidth,hc,if_true] using
      NormalizationBridge.admissible_next q L hq
  have hwp := hnext.2.2.1 (L-3) (by omega)
  have hzp := hnext.2.2.1 (L-2) (by omega)
  have hxp := hnext.2.2.1 (L-1) (by omega)
  have hxOut : nextColumns q L (L-1)=
      (x+(z+(w+(v+inlet)/10)/10)/10)%10+x%10 := by
    have he := folded_emission_no_overflow q L (L-1) (by omega) hq.2.2.2.1 hc
    rw [hr0,hcLow0,hc1] at he
    simpa only [Nat.add_zero] using he
  have hzOut : nextColumns q L (L-2)=
      (z+(w+(v+inlet)/10)/10)%10+(z+x/10)%10 := by
    have he := folded_emission_no_overflow q L (L-2) (by omega) hq.2.2.2.1 hc
    rw [hr1,hcLow1,hc2] at he
    exact he
  have hwOut : nextColumns q L (L-3)=
      (w+(v+inlet)/10)%10+(w+(z+x/10)/10)%10 := by
    have he := folded_emission_no_overflow q L (L-3) (by omega) hq.2.2.2.1 hc
    rw [hr2,hcLow2,hc3] at he
    exact he
  change ThreeTailStep false false 0 v w z x inlet
    (nextColumns q L (L-3)) (nextColumns q L (L-2))
    (nextColumns q L (L-1))
  refine ⟨hv,hi,hwp,?_,?_⟩
  · refine ⟨by decide,hz,hx,hw,hk,hzp,hxp,?_,?_,?_⟩
    · change 0=(0+((x+(z+(w+(v+inlet)/10)/10)/10)/10))%10
      rw [←hcEnd]
    · intro _
      change nextColumns q L (L-1)=
        (x+(z+(w+(v+inlet)/10)/10)/10)%10+x%10
      exact hxOut
    · change nextColumns q L (L-2)=
        (z+(w+(v+inlet)/10)/10)%10+(z+x/10)%10
      exact hzOut
  · change nextColumns q L (L-3)=
      (w+(v+inlet)/10)%10+(w+(z+x/10)/10)%10
    exact hwOut

#print axioms actual_nongrowth_three_tail
end UniformSixRelaxationProbe.MirroredNongrowthThreeTail
