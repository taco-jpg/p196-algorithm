import P196.UniformSixRelaxationProbe.MirroredNongrowthThreeTail

/-! Source only, not compiled or replayed.
The literal mirrored suffix follows the actual terminal carry: H=m=true
on growth, and H=m=false on nongrowth. The exterior is zero. This does
not produce an alternating clock, a uniform-six boundary, or Fields.Laws.
-/
namespace UniformSixRelaxationProbe.MirroredGrowthThreeTail

open DecimalDigits FoldedDecimal
open UniformCapLeftTailTriples (ThreeTailStep)
open N76UniformLeftTailTemporal (TwoTailStep)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- One growing step, with its actual source inlet and width-L+1 target. -/
theorem actual_growing_three_tail
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hL : 4≤L) (hc : carry q L=1) :
    ThreeTailStep true true 0
      (q (L-4)) (q (L-3)) (q (L-2)) (q (L-1))
      (carry q (L-4))
      (nextColumns q L (L-2)) (nextColumns q L (L-1))
      (nextColumns q L L) := by
  let v := q (L-4)
  let w := q (L-3)
  let z := q (L-2)
  let x := q (L-1)
  let inlet := carry q (L-4)
  have h43 : (L-4)+1=L-3 := by omega
  have h32 : (L-3)+1=L-2 := by omega
  have h21 : (L-2)+1=L-1 := by omega
  have h10 : (L-1)+1=L := by omega
  have hs0 : q 0=x := by
    simpa only [Nat.sub_zero] using hq.2.2.2.1 0 hq.1
  have hs1 : q 1=z := by
    have he : L-1-1=L-2 := by omega
    simpa only [he] using hq.2.2.2.1 1 (by omega)
  have hs2 : q 2=w := by
    have he : L-1-2=L-3 := by omega
    simpa only [he] using hq.2.2.2.1 2 (by omega)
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
  have hcEnd : 1=(x+(z+(w+(v+inlet)/10)/10)/10)/10 := by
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
  have hnext : Admissible (L+1) (nextColumns q L) := by
    simpa only [nextWidth,hc,Nat.one_ne_zero,if_false] using
      NormalizationBridge.admissible_next q L hq
  have hwp := hnext.2.2.1 (L-2) (by omega)
  have hzp := hnext.2.2.1 (L-1) (by omega)
  have hxp := hnext.2.2.1 L (by omega)
  have hext0 : extended q L L=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,if_true,hc]
  have hext1 : extended q L 1=(z+x/10)%10 := by
    have hi1 : 1<L := by omega
    simp only [extended,hi1,if_true,output,hs1,hcLow1]
  have hext2 : extended q L 2=(w+(z+x/10)/10)%10 := by
    have hi2 : 2<L := by omega
    simp only [extended,hi2,if_true,output,hs2,hcLow2]
  have hxLow : nextColumns q L 0=x%10+1 := by
    have he := folded_emission_overflow q L 0 (by omega) hc
    simpa only [Nat.sub_zero,hcLow0,Nat.add_zero,hs0,hext0] using he
  have hlast : nextColumns q L L=nextColumns q L 0 := by
    have hs := hnext.2.2.2.1 0 (by omega)
    have hind : L+1-1-0=L := by omega
    simpa only [hind] using hs.symm
  have hxOut : nextColumns q L L=1+x%10 := by
    rw [hlast,hxLow,Nat.add_comm]
  have hzOut : nextColumns q L (L-1)=
      (x+(z+(w+(v+inlet)/10)/10)/10)%10+(z+x/10)%10 := by
    have he := folded_emission_overflow q L (L-1) (by omega) hc
    have hind : L-(L-1)=1 := by omega
    rw [hind,hext1,hc1] at he
    exact he
  have hwOut : nextColumns q L (L-2)=
      (z+(w+(v+inlet)/10)/10)%10+(w+(z+x/10)/10)%10 := by
    have he := folded_emission_overflow q L (L-2) (by omega) hc
    have hind : L-(L-2)=2 := by omega
    rw [hind,hext2,hc2] at he
    exact he
  change ThreeTailStep true true 0 v w z x inlet
    (nextColumns q L (L-2)) (nextColumns q L (L-1))
    (nextColumns q L L)
  refine ⟨hv,hi,hwp,?_,?_⟩
  · refine ⟨by decide,hz,hx,hw,hk,hzp,hxp,?_,?_,?_⟩
    · change nextColumns q L L=
        (0+((x+(z+(w+(v+inlet)/10)/10)/10)/10))%10+x%10
      rw [←hcEnd]
      exact hxOut
    · intro h
      cases h
    · change nextColumns q L (L-1)=
        (x+(z+(w+(v+inlet)/10)/10)/10)%10+(z+x/10)%10
      exact hzOut
  · change nextColumns q L (L-2)=
      (z+(w+(v+inlet)/10)/10)%10+(w+(z+x/10)/10)%10
    exact hwOut

/-- Both mode flags and the target suffix use the same actual growth decision. -/
theorem actual_three_tail
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4≤L) :
    ThreeTailStep (decide (carry q L=1)) (decide (carry q L=1)) 0
      (q (L-4)) (q (L-3)) (q (L-2)) (q (L-1))
      (carry q (L-4))
      (nextColumns q L (nextWidth q L-3))
      (nextColumns q L (nextWidth q L-2))
      (nextColumns q L (nextWidth q L-1)) := by
  have hb : carry q L≤1 := carry_bounded q L hq.2.2.1 L (by omega)
  by_cases hg : carry q L=1
  · have hflag : decide (carry q L=1)=true := by simp [hg]
    have hzero : ¬ carry q L=0 := by omega
    have hwidth : nextWidth q L=L+1 := by
      simp only [nextWidth,hzero,if_false]
    have hi3 : L+1-3=L-2 := by omega
    have hi2 : L+1-2=L-1 := by omega
    have hi1 : L+1-1=L := by omega
    rw [hflag,hwidth,hi3,hi2,hi1]
    exact actual_growing_three_tail q L hq hL hg
  · have hc : carry q L=0 := by omega
    have hflag : decide (carry q L=1)=false := by simp [hg]
    have hwidth : nextWidth q L=L := by
      simp only [nextWidth,hc,if_true]
    rw [hflag,hwidth]
    exact MirroredNongrowthThreeTail.actual_nongrowth_three_tail q L hq hL hc

#print axioms actual_growing_three_tail
#print axioms actual_three_tail

end UniformSixRelaxationProbe.MirroredGrowthThreeTail
