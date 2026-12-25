import P196.UniformSixRelaxationProbe.OddExtremalTurn
import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A four-step consequence of actual shared carry data.
The first even plateau determines the preceding two coefficients as10,0.
The accepted odd extremal-turn theorem, applied one column farther left,
then obstructs the displayed later plateau. All source bounds are used
strictly before T; the final row may equal T.
This source is a draft until its strict/replay/imported-audit gate passes.
No OriginalTraces theorem or unverified fixed physical leaf is imported. -/
namespace UniformSixRelaxationProbe.FourStepTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem maximum_odd_inlet_one (b a k : Nat)
    (ha : a<=1) (hk : k<=1)
    (he : 2*b+2=(b+a)%10+(b+k)%10) : a=1 := by
  omega

private theorem doubled_odd_inlet_zero (b a k : Nat)
    (ha : a<=1) (hk : k<=1)
    (he : 2*b=(b+a)%10+(b+k)%10) : a=0 := by
  omega

private theorem zero_of_zero_quotient_and_residue (w k : Nat)
    (hq : (w+k)/10=0) (hr : w%10=0) : w=0 := by
  omega

private theorem odd_zero_from_low_one_forces_ten (w k : Nat)
    (hk : k<=1) (hq : (w+k)/10=1)
    (he : 0=(w+k)%10+w%10) : w=10 := by
  omega

private theorem positive_odd_with_zero_low_quotient (w k w' : Nat)
    (hw : 0<w) (hq : (w+k)/10=0)
    (he : w'=(w+k)%10+w%10) : 0<w' := by
  omega

private theorem positive_quotient_plus_residue (w k a : Nat)
    (hw : 0<w) (ha : a=(w+k)/10) : 1<=a+w%10 := by
  omega

/-- For z<=1, the actual odd-start trace
z,2*z+2,2*z+2,4*z+4 must rise at the fourth following row.
The same preceding column and actual carries are retained throughout. -/
theorem odd_four_step_forces_rise {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c z : Nat)
    (ht : t+4<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz : z<=1)
    (hz0 : Fields.column E t (c-1)=z)
    (hz1 : Fields.column E (t+1) (c-1)=2*z+2)
    (hz2 : Fields.column E (t+2) (c-1)=2*z+2)
    (hz3 : Fields.column E (t+3) (c-1)=4*z+4) :
    4*z+5<=Fields.column E (t+4) (c-1) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ht3 : t+3<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have ho4 := ho (t+4) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have h34 : t+3+1=t+4 := by omega
  have hg0 : growth t=0 := by unfold growth; omega
  have hg1 : growth (t+1)=1 := by unfold growth; omega
  have hg2 : growth (t+2)=0 := by unfold growth; omega
  have hg3 : growth (t+3)=1 := by unfold growth; omega

  -- The first maximum odd output fixes the actual low inlet.
  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=0 := by omega
  have ha0b := Physical.inlet_bound E h t (c-1) ht0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi1,hz0,hz1] at hzstep0
  have ha0 : Fields.inlet E t (c-1)=1 :=
    maximum_odd_inlet_one z (Fields.inlet E t (c-1))
      (Fields.high E t c) ha0b hb0 hzstep0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,ha0] at hin0

  -- The following even plateau fixes the shared preceding value w1=0.
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=0 := by omega
  have ha1b := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,hisub,hi2,hhighz1,hz1,hz2,Nat.add_zero] at hzstep1
  have hmod1 : (2*z+2+Fields.inlet E (t+1) (c-1))%10 =
      2*z+2+Fields.inlet E (t+1) (c-1) := by omega
  rw [hmod1] at hzstep1
  have ha1 : Fields.inlet E (t+1) (c-1)=0 := by omega
  have hw1mod : Fields.column E (t+1) (c-2)%10=0 := by omega
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,ha1] at hin1
  have hw1 : Fields.column E (t+1) (c-2)=0 :=
    zero_of_zero_quotient_and_residue
      (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
      hin1.symm hw1mod

  -- Its preceding odd update, with low quotient1, determines w0=10.
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi2,hhighz0,hw1,Nat.add_zero] at hwstep0
  have hw0 : Fields.column E t (c-2)=10 :=
    odd_zero_from_low_one_forces_ten
      (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      hk0 hin0.symm hwstep0

  -- Reuse the accepted turn theorem one actual column farther left.
  have hw2one : 1<=Fields.column E (t+2) (c-2) := by
    have hturn := OddExtremalTurn.odd_minimal_high_forces_rise
      E h t (c-1) 10 (by omega) (by omega) hodd
      (by
        intro u htu hut
        have hu := ho u htu (by omega)
        omega)
      (by decide) (by decide)
      (by simpa only [hisub] using hw0)
      (by simpa only [hisub] using hw1)
    simpa only [hisub] using hturn
  have hw2positive : 0<Fields.column E (t+2) (c-2) := by omega

  -- The second odd doubled output has actual low inlet0.
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1)=0 := by omega
  have ha2b := Physical.inlet_bound E h (t+2) (c-1) ht2
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,Nat.sub_zero,hi1,hz2,hz3] at hzstep2
  have hdouble : 4*z+4=2*(2*z+2) := by omega
  rw [hdouble] at hzstep2
  have ha2 : Fields.inlet E (t+2) (c-1)=0 :=
    doubled_odd_inlet_zero (2*z+2) (Fields.inlet E (t+2) (c-1))
      (Fields.high E (t+2) c) ha2b hb2 hzstep2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,ha2] at hin2

  -- Actual positive w2 and quotient0 make the same next w3 positive.
  have hwstep2 := Physical.column_step E h (t+2) (c-2) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,Nat.sub_zero,hi2,hhighz2,Nat.add_zero] at hwstep2
  have hw3positive : 0<Fields.column E (t+3) (c-2) :=
    positive_odd_with_zero_low_quotient
      (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2)) hw2positive hin2.symm hwstep2

  -- The last even update retains this w3 in its quotient and residue.
  have hb3 := Physical.high_bound E h (t+3) c ht3
  have hzc3 := Physical.high_step E h (t+3) (c-1) ht3
    (by omega) (by omega)
  rw [hi1,hz3] at hzc3
  have hhighz3 : Fields.high E (t+3) (c-1)=0 := by omega
  have ha3b := Physical.inlet_bound E h (t+3) (c-1) ht3
  have hin3 := Physical.inlet_step E h (t+3) (c-2) ht3
    (by omega) (by omega)
  rw [hi2] at hin3
  have hpositive := positive_quotient_plus_residue
    (Fields.column E (t+3) (c-2)) (Fields.inlet E (t+3) (c-2))
    (Fields.inlet E (t+3) (c-1)) hw3positive hin3
  have hzstep3 := Physical.column_step E h (t+3) (c-1) ht3
    (by omega) (by omega) (by rw [h34]; omega)
  simp only [h34,hg3,hisub,hi2,hhighz3,hz3,Nat.add_zero] at hzstep3
  have hmod3 : (4*z+4+Fields.inlet E (t+3) (c-1))%10 =
      4*z+4+Fields.inlet E (t+3) (c-1) := by omega
  rw [hmod3] at hzstep3
  omega

/-- Direct original-stream form, deriving the finite field contract at t+4. -/
theorem first228_odd_four_step_forces_rise
    (Q : Nat -> List Nat) (h : First228 Q) (t c z : Nat)
    (hc : c+2<(Q 0).length) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz : z<=1)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=z)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=2*z+2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=2*z+2)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=4*z+4) :
    4*z+5<=SpatialFourRigidity.column Q (t+4) (c-1) := by
  exact odd_four_step_forces_rise (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+4)) t c z
    (Nat.le_refl _) hc hodd ho hz hz0 hz1 hz2 hz3

/-- The graph witness's odd-start0,2,2,4,4 trace cannot be physically
realized at this same original-stream column with the stated margins. -/
theorem no_odd_zero_two_two_four_four
    (Q : Nat -> List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=0)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=2)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=4)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=4) : False := by
  have hb := first228_odd_four_step_forces_rise Q h t c 0 hc hodd ho
    (by decide) hz0 hz1 hz2 hz3
  omega

#print axioms odd_four_step_forces_rise
#print axioms first228_odd_four_step_forces_rise
#print axioms no_odd_zero_two_two_four_four
end UniformSixRelaxationProbe.FourStepTurn
