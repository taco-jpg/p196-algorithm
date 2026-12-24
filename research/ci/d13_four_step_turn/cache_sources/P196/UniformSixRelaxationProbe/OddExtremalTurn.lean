import P196.UniformSixRelaxationProbe.SharedThird
import P196.SpatialFourRigidity.PeriodFree.Physical

/-! Extremal odd outputs must turn at the following physical update.
The same preceding coefficient supplies both updates and the intervening
low carry. No neighboring coefficient values, chosen inlet, cap, return,
uniform bulk, or spatial-four reference is assumed. -/
namespace UniformSixRelaxationProbe.OddExtremalTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem minimal_high_inlet_zero (z a b : Nat)
    (hzlo : 10<=z) (hzhi : z<=14) (ha : a<=1) (hb : b<=1)
    (he : 2*(z-10)=(z+a)%10+(z+b)%10) : a=0 := by
  omega

private theorem maximal_low_inlet_one (z a b : Nat)
    (_hzlo : 4<=z) (_hzhi : z<=8) (ha : a<=1) (hb : b<=1)
    (he : 2*z+2=(z+a)%10+(z+b)%10) : a=1 := by
  omega

/-- An odd update with actual low carry one cannot produce coefficient18. -/
private theorem odd_low_one_next_below_eighteen (w k w' : Nat)
    (hw : w<=18) (hk : k<=1) (ha : (w+k)/10=1)
    (hstep : w'=(w+k)%10+w%10) : w'<18 := by
  omega

/-- The quotient and shifted residue come from the same next coefficient. -/
private theorem next_quotient_shifted_residue_le_nine (w k a : Nat)
    (hw : w<18) (hk : k<=1) (ha : a=(w+k)/10) :
    a+(w+1)%10<=9 := by
  omega

/-- For source z in10..14, its minimum odd output2*(z-10) must rise
strictly at the following update. Only the two displayed values are fixed. -/
theorem odd_minimal_high_forces_rise {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c z : Nat)
    (ht : t+2<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+2 -> origin u+3<=c)
    (hzlo : 10<=z) (hzhi : z<=14)
    (hz0 : Fields.column E t (c-1)=z)
    (hz1 : Fields.column E (t+1) (c-1)=2*(z-10)) :
    2*(z-10)+1 <= Fields.column E (t+2) (c-1) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have hitime : t+1+1=t+2 := by omega
  have hg0 : growth t=0 := by unfold growth; omega
  have hg1 : growth (t+1)=1 := by unfold growth; omega

  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0 (by omega) (by omega)
  rw [hi1,hz0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=1 := by omega
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=0 := by omega

  have ha0b := Physical.inlet_bound E h t (c-1) ht0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi1,hz0,hz1] at hzstep0
  have ha0 : Fields.inlet E t (c-1)=0 :=
    minimal_high_inlet_zero z (Fields.inlet E t (c-1))
      (Fields.high E t c) hzlo hzhi ha0b hb0 hzstep0

  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,ha0] at hin0
  have hwstep := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi2,hhighz0] at hwstep
  have hwpositive : 0<Fields.column E (t+1) (c-2) :=
    SharedThird.odd_low_zero_next_positive
      (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2)) hin0.symm hwstep

  have ha1b := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2] at hin1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [hitime]; omega)
  simp only [hitime,hg1,hisub,hi2,hhighz1,hz1,Nat.add_zero] at hzstep1
  have hmod : (2*(z-10)+Fields.inlet E (t+1) (c-1))%10 =
      2*(z-10)+Fields.inlet E (t+1) (c-1) := by omega
  rw [hmod] at hzstep1
  have hpositive : 1<=Fields.inlet E (t+1) (c-1)+
      Fields.column E (t+1) (c-2)%10 := by omega
  omega

/-- For source z in4..8, its maximum odd output2*z+2 must fall
strictly at the following update. The original physical witness is used. -/
theorem odd_maximal_low_forces_fall {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c z : Nat)
    (ht : t+2<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+2 -> origin u+3<=c)
    (hzlo : 4<=z) (hzhi : z<=8)
    (hz0 : Fields.column E t (c-1)=z)
    (hz1 : Fields.column E (t+1) (c-1)=2*z+2) :
    Fields.column E (t+2) (c-1)<=2*z+1 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have hitime : t+1+1=t+2 := by omega
  have hg0 : growth t=0 := by unfold growth; omega
  have hg1 : growth (t+1)=1 := by unfold growth; omega

  have ha0b := Physical.inlet_bound E h t (c-1) ht0
  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0 (by omega) (by omega)
  rw [hi1,hz0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=0 := by omega
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi1,hz0,hz1] at hzstep0
  have ha0 : Fields.inlet E t (c-1)=1 :=
    maximal_low_inlet_one z (Fields.inlet E t (c-1))
      (Fields.high E t c) hzlo hzhi ha0b hb0 hzstep0

  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,ha0] at hin0
  have hw0b := Physical.column_bound E h t (c-2) ht0
  have hk0b := Physical.inlet_bound E h t (c-2) ht0
  have hwstep := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi2,hhighz0,Nat.add_zero] at hwstep
  have hw1b : Fields.column E (t+1) (c-2)<18 :=
    odd_low_one_next_below_eighteen
      (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2)) hw0b hk0b hin0.symm hwstep

  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=1 := by omega
  have ha1b := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hk1b := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2] at hin1
  have hsum := next_quotient_shifted_residue_le_nine
    (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
    (Fields.inlet E (t+1) (c-1)) hw1b hk1b hin1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [hitime]; omega)
  simp only [hitime,hg1,hisub,hi2,hhighz1,hz1] at hzstep1
  have hmod : (2*z+2+Fields.inlet E (t+1) (c-1))%10 =
      2*z+2-10+Fields.inlet E (t+1) (c-1) := by omega
  rw [hmod] at hzstep1
  omega

#print axioms odd_minimal_high_forces_rise
#print axioms odd_maximal_low_forces_fall
end UniformSixRelaxationProbe.OddExtremalTurn
