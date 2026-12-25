import P196.UniformSixRelaxationProbe.FourStepTurn
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! Finite same-field transport of the four-step necessary filter.
The odd-rotation branch is proved on the original high coefficients.
It does not assume a globally complemented field. Source rows are strictly
before T; the final observed row may equal T and has no carry premise.
SOURCE ONLY until strict compilation, same-object replay and imported audit. -/
namespace UniformSixRelaxationProbe.NormalizedFourStepTurn

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem minimal_high_inlet_zero (q a b y : Nat)
    (_hqlo : 10<=q) (_hqhi : q<=18) (ha : a<=1) (hb : b<=1)
    (hy : y+20=2*q)
    (he : y=(q+a)%10+(q+b)%10) : a=0 := by
  omega

private theorem maximum_high_inlet_one (q a b y : Nat)
    (_hqlo : 10<=q) (_hqhi : q<=18) (ha : a<=1) (hb : b<=1)
    (hy : y+18=2*q)
    (he : y=(q+a)%10+(q+b)%10) : a=1 := by
  omega

private theorem plateau_predecessor_eighteen (w k a q : Nat)
    (hw : w<=18) (hk : k<=1) (ha : a<=1)
    (hqlo : 10<=q) (hqhi : q<=16)
    (hin : a=(w+k)/10)
    (he : q=(q+a)%10+(w+1)%10) : w=18 := by
  have hquot : (q+a)/10=1 := by omega
  have hqa : (q+a)%10+10=q+a := by
    simpa only [hquot, Nat.mul_one] using Nat.mod_add_div (q+a) 10
  have hwrem : (w+1)%10<10 := Nat.mod_lt _ (by decide)
  have ha1 : a=1 := by omega
  have hwlo : 9<=w := by
    by_cases hn : 9<=w
    · exact hn
    · have hzero : (w+k)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
  have hwquot : (w+1)/10=1 := by omega
  have hweq : (w+1)%10+10=w+1 := by
    simpa only [hwquot, Nat.mul_one] using Nat.mod_add_div (w+1) 10
  omega

private theorem odd_eighteen_from_low_zero_forces_eight (w k : Nat)
    (hk : k<=1) (hq : (w+k)/10=0)
    (he : 18=(w+k)%10+(w+1)%10) : w=8 := by
  omega

private theorem odd_high_one_next_below_eighteen (w k y : Nat)
    (hw : w<=17) (hk : k<=1) (hq : (w+k)/10=1)
    (he : y=(w+k)%10+(w+1)%10) : y<=17 := by
  omega

private theorem quotient_shifted_residue_le_nine (w k a : Nat)
    (hw : w<=17) (hk : k<=1) (ha : a=(w+k)/10) :
    a+(w+1)%10<=9 := by
  omega

/-- The actual odd-start high trace
18-z,16-2*z,16-2*z,14-4*z, for z<=1, forces the next
coefficient plus4*z to be at most13. Additive hypotheses avoid truncated
subtraction and specify those four exact original coefficients. -/
theorem odd_four_step_complement_forces_fall {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c z : Nat)
    (ht : t+4<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz : z<=1)
    (hz0 : Fields.column E t (c-1)+z=18)
    (hz1 : Fields.column E (t+1) (c-1)+2*z=16)
    (hz2 : Fields.column E (t+2) (c-1)+2*z=16)
    (hz3 : Fields.column E (t+3) (c-1)+4*z=14) :
    Fields.column E (t+4) (c-1)+4*z<=13 := by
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

  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1] at hzc0
  have hhighz0 : Fields.high E t (c-1)=1 := by omega
  have ha0b := Physical.inlet_bound E h t (c-1) ht0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi1] at hzstep0
  have ha0 : Fields.inlet E t (c-1)=0 :=
    minimal_high_inlet_zero (Fields.column E t (c-1))
      (Fields.inlet E t (c-1)) (Fields.high E t c)
      (Fields.column E (t+1) (c-1))
      (by omega) (by omega) ha0b hb0 (by omega) hzstep0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,ha0] at hin0

  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=1 := by omega
  have ha1b := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hk1b := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hw1b := Physical.column_bound E h (t+1) (c-2) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2] at hin1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,hisub,hi2,hhighz1] at hzstep1
  have hz12 : Fields.column E (t+2) (c-1)=
      Fields.column E (t+1) (c-1) := by omega
  rw [hz12] at hzstep1
  have hw1 : Fields.column E (t+1) (c-2)=18 :=
    plateau_predecessor_eighteen
      (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-1)) (Fields.column E (t+1) (c-1))
      hw1b hk1b ha1b (by omega) (by omega) hin1 hzstep1

  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,Nat.sub_zero,hi2,hhighz0,hw1] at hwstep0
  have hw0 : Fields.column E t (c-2)=8 :=
    odd_eighteen_from_low_zero_forces_eight
      (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      hk0 hin0.symm hwstep0

  have hw2 : Fields.column E (t+2) (c-2)<=17 := by
    have hturn := OddExtremalTurn.odd_maximal_low_forces_fall
      E h t (c-1) 8 (by omega) (by omega) hodd
      (by
        intro u htu hut
        have hu := ho u htu (by omega)
        omega)
      (by decide) (by decide)
      (by simpa only [hisub] using hw0)
      (by simpa only [hisub] using hw1)
    simpa only [hisub] using hturn

  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1)=1 := by omega
  have ha2b := Physical.inlet_bound E h (t+2) (c-1) ht2
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,Nat.sub_zero,hi1] at hzstep2
  have ha2 : Fields.inlet E (t+2) (c-1)=1 :=
    maximum_high_inlet_one (Fields.column E (t+2) (c-1))
      (Fields.inlet E (t+2) (c-1)) (Fields.high E (t+2) c)
      (Fields.column E (t+3) (c-1))
      (by omega) (by omega) ha2b hb2 (by omega) hzstep2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,ha2] at hin2
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hwstep2 := Physical.column_step E h (t+2) (c-2) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,Nat.sub_zero,hi2,hhighz2] at hwstep2
  have hw3 : Fields.column E (t+3) (c-2)<=17 :=
    odd_high_one_next_below_eighteen
      (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2)) hw2 hk2 hin2.symm hwstep2

  have hb3 := Physical.high_bound E h (t+3) c ht3
  have hzc3 := Physical.high_step E h (t+3) (c-1) ht3
    (by omega) (by omega)
  rw [hi1] at hzc3
  have hhighz3 : Fields.high E (t+3) (c-1)=1 := by omega
  have ha3b := Physical.inlet_bound E h (t+3) (c-1) ht3
  have hk3 := Physical.inlet_bound E h (t+3) (c-2) ht3
  have hin3 := Physical.inlet_step E h (t+3) (c-2) ht3
    (by omega) (by omega)
  rw [hi2] at hin3
  have hsum := quotient_shifted_residue_le_nine
    (Fields.column E (t+3) (c-2)) (Fields.inlet E (t+3) (c-2))
    (Fields.inlet E (t+3) (c-1)) hw3 hk3 hin3
  have hzstep3 := Physical.column_step E h (t+3) (c-1) ht3
    (by omega) (by omega) (by rw [h34]; omega)
  simp only [h34,hg3,hisub,hi2,hhighz3] at hzstep3
  have hmod3 : (Fields.column E (t+3) (c-1)+
      Fields.inlet E (t+3) (c-1))%10 =
      Fields.column E (t+3) (c-1)-10+
      Fields.inlet E (t+3) (c-1) := by omega
  rw [hmod3] at hzstep3
  omega

/-- The original four-step necessary condition holds for every fixed
normalization rotation while retaining the absolute odd start. -/
theorem fields_normalized_four_step_forces_rise {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c z : Nat)
    (ht : t+4<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz : z<=1)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=z)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=2*z+2)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=2*z+2)
    (hz3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=4*z+4) :
    4*z+5<=normalizeCoefficient rotation (Fields.column E (t+4) (c-1)) := by
  by_cases hr : rotation%2=0
  · simp only [normalizeCoefficient,if_pos hr] at hz0 hz1 hz2 hz3 ⊢
    exact FourStepTurn.odd_four_step_forces_rise E h t c z
      ht hc hodd ho hz hz0 hz1 hz2 hz3
  · have ht0 : t<T := by omega
    have ht1 : t+1<T := by omega
    have ht2 : t+2<T := by omega
    have ht3 : t+3<T := by omega
    have hb0 := Physical.column_bound E h t (c-1) ht0
    have hb1 := Physical.column_bound E h (t+1) (c-1) ht1
    have hb2 := Physical.column_bound E h (t+2) (c-1) ht2
    have hb3 := Physical.column_bound E h (t+3) (c-1) ht3
    simp only [normalizeCoefficient,if_neg hr] at hz0 hz1 hz2 hz3 ⊢
    have hdual := odd_four_step_complement_forces_fall E h t c z
      ht hc hodd ho hz (by omega) (by omega) (by omega) (by omega)
    omega

/-- Direct genuine First228 form with the same fixed normalization and
finite margin. No entry, periodic hidden field, or global complement premise. -/
theorem first228_normalized_four_step_forces_rise
    (Q : Nat -> List Nat) (h : First228 Q) (rotation t c z : Nat)
    (hc : c+2<(Q 0).length) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz : z<=1)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=z)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=2*z+2)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=2*z+2)
    (hz3 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1))=4*z+4) :
    4*z+5<=normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1)) := by
  exact fields_normalized_four_step_forces_rise (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+4)) rotation t c z
    (Nat.le_refl _) hc hodd ho hz hz0 hz1 hz2 hz3

#print axioms odd_four_step_complement_forces_fall
#print axioms fields_normalized_four_step_forces_rise
#print axioms first228_normalized_four_step_forces_rise
end UniformSixRelaxationProbe.NormalizedFourStepTurn
