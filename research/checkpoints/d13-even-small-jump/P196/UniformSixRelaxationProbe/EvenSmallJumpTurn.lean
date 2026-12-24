import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! An actual small even jump forces a later same-column repeat.
The preceding physical column is shared across the three transitions.
Only established Physical and First228Fields interfaces are imported.
This source requires its own strict/replay/imported-audit gate. -/
namespace UniformSixRelaxationProbe.EvenSmallJumpTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem maximal_jump_prefix (r v k : Nat)
    (hv : v<=18) (hk : k<=1)
    (he : r+10=(r+(v+k)/10)%10+v%10) : v=9 ∧ k=1 := by
  have ha : (v+k)/10<=1 := by omega
  have ha1 : (v+k)/10=1 := by omega
  constructor <;> omega

private theorem odd_jump_prefix (r v k : Nat)
    (hv : v<=9) (hk : k<=1)
    (he : 2*r+1=(r+10+(v+k)/10)%10+(r+10)%10) : v=9 ∧ k=1 := by
  have ha : (v+k)/10<=1 := by omega
  have ha1 : (v+k)/10=1 := by omega
  constructor <;> omega

/-- The same observed column r,r+10,2*r+1 repeats its last value when
r<=3 and the actual middle right coefficient is at most8. -/
theorem even_small_jump_forces_repeat {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c r : Nat)
    (ht : t+3<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hr : r<=3)
    (hy0 : Fields.column E t (c-1)=r)
    (hy1 : Fields.column E (t+1) (c-1)=r+10)
    (hy2 : Fields.column E (t+2) (c-1)=2*r+1)
    (hx1 : Fields.column E (t+1) c<=8) :
    Fields.column E (t+3) (c-1)=2*r+1 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega

  -- The small first coefficient has actual high carry0.
  have hb0 := Physical.high_bound E h t c ht0
  have hyhigh0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hy0] at hyhigh0
  have hhighy0 : Fields.high E t (c-1)=0 := by omega

  -- The maximal first jump forces the SAME preceding coefficient9,
  -- with its actual low inlet1.
  have hvb0 := Physical.column_bound E h t (c-2) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hystep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hy0,hy1,hhighy0,Nat.add_zero] at hystep0
  rw [hin0] at hystep0
  have hvk0 := maximal_jump_prefix r (Fields.column E t (c-2))
    (Fields.inlet E t (c-2)) hvb0 hk0 hystep0
  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hvk0.1,hvk0.2] at hvstep0
  have hv1 : Fields.column E (t+1) (c-2)<=9 := by omega

  -- The actual middle right coefficient gives high inlet0 into r+10.
  have hb1 := Physical.high_bound E h (t+1) (c+1) ht1
  have hxhigh1 := Physical.high_step E h (t+1) c ht1
    (by omega) (by omega)
  have hhighc1 : Fields.high E (t+1) c=0 := by omega
  have hyhigh1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hy1,hhighc1] at hyhigh1
  have hhighy1 : Fields.high E (t+1) (c-1)=1 := by omega

  -- The middle output forces that SAME preceding coefficient back to9
  -- with low inlet1. Its odd physical output is therefore exactly0.
  have hk1 := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2] at hin1
  have hystep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hy1,hy2,hhighc1,Nat.add_zero] at hystep1
  rw [hin1] at hystep1
  have hvk1 := odd_jump_prefix r (Fields.column E (t+1) (c-2))
    (Fields.inlet E (t+1) (c-2)) hv1 hk1 hystep1
  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hvk1.1,hvk1.2,hhighy1] at hvstep1
  have hv2 : Fields.column E (t+2) (c-2)=0 := by omega

  -- Both actual inlets to the final small observed coefficient vanish.
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,hv2] at hin2
  have hlowy2 : Fields.inlet E (t+2) (c-1)=0 := by omega
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hyhigh2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hy2] at hyhigh2
  have hhighy2 : Fields.high E (t+2) (c-1)=0 := by omega
  have hystep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hy2,hv2,hlowy2,hhighy2,Nat.add_zero] at hystep2
  omega

/-- Direct original-stream form at horizon t+3, retaining the same column,
its middle right neighbor, and the four explicit origin margins. -/
theorem first228_even_small_jump_forces_repeat
    (Q : Nat -> List Nat) (h : First228 Q) (t c r : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hr : r<=3)
    (hy0 : SpatialFourRigidity.column Q t (c-1)=r)
    (hy1 : SpatialFourRigidity.column Q (t+1) (c-1)=r+10)
    (hy2 : SpatialFourRigidity.column Q (t+2) (c-1)=2*r+1)
    (hx1 : SpatialFourRigidity.column Q (t+1) c<=8) :
    SpatialFourRigidity.column Q (t+3) (c-1)=2*r+1 := by
  exact even_small_jump_forces_repeat (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c r
    (Nat.le_refl _) hc heven ho hr hy0 hy1 hy2 hx1

#print axioms even_small_jump_forces_repeat
#print axioms first228_even_small_jump_forces_repeat
end UniformSixRelaxationProbe.EvenSmallJumpTurn
