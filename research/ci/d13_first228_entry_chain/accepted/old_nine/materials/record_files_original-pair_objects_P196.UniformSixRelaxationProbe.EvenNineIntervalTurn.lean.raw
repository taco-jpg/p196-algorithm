import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! Parameterized extension of the source-only EvenNineFiveTurn window.
The observed column is9,b,2*b+1 with5<=b<=8, while the first two right
coefficients are only bounded by<=8 and>=10. The same actual preceding
column is retained across all three steps. No prior pending leaf is imported.
This independent draft requires its own strict/replay/imported-audit gate. -/
namespace UniformSixRelaxationProbe.EvenNineIntervalTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem even_nine_interval_hidden (b w k a : Nat)
    (hb : b<=8) (hk : k<=1) (ha : a<=1) (hin : a=(w+k)/10)
    (he : b=(9+a)%10+w%10) : w=10+b := by
  have ha1 : a=1 := by omega
  omega

private theorem odd_middle_hidden_rise (b w k a w' : Nat)
    (_hb : b<=8) (hw : b<=w) (ha : a<=1) (hin : a=(w+k)/10)
    (hz : 2*b+1=(b+a)%10+(b+1)%10)
    (he : w'=(w+k)%10+w%10) : 2*b<=w' := by
  have ha0 : a=0 := by omega
  omega

private theorem even_interval_hidden_lower_bound (b w k a w' : Nat)
    (hblo : 5<=b) (hbhi : b<=8) (hw0 : 2*b<=w)
    (hw1 : w<=18) (hk : k<=1) (hin : a=(w+k)/10)
    (he : w'=(2*b+1+a)%10+(w+1)%10) : 4*b-17<=w' := by
  have ha1 : a=1 := by omega
  omega

/-- At an even start, the same observed column9,b,2*b+1 must next be
at least4*b-17 for5<=b<=8. Its right coefficients need only be at most8
in the first row and at least10 in the second; their upper bound18 is
derived from the actual source laws. -/
theorem even_nine_interval_forces_rise {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c b : Nat)
    (ht : t+3<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hblo : 5<=b) (hbhi : b<=8)
    (hz0 : Fields.column E t (c-1)=9)
    (hz1 : Fields.column E (t+1) (c-1)=b)
    (hz2 : Fields.column E (t+2) (c-1)=2*b+1)
    (hx0 : Fields.column E t c<=8)
    (hx1 : 10<=Fields.column E (t+1) c) :
    4*b-17<=Fields.column E (t+3) (c-1) := by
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

  -- A right coefficient at most8 forces high inlet0 into z0=9.
  have hb0 := Physical.high_bound E h t (c+1) ht0
  have hxc0 := Physical.high_step E h t c ht0
    (by omega) (by omega)
  have hhighc0 : Fields.high E t c=0 := by omega
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0,hhighc0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=0 := by omega

  -- The actual even9->b transition determines the preceding w0=10+b.
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hhighz0,Nat.add_zero] at hzstep0
  have hw0 : Fields.column E t (c-2)=10+b :=
    even_nine_interval_hidden
      b (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      (Fields.inlet E t (c-1)) hbhi hk0 ha0 hin0 hzstep0

  -- Its own even update has a first digit at leastb, so w1>=b.
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hw0] at hwstep0
  have hwfirst : b<=(10+b+Fields.inlet E t (c-2))%10 := by omega
  have hw1 : b<=Fields.column E (t+1) (c-2) := by omega

  -- A right coefficient at least10 forces high inlet1 into z1=b.
  -- Its actual upper bound18 makes this exact, and high into w1 is0.
  have hb1 := Physical.high_bound E h (t+1) (c+1) ht1
  have hxb1 := Physical.column_bound E h (t+1) c ht1
  have hxc1 := Physical.high_step E h (t+1) c ht1
    (by omega) (by omega)
  have hhighc1 : Fields.high E (t+1) c=1 := by omega
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1,hhighc1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=0 := by omega
  have ha1 := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2] at hin1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hz1,hz2,hhighc1] at hzstep1
  have hwstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhighz1,Nat.add_zero] at hwstep1
  have hw2 : 2*b<=Fields.column E (t+2) (c-2) :=
    odd_middle_hidden_rise
      b (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-1)) (Fields.column E (t+2) (c-2))
      hbhi hw1 ha1 hin1 hzstep1 hwstep1

  -- The last even update uses that same w2, bounded as an actual source.
  have hw2b := Physical.column_bound E h (t+2) (c-2) ht2
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2] at hin2
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1)=1 := by omega
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hhighz2] at hzstep2
  exact even_interval_hidden_lower_bound
    b (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
    (Fields.inlet E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
    hblo hbhi hw2 hw2b hk2 hin2 hzstep2

/-- Direct original-stream form at horizon t+3. The same two columns,
the four origin margins and the parameter interval remain explicit. -/
theorem first228_even_nine_interval_forces_rise
    (Q : Nat -> List Nat) (h : First228 Q) (t c b : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hblo : 5<=b) (hbhi : b<=8)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=9)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=b)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=2*b+1)
    (hx0 : SpatialFourRigidity.column Q t c<=8)
    (hx1 : 10<=SpatialFourRigidity.column Q (t+1) c) :
    4*b-17<=SpatialFourRigidity.column Q (t+3) (c-1) := by
  exact even_nine_interval_forces_rise (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c b
    (Nat.le_refl _) hc heven ho hblo hbhi hz0 hz1 hz2 hx0 hx1

#print axioms even_nine_interval_forces_rise
#print axioms first228_even_nine_interval_forces_rise
end UniformSixRelaxationProbe.EvenNineIntervalTurn
