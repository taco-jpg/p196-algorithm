import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A three-step obstruction using two observed physical columns.
The same earlier column occurs in the low quotient and in both actual
updates. Only source times strictly before T are bounded; the final
target may equal T. No abstract graph realization is assumed.
This draft requires its own strict/replay/imported-audit gate. -/
namespace UniformSixRelaxationProbe.EvenNineFiveTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem even_nine_five_hidden_fifteen (w k a : Nat)
    (hk : k<=1) (ha : a<=1) (hin : a=(w+k)/10)
    (he : 5=(9+a)%10+w%10) : w=15 := by
  have ha1 : a=1 := by omega
  omega

private theorem odd_five_eleven_hidden_rise (w k a w' : Nat)
    (hw : 5<=w) (ha : a<=1) (hin : a=(w+k)/10)
    (hz : 11=(5+a)%10+(5+1)%10)
    (he : w'=(w+k)%10+w%10) : 10<=w' := by
  have ha0 : a=0 := by omega
  omega

private theorem even_eleven_hidden_lower_bound (w k a w' : Nat)
    (hw0 : 10<=w) (hw1 : w<=18) (hk : k<=1)
    (hin : a=(w+k)/10)
    (he : w'=(11+a)%10+(w+1)%10) : 3<=w' := by
  have ha1 : a=1 := by omega
  omega

/-- At an even start, the same observed column9,5,11 must next be at
least3 when its immediate right neighbor is5,15 in the first two rows.
Every carry and the shared preceding column come from the same E. -/
theorem even_nine_five_eleven_forces_three {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+3<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hz0 : Fields.column E t (c-1)=9)
    (hz1 : Fields.column E (t+1) (c-1)=5)
    (hz2 : Fields.column E (t+2) (c-1)=11)
    (hx0 : Fields.column E t c=5)
    (hx1 : Fields.column E (t+1) c=15) :
    3<=Fields.column E (t+3) (c-1) := by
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

  -- Right value5 forces high inlet0 at the first observed coefficient.
  have hb0 := Physical.high_bound E h t (c+1) ht0
  have hxc0 := Physical.high_step E h t c ht0
    (by omega) (by omega)
  rw [hx0] at hxc0
  have hhighc0 : Fields.high E t c=0 := by omega
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0,hhighc0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=0 := by omega

  -- The actual even9->5 transition determines the preceding w0=15.
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hhighz0,Nat.add_zero] at hzstep0
  have hw0 : Fields.column E t (c-2)=15 :=
    even_nine_five_hidden_fifteen
      (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
      (Fields.inlet E t (c-1)) hk0 ha0 hin0 hzstep0

  -- Its own even update has a first digit at least5, so w1>=5.
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hw0] at hwstep0
  have hwfirst : 5<=(15+Fields.inlet E t (c-2))%10 := by omega
  have hw1 : 5<=Fields.column E (t+1) (c-2) := by omega

  -- Right value15 forces high inlet1 into z1=5, but high into w1 is0.
  have hb1 := Physical.high_bound E h (t+1) (c+1) ht1
  have hxc1 := Physical.high_step E h (t+1) c ht1
    (by omega) (by omega)
  rw [hx1] at hxc1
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
  have hw2 : 10<=Fields.column E (t+2) (c-2) :=
    odd_five_eleven_hidden_rise
      (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-1)) (Fields.column E (t+2) (c-2))
      hw1 ha1 hin1 hzstep1 hwstep1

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
  exact even_eleven_hidden_lower_bound
    (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
    (Fields.inlet E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
    hw2 hw2b hk2 hin2 hzstep2

/-- The finite Fields contract is derived from the original First228
stream at horizon t+3, with no separate width or carry-law premise. -/
theorem first228_even_nine_five_eleven_forces_three
    (Q : Nat -> List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=9)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=5)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=11)
    (hx0 : SpatialFourRigidity.column Q t c=5)
    (hx1 : SpatialFourRigidity.column Q (t+1) c=15) :
    3<=SpatialFourRigidity.column Q (t+3) (c-1) := by
  exact even_nine_five_eleven_forces_three (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hx0 hx1

/-- The displayed two-column window of the abstract six-state witness
cannot occur at these same physical columns with the stated margins. -/
theorem no_even_nine_five_eleven_two
    (Q : Nat -> List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+3 -> origin u+3<=c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=9)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=5)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=11)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=2)
    (hx0 : SpatialFourRigidity.column Q t c=5)
    (hx1 : SpatialFourRigidity.column Q (t+1) c=15) : False := by
  have hb := first228_even_nine_five_eleven_forces_three
    Q h t c hc heven ho hz0 hz1 hz2 hx0 hx1
  omega

#print axioms even_nine_five_eleven_forces_three
#print axioms first228_even_nine_five_eleven_forces_three
#print axioms no_even_nine_five_eleven_two
end UniformSixRelaxationProbe.EvenNineFiveTurn
