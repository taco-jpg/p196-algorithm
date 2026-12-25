import P196.UniformSixRelaxationProbe.EvenNineIntervalTurn
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! The odd-rotation counterpart of the accepted nine-interval filter.
Every transition reads the SAME actual preceding column. The new actual
dual retains an even absolute start, the original four-row origin margin,
and a target-only last row. The normalized theorem reuses the original
accepted theorem in the even-rotation branch. No complemented Fields
stream, terminal source bound, periodicity, or entry premise is assumed. -/
namespace UniformSixRelaxationProbe.NormalizedEvenNineIntervalTurn

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem first_hidden (b w k a q : Nat)
    (hb : b <= 8) (ha : a <= 1)
    (hin : a = (w+k)/10) (hq : q+b = 18)
    (he : q = (9+a)%10+(w+1)%10) : w+b = 8 := by
  have hr : (w+1)%10 < 10 := Nat.mod_lt _ (by decide)
  have ha0 : a = 0 := by omega
  rw [ha0] at hin he
  have hw9 : w <= 9 := by omega
  have hw8 : w <= 8 := by omega
  have hm : (w+1)%10 = w+1 := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  omega

private theorem even_hidden_upper (b w k digit out : Nat)
    (hw : w+b = 8) (hk : k <= 1) (hd : digit < 10)
    (he : out = (w+k)%10+digit) : out+b <= 18 := by
  have hm : (w+k)%10 <= w+k := Nat.mod_le _ _
  omega

private theorem middle_inlet_one (b q out a : Nat)
    (hblo : 5 <= b) (hbhi : b <= 8)
    (hq : q+b = 18) (hout : out+2*b = 17) (ha : a <= 1)
    (he : out = (q+a)%10+q%10) : a = 1 := by
  have hqlo : 10 <= q := by omega
  have hqhi : q <= 13 := by omega
  have hm0 : q%10 = q-10 := by omega
  have hm1 : (q+a)%10 = q+a-10 := by omega
  rw [hm0,hm1] at he
  omega

private theorem odd_hidden_upper (b w k out : Nat)
    (hb : 5 <= b) (hw : w+b <= 18) (hk : k <= 1)
    (hin : 1 = (w+k)/10)
    (he : out = (w+k)%10+(w+1)%10) : out+2*b <= 18 := by
  have hwlo : 9 <= w := by omega
  have hwhi : w <= 13 := by omega
  have hm0 : (w+k)%10 = w+k-10 := by omega
  have hm1 : (w+1)%10 = w+1-10 := by omega
  rw [hm0,hm1] at he
  omega

private theorem final_even_upper (b q w k a out : Nat)
    (hb : 5 <= b) (hq : q+2*b = 17) (hw : w+2*b <= 18)
    (hk : k <= 1) (hin : a = (w+k)/10)
    (he : out = (q+a)%10+w%10) : out+4*b <= 35 := by
  have ha0 : a = 0 := by omega
  have hqsmall : q < 10 := by omega
  have hwsmall : w < 10 := by omega
  rw [ha0,Nat.add_zero,Nat.mod_eq_of_lt hqsmall,
    Nat.mod_eq_of_lt hwsmall] at he
  omega

/-- Actual high-side dual of the accepted nine-interval lower bound.
Only rows t,t+1,t+2 supply source bounds and updates. Row t+3 may equal T.
The same inward column c-2 supplies all three observed-column updates. -/
theorem even_nine_interval_complement_forces_fall {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c b : Nat)
    (ht : t+3 <= T) (hc : c+2 < M) (heven : t%2 = 0)
    (ho : forall u, t <= u -> u <= t+3 -> origin u+3 <= c)
    (hblo : 5 <= b) (hbhi : b <= 8)
    (hz0 : Fields.column E t (c-1) = 9)
    (hz1 : Fields.column E (t+1) (c-1)+b = 18)
    (hz2 : Fields.column E (t+2) (c-1)+2*b = 17)
    (hx0 : 10 <= Fields.column E t c)
    (hx1 : Fields.column E (t+1) c <= 8) :
    Fields.column E (t+3) (c-1)+4*b <= 35 := by
  have ht0 : t < T := by omega
  have ht1 : t+1 < T := by omega
  have ht2 : t+2 < T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have hi1 : c-1+1 = c := by omega
  have hi2 : c-2+1 = c-1 := by omega
  have hi3 : c-3+1 = c-2 := by omega
  have hisub : c-1-1 = c-2 := by omega
  have hisub2 : c-2-1 = c-3 := by omega
  have h12 : t+1+1 = t+2 := by omega
  have h23 : t+2+1 = t+3 := by omega
  have hg0 : growth t = 1 := by unfold growth; omega
  have hg1 : growth (t+1) = 0 := by unfold growth; omega
  have hg2 : growth (t+2) = 1 := by unfold growth; omega

  -- The large right coefficient forces both source-zero highs to one.
  have hxb0 := Physical.column_bound E h t c ht0
  have hh0 := Physical.high_bound E h t (c+1) ht0
  have hxc0 := Physical.high_step E h t c ht0
    (by omega) (by omega)
  have hhighc0 : Fields.high E t c = 1 := by omega
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0,hhighc0] at hzc0
  have hhighz0 : Fields.high E t (c-1) = 1 := by omega

  -- The observed first update fixes the actual inward value w0+b=8.
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hhighz0] at hzstep0
  have hw0 : Fields.column E t (c-2)+b = 8 :=
    first_hidden b (Fields.column E t (c-2))
      (Fields.inlet E t (c-2)) (Fields.inlet E t (c-1))
      (Fields.column E (t+1) (c-1)) hbhi ha0 hin0 hz1 hzstep0

  -- Its own even update uses only a bounded remainder at depth three.
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub2,hi3] at hwstep0
  have hw1 : Fields.column E (t+1) (c-2)+b <= 18 :=
    even_hidden_upper b (Fields.column E t (c-2))
      (Fields.inlet E t (c-2))
      ((Fields.column E t (c-3)+Fields.high E t (c-2))%10)
      (Fields.column E (t+1) (c-2))
      hw0 hk0 (Nat.mod_lt _ (by decide)) hwstep0

  -- The small right coefficient makes high(c)=0, while high(c-1)=1.
  have hh1 := Physical.high_bound E h (t+1) (c+1) ht1
  have hxc1 := Physical.high_step E h (t+1) c ht1
    (by omega) (by omega)
  have hhighc1 : Fields.high E (t+1) c = 0 := by omega
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hhighc1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1) = 1 := by omega
  have ha1 := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hhighc1,Nat.add_zero] at hzstep1
  have ha1one : Fields.inlet E (t+1) (c-1) = 1 :=
    middle_inlet_one b (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1)) (Fields.inlet E (t+1) (c-1))
      hblo hbhi hz1 hz2 ha1 hzstep1

  -- The SAME inward odd update now gives w2+2*b<=18.
  have hk1 := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,ha1one] at hin1
  have hwstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhighz1] at hwstep1
  have hw2 : Fields.column E (t+2) (c-2)+2*b <= 18 :=
    odd_hidden_upper b (Fields.column E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-2)) (Fields.column E (t+2) (c-2))
      hblo hw1 hk1 hin1 hwstep1

  -- The final source has high zero and inlet zero; its target needs no bound.
  have hh2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1) = 0 := by omega
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2] at hin2
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hhighz2,Nat.add_zero] at hzstep2
  exact final_even_upper b (Fields.column E (t+2) (c-1))
    (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
    (Fields.inlet E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
    hblo hz2 hw2 hk2 hin2 hzstep2

/-- Raw normalized coefficient readouts satisfy the original interval
filter for either fixed rotation parity. Absolute time remains even.
The odd branch uses the new actual dual, never a complemented Fields law. -/
theorem fields_normalized_nine_interval_forces_rise {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c b : Nat)
    (ht : t+3 <= T) (hc : c+2 < M) (heven : t%2 = 0)
    (ho : forall u, t <= u -> u <= t+3 -> origin u+3 <= c)
    (hblo : 5 <= b) (hbhi : b <= 8)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1)) = 9)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1)) = b)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1)) = 2*b+1)
    (hx0 : normalizeCoefficient rotation (Fields.column E t c) <= 8)
    (hx1 : 10 <= normalizeCoefficient rotation (Fields.column E (t+1) c)) :
    4*b-17 <= normalizeCoefficient rotation (Fields.column E (t+3) (c-1)) := by
  by_cases he : rotation%2 = 0
  · simp only [normalizeCoefficient,if_pos he] at hz0 hz1 hz2 hx0 hx1 ⊢
    exact EvenNineIntervalTurn.even_nine_interval_forces_rise
      E h t c b ht hc heven ho hblo hbhi hz0 hz1 hz2 hx0 hx1
  · simp only [normalizeCoefficient,if_neg he] at hz0 hz1 hz2 hx0 hx1 ⊢
    have hq0 : Fields.column E t (c-1) = 9 := by omega
    have hq1 : Fields.column E (t+1) (c-1)+b = 18 := by omega
    have hq2 : Fields.column E (t+2) (c-1)+2*b = 17 := by omega
    have hr0 : 10 <= Fields.column E t c := by omega
    have hr1 : Fields.column E (t+1) c <= 8 := by omega
    have hout := even_nine_interval_complement_forces_fall
      E h t c b ht hc heven ho hblo hbhi hq0 hq1 hq2 hr0 hr1
    omega

/-- Genuine First228 specialization of the complete normalized filter.
The four-row origin margin and all normalized observed facts stay explicit. -/
theorem first228_normalized_nine_interval_forces_rise
    (Q : Nat -> List Nat) (hQ : First228 Q) (rotation t c b : Nat)
    (hc : c+2 < (Q 0).length) (heven : t%2 = 0)
    (ho : forall u, t <= u -> u <= t+3 -> origin u+3 <= c)
    (hblo : 5 <= b) (hbhi : b <= 8)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1)) = 9)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1)) = b)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1)) = 2*b+1)
    (hx0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t c) <= 8)
    (hx1 : 10 <= normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) c)) :
    4*b-17 <= normalizeCoefficient rotation
      (SpatialFourRigidity.column Q (t+3) (c-1)) := by
  exact fields_normalized_nine_interval_forces_rise (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+3)) rotation t c b
    (Nat.le_refl _) hc heven ho hblo hbhi hz0 hz1 hz2 hx0 hx1

#print axioms even_nine_interval_complement_forces_fall
#print axioms fields_normalized_nine_interval_forces_rise
#print axioms first228_normalized_nine_interval_forces_rise
end UniformSixRelaxationProbe.NormalizedEvenNineIntervalTurn
