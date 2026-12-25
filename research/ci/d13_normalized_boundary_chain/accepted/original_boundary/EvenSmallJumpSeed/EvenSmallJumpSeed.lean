import P196.UniformSixRelaxationProbe.NinePairBoundary

/-! Export the actual nine-pair seed hidden in the accepted small-jump proof.
The two private arithmetic helpers below are copied verbatim from the accepted
EvenSmallJumpTurn source b4867eb7; their arithmetic is not a new result.
The new seed endpoint needs only three rows and derives r≤8 from the actual
middle coefficient bound. The original First228 boundary then excludes the
whole observed triple, without any explicit upper bound on r. -/
namespace UniformSixRelaxationProbe.EvenSmallJumpSeed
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

/-- Export the SAME preceding physical column and both actual carry pairs.
Only the two source rows require bounds; the third row is a target read. -/
theorem even_small_jump_forces_seed {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c r : Nat)
    (ht : t+2≤T) (hc : c+2<M) (heven : t%2=0)
    (ho0 : origin t+3≤c) (ho1 : origin (t+1)+2≤c)
    (ho2 : origin (t+2)+1≤c)
    (hy0 : Fields.column E t (c-1)=r)
    (hy1 : Fields.column E (t+1) (c-1)=r+10)
    (hy2 : Fields.column E (t+2) (c-1)=2*r+1)
    (hx1 : Fields.column E (t+1) c≤8) :
    NinePairPropagation.Seed E t (c-2) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have hmid := Physical.column_bound E h (t+1) (c-1) ht1
  rw [hy1] at hmid
  have hr : r≤8 := by omega
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega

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
  -- with low inlet1. Both source rows retain the same actual column.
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

  have hvhigh0 := Physical.high_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hvk0.1,hhighy0] at hvhigh0
  have hhighv0 : Fields.high E t (c-2)=0 := by omega
  have hvhigh1 := Physical.high_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hvk1.1,hhighy1] at hvhigh1
  have hhighv1 : Fields.high E (t+1) (c-2)=1 := by omega
  exact ⟨hvk0.1,hvk1.1,hvk0.2,hvk1.2,hhighv0,hhighv1⟩

/-- In the original First228 stream the triple itself is impossible.
There is no fourth observed row and no explicit upper bound on r. -/
theorem first228_no_even_small_jump
    (Q : Nat → List Nat) (h : First228 Q) (t c r : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho0 : origin t+3≤c) (ho1 : origin (t+1)+2≤c)
    (ho2 : origin (t+2)+1≤c)
    (hy0 : SpatialFourRigidity.column Q t (c-1)=r)
    (hy1 : SpatialFourRigidity.column Q (t+1) (c-1)=r+10)
    (hy2 : SpatialFourRigidity.column Q (t+2) (c-1)=2*r+1)
    (hx1 : SpatialFourRigidity.column Q (t+1) c≤8) : False := by
  have hs := even_small_jump_forces_seed (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+2)) t c r
    (Nat.le_refl _) hc heven ho0 ho1 ho2 hy0 hy1 hy2 hx1
  exact NinePairBoundary.first228_no_seed Q h t (c-2) heven
    (by omega) (by omega) hs

#print axioms even_small_jump_forces_seed
#print axioms first228_no_even_small_jump
end UniformSixRelaxationProbe.EvenSmallJumpSeed
