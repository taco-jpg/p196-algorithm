import P196.UniformSixRelaxationProbe.EvenSmallJumpTurn

/-! An outer five-row obstruction, consuming the shared-column small-jump law.
Only the preceding column's initial2,12,5 is derived here. Its deeper
physical evolution is reused through EvenSmallJumpTurn, not rederived.
This draft requires its own strict/replay/imported-audit gate after that
dependency has passed. No periodicity or physical cap is assumed. -/
namespace UniformSixRelaxationProbe.EvenFourSixTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem first_hidden_choices (w k a : Nat)
    (hk : k<=1) (ha : a<=1) (hin : a=(w+k)/10)
    (he : 6=(4+a)%10+w%10) :
    (w=2 ∧ a=0) ∨ (w=11 ∧ a=1) := by
  have hm : (4+a)%10=4+a := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  have hs := Nat.mod_add_div (w+k) 10
  rw [← hin] at hs
  have hr : (w+k)%10<10 := Nat.mod_lt _ (by decide)
  have ha_cases : a=0 ∨ a=1 := by omega
  rcases ha_cases with h0 | h1
  · have hwlt : w<10 := by omega
    rw [Nat.mod_eq_of_lt hwlt] at he
    exact Or.inl ⟨by omega,h0⟩
  · have hwlo : 9<=w := by omega
    have hwhi : w<=19 := by omega
    have hwrem : w%10=1 := by omega
    have hsw := Nat.mod_add_div w 10
    rw [hwrem] at hsw
    exact Or.inr ⟨by omega,h1⟩

private theorem middle_hidden_shape (w1 w2 k1 k2 : Nat)
    (hw1 : w1<=12) (hk1 : k1<=1) (hk2 : k2<=1)
    (hin1 : (w1+k1)/10=1)
    (he : w2=(w1+k1)%10+w1%10)
    (hz : 10=(14+(w2+k2)/10)%10+(w2+1)%10) :
    w1=12 ∧ w2=5 := by
  have hs := Nat.mod_add_div (w1+k1) 10
  rw [hin1] at hs
  have hlo : 9<=w1 := by omega
  by_cases h9 : w1=9
  · have hk : k1=1 := by omega
    have hw2 : w2=9 := by simpa only [h9,hk] using he
    have hr : (14+(w2+k2)/10)%10<10 := Nat.mod_lt _ (by decide)
    rw [hw2] at hz hr
    exfalso
    omega
  · have h10 : 10<=w1 := by omega
    have hq : w1/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hsw := Nat.mod_add_div w1 10
    rw [hq] at hsw
    have hlinear : w2+20=2*w1+k1 := by omega
    have hw2b : w2<=5 := by omega
    have hq2 : (w2+k2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm2 : (w2+1)%10=w2+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq2,hm2] at hz
    constructor <;> omega

/-- At an even start, an actual same-column trace4,6,14,10 has
a fifth value at most1. The extra origin margin permits application of
the shared-column small-jump law one physical column farther left. -/
theorem even_four_six_fourteen_ten_forces_one {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+4<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : Fields.column E t (c-1)=4)
    (hz1 : Fields.column E (t+1) (c-1)=6)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=10) :
    Fields.column E (t+4) (c-1)<=1 := by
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
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega
  have hg3 : growth (t+3)=0 := by unfold growth; omega

  -- The observed4 has high carry0 into its preceding column.
  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=0 := by omega
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hhighz0,Nat.add_zero] at hzstep0
  have hchoices := first_hidden_choices
    (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
    (Fields.inlet E t (c-1)) hk0 ha0 hin0 hzstep0

  -- Its even update has one digit at most9; either choice gives w1<=12.
  have hwstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0] at hwstep0
  have hd0 : (Fields.column E t (c-2-1)+
      Fields.high E t (c-2-1+1))%10<10 := Nat.mod_lt _ (by decide)
  have hw1b : Fields.column E (t+1) (c-2)<=12 := by
    rcases hchoices with ⟨h2,_⟩ | ⟨h11,_⟩
    · rw [h2] at hwstep0
      omega
    · rw [h11] at hwstep0
      omega

  -- The odd6->14 step forces its low inlet1 and has high carry0 into w1.
  have ha1 := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hz1,hz2] at hzstep1
  have hlow1 : Fields.inlet E (t+1) (c-1)=1 := by omega
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=0 := by omega
  have hk1 := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hin1
  have hwstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhighz1,Nat.add_zero] at hwstep1

  -- The next even14->10 step has high carry1 into the SAME w2.
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1)=1 := by omega
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2] at hin2
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hz3,hhighz2] at hzstep2
  rw [hin2] at hzstep2
  obtain ⟨hw1,hw2⟩ := middle_hidden_shape
    (Fields.column E (t+1) (c-2)) (Fields.column E (t+2) (c-2))
    (Fields.inlet E (t+1) (c-2)) (Fields.inlet E (t+2) (c-2))
    hw1b hk1 hk2 hin1.symm hwstep1 hzstep2
  have hw0 : Fields.column E t (c-2)=2 := by
    rcases hchoices with ⟨h2,_⟩ | ⟨h11,_⟩
    · exact h2
    · rw [h11,hw1] at hwstep0
      omega

  -- Reuse the generic physical lemma at c-1, r=2.
  -- Its middle right neighbor is precisely the observed6.
  have hw3 : Fields.column E (t+3) (c-2)=5 := by
    have hh := EvenSmallJumpTurn.even_small_jump_forces_repeat E h t (c-1) 2
      (by omega) (by omega) heven
      (by
        intro u hu0 hu1
        have hou := ho u hu0 (by omega)
        omega)
      (by decide)
      (by simpa only [hisub] using hw0)
      (by simpa only [hisub] using hw1)
      (by simpa only [hisub] using hw2)
      (by rw [hz1]; decide)
    simpa only [hisub] using hh

  -- The actual inlet into the observed10 is0; its odd output is at most1.
  have hk3 := Physical.inlet_bound E h (t+3) (c-2) ht3
  have hin3 := Physical.inlet_step E h (t+3) (c-2) ht3
    (by omega) (by omega)
  rw [hi2,hw3] at hin3
  have hlow3 : Fields.inlet E (t+3) (c-1)=0 := by omega
  have hb3 := Physical.high_bound E h (t+3) c ht3
  have hzstep3 := Physical.column_step E h (t+3) (c-1) ht3
    (by omega) (by omega) (by rw [h34]; omega)
  simp only [h34,hg3,Nat.sub_zero,hi1,hz3,hlow3,Nat.add_zero] at hzstep3
  omega

/-- Direct original First228 form at the exact final horizon t+4. -/
theorem first228_even_four_six_fourteen_ten_forces_one
    (Q : Nat -> List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=4)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=6)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=10) :
    SpatialFourRigidity.column Q (t+4) (c-1)<=1 := by
  exact even_four_six_fourteen_ten_forces_one (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+4)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3

/-- The specific abstract witness's five-row trace is not physically realizable
at this same absolute column with the stated original-stream margins. -/
theorem no_even_four_six_fourteen_ten_two
    (Q : Nat -> List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=4)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=6)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=10)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=2) : False := by
  have he := first228_even_four_six_fourteen_ten_forces_one
    Q h t c hc heven ho hz0 hz1 hz2 hz3
  omega

#print axioms even_four_six_fourteen_ten_forces_one
#print axioms first228_even_four_six_fourteen_ten_forces_one
#print axioms no_even_four_six_fourteen_ten_two
end UniformSixRelaxationProbe.EvenFourSixTurn
