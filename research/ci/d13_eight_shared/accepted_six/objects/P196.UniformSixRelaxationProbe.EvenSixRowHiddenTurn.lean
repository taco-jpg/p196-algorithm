import P196.UniformSixRelaxationProbe.OddExtremalTurn
import P196.UniformSixRelaxationProbe.First228Fields

/-! A six-row actual-column obstruction from the saved Supported-filter cycle.
The same predecessor is retained across all five source rows. The final
contradiction reuses the accepted odd minimum-output turn at coefficient10.
No periodicity or return identity is imposed on that predecessor.
-/
namespace UniformSixRelaxationProbe.EvenSixRowHiddenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The given six-row trace forces the SAME hidden odd trace10,0,0.
The extra origin margin permits the accepted turn theorem one column left. -/
theorem no_even_fifteen_five_eleven_two_four_four {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c)
    (hz0 : Fields.column E t (c-1)=15)
    (hz1 : Fields.column E (t+1) (c-1)=5)
    (hz2 : Fields.column E (t+2) (c-1)=11)
    (hz3 : Fields.column E (t+3) (c-1)=2)
    (hz4 : Fields.column E (t+4) (c-1)=4)
    (hz5 : Fields.column E (t+5) (c-1)=4)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=0)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0) : False := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ht3 : t+3<T := by omega
  have ht4 : t+4<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have ho4 := ho (t+4) (by omega) (by omega)
  have ho5 := ho (t+5) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have h34 : t+3+1=t+4 := by omega
  have h45 : t+4+1=t+5 := by omega
  have h13 : t+1+2=t+3 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega
  have hg3 : growth (t+3)=0 := by unfold growth; omega
  have hg4 : growth (t+4)=1 := by unfold growth; omega

  -- The actual observed coefficients force outgoing high carries1,0,1,0,0.
  have hb0 := Physical.high_bound E h t c ht0
  have hh0s := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hh0s
  have hh0 : Fields.high E t (c-1)=1 := by omega
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hh1s := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hh1s
  have hh1 : Fields.high E (t+1) (c-1)=0 := by omega
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hh2s := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hh2s
  have hh2 : Fields.high E (t+2) (c-1)=1 := by omega
  have hb3 := Physical.high_bound E h (t+3) c ht3
  have hh3s := Physical.high_step E h (t+3) (c-1) ht3
    (by omega) (by omega)
  rw [hi1,hz3] at hh3s
  have hh3 : Fields.high E (t+3) (c-1)=0 := by omega
  have hb4 := Physical.high_bound E h (t+4) c ht4
  have hh4s := Physical.high_step E h (t+4) (c-1) ht4
    (by omega) (by omega)
  rw [hi1,hz4] at hh4s
  have hh4 : Fields.high E (t+4) (c-1)=0 := by omega

  -- All quotients use the actual inlet of the SAME preceding column.
  have hq0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hlow0] at hq0
  have hs0 :
      Fields.column E t (c-2)+Fields.inlet E t (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hq0.symm
  have hq1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hq1
  have hq2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,hlow2] at hq2
  have hs2 :
      Fields.column E (t+2) (c-2)+Fields.inlet E (t+2) (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hq2.symm
  have hq3 := Physical.inlet_step E h (t+3) (c-2) ht3
    (by omega) (by omega)
  rw [hi2,hlow3] at hq3
  have hs3 :
      Fields.column E (t+3) (c-2)+Fields.inlet E (t+3) (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hq3.symm
  have hq4 := Physical.inlet_step E h (t+4) (c-2) ht4
    (by omega) (by omega)
  rw [hi2,hlow4] at hq4
  have hs4 :
      Fields.column E (t+4) (c-2)+Fields.inlet E (t+4) (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hq4.symm

  -- The first even observed step forces hidden value9 and hidden inlet0.
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hlow0,hh0,
    Nat.add_zero,Nat.reduceMod] at hzstep0
  have hv0 : Fields.column E t (c-2)=9 := by omega
  have hk0 : Fields.inlet E t (c-2)=0 := by omega
  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hv0,hk0,Nat.add_zero,Nat.reduceMod] at hvstep0
  have hv1lo : 9≤Fields.column E (t+1) (c-2) := by omega

  -- The second even observed step forces hidden value0 at row t+2.
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hz3,hlow2,hh2,
    Nat.add_zero,Nat.reduceMod] at hzstep2
  have hv2 : Fields.column E (t+2) (c-2)=0 := by omega

  -- The intervening hidden odd equation then forces hidden value10.
  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hh1,Nat.add_zero] at hvstep1
  rw [hv2] at hvstep1
  have hr1 :
      (Fields.column E (t+1) (c-2)+Fields.inlet E (t+1) (c-2))%10=0 := by omega
  have hr1v : Fields.column E (t+1) (c-2)%10=0 := by omega
  have hsum1 := Nat.mod_add_div
    (Fields.column E (t+1) (c-2)+Fields.inlet E (t+1) (c-2)) 10
  rw [hr1,←hq1] at hsum1
  have hv1 : Fields.column E (t+1) (c-2)=10 := by omega
  have _hk1 : Fields.inlet E (t+1) (c-2)=0 := by omega

  -- The last observed even step and preceding hidden odd step force two zeros.
  have hzstep4 := Physical.column_step E h (t+4) (c-1) ht4
    (by omega) (by omega) (by rw [h45]; omega)
  simp only [h45,hg4,hisub,hi2,hz4,hz5,hlow4,hh4,
    Nat.add_zero,Nat.reduceMod] at hzstep4
  have hm4 : Fields.column E (t+4) (c-2)%10 =
      Fields.column E (t+4) (c-2) := Nat.mod_eq_of_lt (by omega)
  rw [hm4] at hzstep4
  have hv4 : Fields.column E (t+4) (c-2)=0 := by omega
  have hvstep3 := Physical.column_step E h (t+3) (c-2) ht3
    (by omega) (by omega) (by rw [h34]; omega)
  simp only [h34,hg3,Nat.sub_zero,hi2,hh3,Nat.add_zero] at hvstep3
  have hm3 : Fields.column E (t+3) (c-2)%10 =
      Fields.column E (t+3) (c-2) := Nat.mod_eq_of_lt (by omega)
  rw [hv4,Nat.mod_eq_of_lt hs3,hm3] at hvstep3
  have hv3 : Fields.column E (t+3) (c-2)=0 := by omega

  -- Reuse the accepted odd10->0 bound at the SAME column, one column left.
  have hturn := OddExtremalTurn.odd_minimal_high_forces_rise
    E h (t+1) (c-1) 10 (by omega) (by omega) (by omega)
    (by
      intro u hu hu2
      have hou := ho u (by omega) (by omega)
      omega)
    (by decide) (by decide)
    (by simpa only [hisub] using hv1)
    (by simpa only [h12,hisub,Nat.sub_self,Nat.mul_zero] using hv2)
  simp only [h13,hisub,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at hturn
  rw [hv3] at hturn
  omega

/-- Direct genuine original-stream form with the same five source inlets. -/
theorem first228_no_even_fifteen_five_eleven_two_four_four
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=15)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=5)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=11)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=2)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=4)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=4)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=0)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0) : False := by
  exact no_even_fifteen_five_eleven_two_four_four (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5
    hlow0 hlow1 hlow2 hlow3 hlow4

#print axioms no_even_fifteen_five_eleven_two_four_four
#print axioms first228_no_even_fifteen_five_eleven_two_four_four
end UniformSixRelaxationProbe.EvenSixRowHiddenTurn
