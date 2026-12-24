import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A four-row actual-column obstruction with three zero low inlets.
The same preceding column is retained through both of its updates.
Only source rows t,t+1,t+2 require field bounds; the final row t+3 may
equal the horizon. No periodicity or return condition is imposed on
the preceding column or its deeper inlet. -/
namespace UniformSixRelaxationProbe.EvenZeroInletTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual even-start interval trace cannot retain zero low inlets
in its first three rows. All four values refer to column c-1. -/
theorem no_even_zero_inlet_interval {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha0 : 3≤a) (ha1 : a≤6)
    (hz0 : Fields.column E t (c-1)=a)
    (hz1 : Fields.column E (t+1) (c-1)=a+2)
    (hz2 : Fields.column E (t+2) (c-1)=2*a+5)
    (hz3 : Fields.column E (t+3) (c-1)=2*a-4)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0) : False := by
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

  -- The observed source values force the actual high carries0,0,1.
  have hb0 := Physical.high_bound E h t c ht0
  have hh0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hh0
  have hq0 : (a+Fields.high E t c)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hhigh0 : Fields.high E t (c-1)=0 := hh0.trans hq0

  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hh1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hh1
  have hq1 : (a+2+Fields.high E (t+1) c)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hhigh1 : Fields.high E (t+1) (c-1)=0 := hh1.trans hq1

  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hh2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hh2
  have hq2 : (2*a+5+Fields.high E (t+2) c)/10=1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hhigh2 : Fields.high E (t+2) (c-1)=1 := hh2.trans hq2

  -- The same preceding coefficient and its actual inlet give each quotient.
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hlow0] at hin0
  have hv0sum : Fields.column E t (c-2)+Fields.inlet E t (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hin0.symm
  have hv0mod : Fields.column E t (c-2)%10=Fields.column E t (c-2) :=
    Nat.mod_eq_of_lt (by omega)

  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hin1
  have hv1sum : Fields.column E (t+1) (c-2)+Fields.inlet E (t+1) (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hin1.symm
  have hv1mod : Fields.column E (t+1) (c-2)%10=Fields.column E (t+1) (c-2) :=
    Nat.mod_eq_of_lt (by omega)

  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,hlow2] at hin2
  have hv2sum : Fields.column E (t+2) (c-2)+Fields.inlet E (t+2) (c-2)<10 :=
    Nat.lt_of_div_eq_zero (by decide) hin2.symm
  have hv2lt : Fields.column E (t+2) (c-2)<10 := by omega

  -- The first observed even step forces the preceding value exactly2.
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hlow0,hhigh0,Nat.add_zero] at hzstep0
  have hamod : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [hamod,hv0mod] at hzstep0
  have hv0 : Fields.column E t (c-2)=2 := by omega

  -- Its own even update cannot decrease that value below2.
  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0] at hvstep0
  rw [Nat.mod_eq_of_lt hv0sum,hv0] at hvstep0
  have hv1ge : 2≤Fields.column E (t+1) (c-2) := by omega

  -- The following odd update has neither low wrap nor incoming high carry.
  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhigh1,Nat.add_zero] at hvstep1
  rw [Nat.mod_eq_of_lt hv1sum,hv1mod] at hvstep1
  have hv2ge : 4≤Fields.column E (t+2) (c-2) := by omega

  -- The final observed even step instead forces the SAME value to be0.
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hz3,hlow2,hhigh2,Nat.add_zero] at hzstep2
  have hqa : (2*a+5)/10=1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hsumA := Nat.mod_add_div (2*a+5) 10
  rw [hqa] at hsumA
  have hrem : (Fields.column E (t+2) (c-2)+1)%10=1 := by omega
  have hsumV := Nat.mod_add_div (Fields.column E (t+2) (c-2)+1) 10
  rw [hrem] at hsumV
  have hv2 : Fields.column E (t+2) (c-2)=0 := by omega
  omega

/-- Direct original First228 form. The last target is read at exactly t+3;
only the first three rows supply coefficient and carry bounds. -/
theorem first228_no_even_zero_inlet_interval
    (Q : Nat → List Nat) (h : First228 Q) (t c a : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha0 : 3≤a) (ha1 : a≤6)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=a)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=a+2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=2*a+5)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=2*a-4)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0) : False := by
  exact no_even_zero_inlet_interval (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c a
    (Nat.le_refl _) hc heven ho ha0 ha1 hz0 hz1 hz2 hz3 hlow0 hlow1 hlow2

#print axioms no_even_zero_inlet_interval
#print axioms first228_no_even_zero_inlet_interval
end UniformSixRelaxationProbe.EvenZeroInletTurn
