import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A general physical envelope from three successive zero low inlets.
This extends the hidden-column argument of the EvenZeroInletTurn draft.
It reuses accepted physical transitions, without importing that draft.
Every hidden value belongs to the same preceding actual column. -/
namespace UniformSixRelaxationProbe.EvenZeroInletEnvelope
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Two successive updates of the same hidden column bound the observed jump.
Only rows t,t+1,t+2 supply bounds; no fourth value is needed here. -/
theorem hidden_growth {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a b : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+2 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8)
    (hz0 : Fields.column E t (c-1)=a)
    (hz1 : Fields.column E (t+1) (c-1)=b)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0) :
    a≤b ∧ b≤a+4 ∧
    2*(b-a)≤Fields.column E (t+2) (c-2) ∧
    Fields.column E (t+2) (c-2)<10 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega

  have hb0 := Physical.high_bound E h t c ht0
  have hh0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hh0
  have hhigh0 : Fields.high E t (c-1)=0 := by omega

  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hh1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hh1
  have hhigh1 : Fields.high E (t+1) (c-1)=0 := by omega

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

  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hlow0,hhigh0,Nat.add_zero] at hzstep0
  have hamod : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [hamod,hv0mod] at hzstep0

  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0] at hvstep0
  rw [Nat.mod_eq_of_lt hv0sum] at hvstep0
  have hv1ge : Fields.column E t (c-2)≤Fields.column E (t+1) (c-2) := by omega

  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhigh1,Nat.add_zero] at hvstep1
  rw [Nat.mod_eq_of_lt hv1sum,hv1mod] at hvstep1
  have hv2ge : 2*Fields.column E t (c-2)≤Fields.column E (t+2) (c-2) := by omega
  refine ⟨?_,?_,?_,hv2lt⟩ <;> omega

/-- A high third value has either the exact wrap output or the stated lower
envelope. The same hidden coefficient controls both alternatives. -/
theorem even_zero_inlet_envelope {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a b y : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8) (hy : 10≤y)
    (hz0 : Fields.column E t (c-1)=a)
    (hz1 : Fields.column E (t+1) (c-1)=b)
    (hz2 : Fields.column E (t+2) (c-1)=y)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0) :
    a≤b ∧ b≤a+4 ∧
    (Fields.column E (t+3) (c-1)=y-10 ∨
      y-9+2*(b-a)≤Fields.column E (t+3) (c-1)) := by
  have hs := hidden_growth E h t c a b ht hc heven
    (fun u hu hu2 => ho u hu (by omega)) ha hb hz0 hz1 hlow0 hlow1 hlow2
  refine ⟨hs.1,hs.2.1,?_⟩
  have ht2 : t+2<T := by omega
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hisub : c-1-1=c-2 := by omega
  have hi2 : c-2+1=c-1 := by omega
  have h23 : t+2+1=t+3 := by omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega

  have hyb := Physical.column_bound E h (t+2) (c-1) ht2
  rw [hz2] at hyb
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hh2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hh2
  have hhigh2 : Fields.high E (t+2) (c-1)=1 := by omega
  have hyq : y/10=1 := by omega
  have hymod := Nat.mod_add_div y 10
  rw [hyq] at hymod
  have hyrem : y%10=y-10 := by omega

  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hlow2,hhigh2,Nat.add_zero] at hzstep2
  rw [hyrem] at hzstep2
  by_cases hw : Fields.column E (t+2) (c-2)=9
  · left
    simpa only [hw,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hzstep2
  · right
    have hvlt : Fields.column E (t+2) (c-2)+1<10 := by omega
    rw [Nat.mod_eq_of_lt hvlt] at hzstep2
    have hvge := hs.2.2.1
    omega

/-- The general envelope holds directly in every original First228 stream. -/
theorem first228_even_zero_inlet_envelope
    (Q : Nat → List Nat) (h : First228 Q) (t c a b y : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8) (hy : 10≤y)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=a)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=b)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=y)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0) :
    a≤b ∧ b≤a+4 ∧
    (SpatialFourRigidity.column Q (t+3) (c-1)=y-10 ∨
      y-9+2*(b-a)≤SpatialFourRigidity.column Q (t+3) (c-1)) := by
  exact even_zero_inlet_envelope (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c a b y
    (Nat.le_refl _) hc heven ho ha hb hy hz0 hz1 hz2 hlow0 hlow1 hlow2

#print axioms hidden_growth
#print axioms even_zero_inlet_envelope
#print axioms first228_even_zero_inlet_envelope
end UniformSixRelaxationProbe.EvenZeroInletEnvelope
