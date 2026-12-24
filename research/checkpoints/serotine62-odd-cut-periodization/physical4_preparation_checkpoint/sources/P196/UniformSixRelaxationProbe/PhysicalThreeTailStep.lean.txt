import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformCapLeftTailDynamics.TripleCountermodel
import P196.UniformCapGluing.SixChecker

/-!
One original physical edge supplies the original ThreeTailStep with its
same source fourth coefficient and inward inlet. Absolute time and an
arbitrary six-clock rotation are retained. Only source laws at t<T are
used; the three target bounds are derived from the transition equations.
Source only: uncompiled. No current native gate or controller is changed.
-/
namespace UniformSixRelaxationProbe.PhysicalThreeTailStep

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformCapLeftTailTriples (ThreeTailStep)
open N76UniformLeftTailTemporal (TwoTailStep)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Transport the accepted modulo228 clock equation to its absolute successor.
Only the six-value clock is reduced modulo228; the physical stream is not. -/
private theorem absolute_six_successor (rotation t : Nat) :
    sixValue rotation (t+1) =
      (sixValue rotation t+sixValue rotation t/10)%10+
      (sixValue rotation t+sixValue rotation t/10)%10 := by
  have hindex : (((t+1)%228)+rotation)%6 = ((t+1)+rotation)%6 := by
    rw [Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 228),← Nat.add_mod]
  have hclock : sixValue rotation ((t+1)%228) = sixValue rotation (t+1) := by
    simp only [sixValue,hindex]
  have hs := six_next228 rotation t
  rw [hclock] at hs
  simpa only [sixDigit,sixCarry] using hs

/-- Split the public absolute-column transition by its actual growth parity. -/
private theorem column_update_by_parity {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t<T) (hc : c<M) (ho : origin t+1≤c)
    (hn : origin (t+1)≤c) :
    Fields.column E (t+1) c =
      (Fields.column E t c+Fields.inlet E t c)%10+
      (if t%2=0 then
        (Fields.column E t (c-1)+Fields.high E t c)%10
       else (Fields.column E t c+Fields.high E t (c+1))%10) := by
  have hs := Physical.column_step E h t c ht hc ho hn
  by_cases he : t%2=0
  · have hg : growth t=1 := by unfold growth; omega
    have hi : c-1+1=c := by omega
    simpa only [hg,hi,if_pos he] using hs
  · have hg : growth t=0 := by unfold growth; omega
    simpa only [hg,Nat.sub_zero,if_neg he] using hs

/-- Original ThreeTailStep from one physical edge, including a terminal
target at time T. All source coefficients and the inlet are the actual
ones at the same absolute t; no next-source laws or hidden targets occur. -/
theorem fields_three_tail_step {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M)
    (ho : origin t+1≤K) (hn : origin (t+1)≤K)
    (hu0 : Fields.column E t (K+3)=sixValue rotation t)
    (hu1 : Fields.column E t (K+4)=sixValue rotation t)
    (huN : Fields.column E (t+1) (K+3)=sixValue rotation (t+1)) :
    ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      (Fields.column E t (K-1))
      (Fields.column E t K) (Fields.column E t (K+1))
      (Fields.column E t (K+2)) (Fields.inlet E t (K-1))
      (Fields.column E (t+1) K)
      (Fields.column E (t+1) (K+1)) (Fields.column E (t+1) (K+2)) := by
  let q := Fields.column E t
  let q' := Fields.column E (t+1)
  let l := Fields.inlet E t
  let r := Fields.high E t
  let u := sixValue rotation t
  have qb (i : Nat) : q i≤18 := Physical.column_bound E h t i ht
  have lb (i : Nat) : l i≤1 := Physical.inlet_bound E h t i ht

  -- The target row need not be a bounded source in Fields.Laws.
  have target_bound (c : Nat) (hc : c<M)
      (hco : origin t+1≤c) (hcn : origin (t+1)≤c) : q' c≤18 := by
    have he := Physical.column_step E h t c ht hc hco hcn
    change q' c = (q c+l c)%10+
      (q (c-growth t)+r (c-growth t+1))%10 at he
    have hlo : (q c+l c)%10<10 := Nat.mod_lt _ (by decide)
    have hhi : (q (c-growth t)+r (c-growth t+1))%10<10 :=
      Nat.mod_lt _ (by decide)
    omega
  have hwb : q' K≤18 := target_bound K (by omega) ho hn
  have hzb : q' (K+1)≤18 := target_bound (K+1) (by omega) (by omega) (by omega)
  have hxb : q' (K+2)≤18 := target_bound (K+2) (by omega) (by omega) (by omega)

  have i1 : K-1+1=K := by omega
  have i2 : K+1+1=K+2 := by omega
  have i3 : K+2+1=K+3 := by omega
  have i4 : K+3+1=K+4 := by omega
  have s1 : K+1-1=K := by omega
  have s2 : K+2-1=K+1 := by omega
  have s3 : K+3-1=K+2 := by omega

  have hl1 : l K=(q (K-1)+l (K-1))/10 := by
    simpa only [i1] using Physical.inlet_step E h t (K-1) ht (by omega) (by omega)
  dsimp only [q,l] at hl1
  have hl2 : l (K+1)=(q K+(q (K-1)+l (K-1))/10)/10 := by
    simpa only [hl1] using Physical.inlet_step E h t K ht (by omega) (by omega)
  dsimp only [q,l] at hl2
  have hl3 : l (K+2)=
      (q (K+1)+(q K+(q (K-1)+l (K-1))/10)/10)/10 := by
    simpa only [i2,hl2] using Physical.inlet_step E h t (K+1) ht (by omega) (by omega)
  dsimp only [q,l] at hl3
  have hl4 : l (K+3)=
      (q (K+2)+(q (K+1)+(q K+(q (K-1)+l (K-1))/10)/10)/10)/10 := by
    simpa only [i3,hl3] using Physical.inlet_step E h t (K+2) ht (by omega) (by omega)
  dsimp only [q,l] at hl4

  have hr4 : r (K+4)=u/10 := by
    have hs := Physical.high_step E h t (K+4) ht (by omega) (by omega)
    rw [hu1] at hs
    exact hs.trans (six_reset rotation t _ (Physical.high_bound E h t (K+4+1) ht))
  dsimp only [r,u] at hr4
  have hr3 : r (K+3)=u/10 := by
    have hs := Physical.high_step E h t (K+3) ht (by omega) (by omega)
    rw [hu0] at hs
    exact hs.trans (six_reset rotation t _ (Physical.high_bound E h t (K+3+1) ht))
  dsimp only [r,u] at hr3
  have hr2 : r (K+2)=(q (K+2)+u/10)/10 := by
    simpa only [i3,hr3] using Physical.high_step E h t (K+2) ht (by omega) (by omega)
  dsimp only [q,r,u] at hr2
  have hr1 : r (K+1)=(q (K+1)+(q (K+2)+u/10)/10)/10 := by
    simpa only [i2,hr2] using Physical.high_step E h t (K+1) ht (by omega) (by omega)
  dsimp only [q,r,u] at hr1
  have hr0 : r K=(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10 := by
    simpa only [hr1] using Physical.high_step E h t K ht (by omega) (by omega)
  dsimp only [q,r,u] at hr0

  have ew : q' K=(q K+(q (K-1)+l (K-1))/10)%10+
      (if t%2=0 then
        (q (K-1)+(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10)%10
       else (q K+(q (K+1)+(q (K+2)+u/10)/10)/10)%10) := by
    simpa only [hl1,hr0,hr1] using
      column_update_by_parity E h t K ht (by omega) ho hn
  have ez : q' (K+1)=
      (q (K+1)+(q K+(q (K-1)+l (K-1))/10)/10)%10+
      (if t%2=0 then (q K+(q (K+1)+(q (K+2)+u/10)/10)/10)%10
       else (q (K+1)+(q (K+2)+u/10)/10)%10) := by
    simpa only [s1,i2,hl2,hr1,hr2] using
      column_update_by_parity E h t (K+1) ht (by omega) (by omega) (by omega)
  have ex : q' (K+2)=
      (q (K+2)+(q (K+1)+(q K+(q (K-1)+l (K-1))/10)/10)/10)%10+
      (if t%2=0 then (q (K+1)+(q (K+2)+u/10)/10)%10
       else (q (K+2)+u/10)%10) := by
    simpa only [s2,i3,hl3,hr2,hr3] using
      column_update_by_parity E h t (K+2) ht (by omega) (by omega) (by omega)
  have eu : (u+u/10)%10+(u+u/10)%10 =
      (u+(q (K+2)+(q (K+1)+(q K+(q (K-1)+l (K-1))/10)/10)/10)/10)%10+
      (if t%2=0 then (q (K+2)+u/10)%10 else (u+u/10)%10) := by
    simpa only [s3,i4,huN,absolute_six_successor,hu0,hl4,hr3,hr4] using
      column_update_by_parity E h t (K+3) ht (by omega) (by omega) (by omega)
  have hk : (q (K-1)+l (K-1))/10≤1 := by
    have hv := qb (K-1)
    have hi := lb (K-1)
    omega

  change ThreeTailStep (decide (t%2=0)) false u
    (q (K-1)) (q K) (q (K+1)) (q (K+2)) (l (K-1))
    (q' K) (q' (K+1)) (q' (K+2))
  unfold ThreeTailStep TwoTailStep
  dsimp only
  refine ⟨qb (K-1),lb (K-1),hwb,
    ⟨six_bound rotation t,qb (K+1),qb (K+2),qb K,hk,hzb,hxb,?_,?_,?_⟩,?_⟩
  · simpa only [decide_eq_true_eq] using eu
  · intro _
    simpa only [decide_eq_true_eq] using ex
  · simpa only [decide_eq_true_eq] using ez
  · simpa only [decide_eq_true_eq] using ew

#print axioms fields_three_tail_step

end UniformSixRelaxationProbe.PhysicalThreeTailStep
