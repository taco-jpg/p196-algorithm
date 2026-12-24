import P196.UniformCapLeftTailDynamics.FourthTail
import P196.UniformSixRelaxationProbe.OddExtremalTurn
import P196.UniformSixRelaxationProbe.First228Fields

/-! A finite coherent fourth predecessor for the stationary uniform-six
projection. The coefficient and its inward carry are single actual functions
throughout the horizon. The fifth source and its inlet stay actual within
each edge. No hidden temporal period or converse realization is asserted.
The extra source row supplies the terminal coefficient and carry bounds. -/
namespace UniformSixRelaxationProbe.CoherentFourthStream
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N76UniformCapGluing N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- One pair of hidden streams is shared by every edge and every odd guard.
The fifth predecessor remains edge data. No endpoint is identified with
row zero and no hidden period is specified. -/
def CoherentFourthUpTo (T : Nat) (u w z x b : Nat → Nat) : Prop :=
  ∃ v k : Nat → Nat,
    (∀ t, t≤T → v t≤18 ∧ k t≤1 ∧ b t=(v t+k t)/10) ∧
    (∀ t, t<T →
      ∃ n j : Nat, n≤18 ∧ j≤1 ∧ k t=(n+j)/10 ∧
        FourTailStep (decide (t%2=0)) false
          (u t) n (v t) (w t) (z t) (x t) j
          (v (t+1)) (w (t+1)) (z (t+1)) (x (t+1))) ∧
    (∀ t, t+2≤T → t%2=1 →
      (10≤v t → v t≤14 → v (t+1)=2*(v t-10) →
        2*(v t-10)+1≤v (t+2)) ∧
      (4≤v t → v t≤8 → v (t+1)=2*v t+2 →
        v (t+2)≤2*v t+1))

private theorem six_succ (t : Nat) :
    sixValue 0 (t+1) =
      (sixValue 0 t+sixValue 0 t/10)%10+
      (sixValue 0 t+sixValue 0 t/10)%10 := by
  have hc : sixValue 0 ((t+1)%228)=sixValue 0 (t+1) := by
    simp only [sixValue,Nat.add_zero]
    rw [Nat.mod_mod_of_dvd _ (by decide : 6∣228)]
  have hn := six_next228 0 t
  rw [hc] at hn
  exact hn

/-- The existing absolute-coordinate transition, split only by its actual
growth parity. No target crop or origin reset is introduced. -/
private theorem stationary_step {M T : Nat}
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

/-- Exact field-to-FourTailStep adapter. The pre-existing tail relation is
reused as written; all ports come from the same actual physical edge. -/
theorem fields_four_tail_step {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M (T+1)) (t K : Nat)
    (ht : t<T) (hK : K+5<M)
    (ho : origin t+3≤K) (hn : origin (t+1)+3≤K)
    (hu0 : Fields.column E t (K+3)=sixValue 0 t)
    (hu1 : Fields.column E t (K+4)=sixValue 0 t)
    (huN : Fields.column E (t+1) (K+3)=sixValue 0 (t+1)) :
    FourTailStep (decide (t%2=0)) false (sixValue 0 t)
      (Fields.column E t (K-2)) (Fields.column E t (K-1))
      (Fields.column E t K) (Fields.column E t (K+1))
      (Fields.column E t (K+2)) (Fields.inlet E t (K-2))
      (Fields.column E (t+1) (K-1)) (Fields.column E (t+1) K)
      (Fields.column E (t+1) (K+1)) (Fields.column E (t+1) (K+2)) := by
  have ht0 : t<T+1 := by omega
  have ht1 : t+1<T+1 := by omega
  let q := Fields.column E t
  let q' := Fields.column E (t+1)
  let l := Fields.inlet E t
  let r := Fields.high E t
  let u := sixValue 0 t
  have qb (i : Nat) : q i≤18 := Physical.column_bound E h t i ht0
  have qb' (i : Nat) : q' i≤18 := Physical.column_bound E h (t+1) i ht1
  have lb (i : Nat) : l i≤1 := Physical.inlet_bound E h t i ht0
  have i0 : K-2+1=K-1 := by omega
  have i1 : K-1+1=K := by omega
  have i2 : K+1+1=K+2 := by omega
  have i3 : K+2+1=K+3 := by omega
  have i4 : K+3+1=K+4 := by omega
  have s0 : K-1-1=K-2 := by omega
  have s1 : K+1-1=K := by omega
  have s2 : K+2-1=K+1 := by omega
  have s3 : K+3-1=K+2 := by omega
  have hl0 : l (K-1)=(q (K-2)+l (K-2))/10 := by
    simpa only [i0] using Physical.inlet_step E h t (K-2) ht0 (by omega) (by omega)
  dsimp only [q,l] at hl0
  have hl1 : l K=(q (K-1)+(q (K-2)+l (K-2))/10)/10 := by
    simpa only [i1,hl0] using Physical.inlet_step E h t (K-1) ht0 (by omega) (by omega)
  dsimp only [q,l] at hl1
  have hl2 : l (K+1)=(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10 := by
    simpa only [hl1] using Physical.inlet_step E h t K ht0 (by omega) (by omega)
  dsimp only [q,l] at hl2
  have hl3 : l (K+2)=
      (q (K+1)+(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10)/10 := by
    simpa only [i2,hl2] using Physical.inlet_step E h t (K+1) ht0 (by omega) (by omega)
  dsimp only [q,l] at hl3
  have hl4 : l (K+3)=
      (q (K+2)+(q (K+1)+(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10)/10)/10 := by
    simpa only [i3,hl3] using Physical.inlet_step E h t (K+2) ht0 (by omega) (by omega)
  dsimp only [q,l] at hl4
  have hr4 : r (K+4)=u/10 := by
    have hs := Physical.high_step E h t (K+4) ht0 (by omega) (by omega)
    rw [hu1] at hs
    exact hs.trans (six_reset 0 t _ (Physical.high_bound E h t (K+4+1) ht0))
  dsimp only [r,u] at hr4
  have hr3 : r (K+3)=u/10 := by
    have hs := Physical.high_step E h t (K+3) ht0 (by omega) (by omega)
    rw [hu0] at hs
    exact hs.trans (six_reset 0 t _ (Physical.high_bound E h t (K+3+1) ht0))
  dsimp only [r,u] at hr3
  have hr2 : r (K+2)=(q (K+2)+u/10)/10 := by
    simpa only [i3,hr3] using Physical.high_step E h t (K+2) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr2
  have hr1 : r (K+1)=(q (K+1)+(q (K+2)+u/10)/10)/10 := by
    simpa only [i2,hr2] using Physical.high_step E h t (K+1) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr1
  have hr0 : r K=(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10 := by
    simpa only [hr1] using Physical.high_step E h t K ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr0
  have hrM : r (K-1)=
      (q (K-1)+(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10)/10 := by
    simpa only [i1,hr0] using Physical.high_step E h t (K-1) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hrM
  have ev : q' (K-1)=(q (K-1)+(q (K-2)+l (K-2))/10)%10+
      (if t%2=0 then
        (q (K-2)+(q (K-1)+(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10)/10)%10
       else (q (K-1)+(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10)%10) := by
    simpa only [s0,i1,hl0,hrM,hr0] using
      stationary_step E h t (K-1) ht0 (by omega) (by omega) (by omega)
  have ew : q' K=(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)%10+
      (if t%2=0 then
        (q (K-1)+(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10)%10
       else (q K+(q (K+1)+(q (K+2)+u/10)/10)/10)%10) := by
    simpa only [hl1,hr0,hr1] using
      stationary_step E h t K ht0 (by omega) (by omega) (by omega)
  have ez : q' (K+1)=
      (q (K+1)+(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10)%10+
      (if t%2=0 then (q K+(q (K+1)+(q (K+2)+u/10)/10)/10)%10
       else (q (K+1)+(q (K+2)+u/10)/10)%10) := by
    simpa only [s1,i2,hl2,hr1,hr2] using
      stationary_step E h t (K+1) ht0 (by omega) (by omega) (by omega)
  have ex : q' (K+2)=
      (q (K+2)+(q (K+1)+(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10)/10)%10+
      (if t%2=0 then (q (K+1)+(q (K+2)+u/10)/10)%10
       else (q (K+2)+u/10)%10) := by
    simpa only [s2,i3,hl3,hr2,hr3] using
      stationary_step E h t (K+2) ht0 (by omega) (by omega) (by omega)
  have eu : (u+u/10)%10+(u+u/10)%10 =
      (u+(q (K+2)+(q (K+1)+(q K+(q (K-1)+(q (K-2)+l (K-2))/10)/10)/10)/10)/10)%10+
      (if t%2=0 then (q (K+2)+u/10)%10 else (u+u/10)%10) := by
    simpa only [s3,i4,huN,six_succ,hu0,hl4,hr3,hr4] using
      stationary_step E h t (K+3) ht0 (by omega) (by omega) (by omega)
  have hbeta : (q (K-2)+l (K-2))/10≤1 := by
    have h0 := qb (K-2)
    have h1 := lb (K-2)
    omega
  have hk : (q (K-1)+(q (K-2)+l (K-2))/10)/10≤1 := by
    have h0 := qb (K-1)
    omega
  change FourTailStep (decide (t%2=0)) false u
    (q (K-2)) (q (K-1)) (q K) (q (K+1)) (q (K+2)) (l (K-2))
    (q' (K-1)) (q' K) (q' (K+1)) (q' (K+2))
  unfold FourTailStep ThreeTailStep TwoTailStep
  dsimp only
  refine ⟨qb (K-2),lb (K-2),qb' (K-1),
    ⟨qb (K-1),hbeta,qb' K,
      ⟨six_bound 0 t,qb (K+1),qb (K+2),qb K,hk,
        qb' (K+1),qb' (K+2),?_,?_,?_⟩,?_⟩,?_⟩
  · simpa only [decide_eq_true_eq] using eu
  · intro _
    simpa only [decide_eq_true_eq] using ex
  · simpa only [decide_eq_true_eq] using ez
  · simpa only [decide_eq_true_eq] using ew
  · simpa only [decide_eq_true_eq] using ev

/-- One actual finite stream supplies all overlapping witnesses at once.
The law horizon T+1 deliberately includes the final row as a bounded source.
All transition conclusions remain at times strictly below T. -/
theorem fields_coherent_fourth_up_to {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M (T+1)) (K : Nat)
    (hK : K+5<M)
    (ho : ∀ t, t≤T → origin t+3≤K)
    (hu : ∀ t, t≤T →
      Fields.column E t (K+3)=sixValue 0 t ∧
      Fields.column E t (K+4)=sixValue 0 t) :
    CoherentFourthUpTo T (sixValue 0)
      (fun t => Fields.column E t K)
      (fun t => Fields.column E t (K+1))
      (fun t => Fields.column E t (K+2))
      (fun t => Fields.inlet E t K) := by
  refine ⟨(fun t => Fields.column E t (K-1)),
    (fun t => Fields.inlet E t (K-1)),?_,?_,?_⟩
  · intro t ht
    have hm := ho t ht
    refine ⟨Physical.column_bound E h t (K-1) (by omega),
      Physical.inlet_bound E h t (K-1) (by omega),?_⟩
    simpa only [show K-1+1=K by omega] using
      Physical.inlet_step E h t (K-1) (by omega) (by omega) (by omega)
  · intro t ht
    have hm := ho t (by omega)
    refine ⟨Fields.column E t (K-2),Fields.inlet E t (K-2),
      Physical.column_bound E h t (K-2) (by omega),
      Physical.inlet_bound E h t (K-2) (by omega),?_,?_⟩
    · simpa only [show K-2+1=K-1 by omega] using
        Physical.inlet_step E h t (K-2) (by omega) (by omega) (by omega)
    · exact fields_four_tail_step E h t K ht hK hm
        (ho (t+1) (by omega)) (hu t (by omega)).1 (hu t (by omega)).2
        (hu (t+1) (by omega)).1
  · intro t ht hodd
    have hm : ∀ u, t≤u → u≤t+2 → origin u+3≤K := by
      intro u _ hu
      exact ho u (by omega)
    constructor
    · intro hlo hhi he
      exact OddExtremalTurn.odd_minimal_high_forces_rise E h t K
        (Fields.column E t (K-1)) (by omega) (by omega) hodd hm
        hlo hhi rfl he
    · intro hlo hhi he
      exact OddExtremalTurn.odd_maximal_low_forces_fall E h t K
        (Fields.column E t (K-1)) (by omega) (by omega) hodd hm
        hlo hhi rfl he

/-- Original First228 supplies the finite source laws. Uniform-right
realization and all absolute-coordinate margins remain explicit premises;
there is no all-time fixed-column or hidden-period conclusion. -/
theorem first228_coherent_fourth_up_to
    (Q : Nat → List Nat) (h : First228 Q) (T K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ t, t≤T → origin t+3≤K)
    (hu : ∀ t, t≤T →
      Fields.column (edge228 Q) t (K+3)=sixValue 0 t ∧
      Fields.column (edge228 Q) t (K+4)=sixValue 0 t) :
    CoherentFourthUpTo T (sixValue 0)
      (fun t => Fields.column (edge228 Q) t K)
      (fun t => Fields.column (edge228 Q) t (K+1))
      (fun t => Fields.column (edge228 Q) t (K+2))
      (fun t => Fields.inlet (edge228 Q) t K) := by
  exact fields_coherent_fourth_up_to (edge228 Q)
    (First228Fields.first228_column_laws Q h (T+1)) K hK ho hu

#print axioms fields_four_tail_step
#print axioms fields_coherent_fourth_up_to
#print axioms first228_coherent_fourth_up_to
end UniformSixRelaxationProbe.CoherentFourthStream
