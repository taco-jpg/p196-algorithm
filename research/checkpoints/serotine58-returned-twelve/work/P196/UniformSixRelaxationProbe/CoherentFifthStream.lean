import P196.UniformSixRelaxationProbe.CoherentFourthStream

/-!
A fifth coefficient stream sharing the same fourth coefficient and carry at
every time.  The sixth coefficient and its inward carry remain edge-local.
This is an abstract stationary-tail predicate, not a physical realization.
-/
namespace UniformSixRelaxationProbe.CoherentFifthStream

open N76UniformLeftTemporal
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N76UniformCapGluing N76UniformLeftTailTemporal
open UniformCapLeftTailTriples SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- High-direction carry entering the fifth coefficient from the four
recorded coefficients closer to the uniform bulk. -/
def highN (u v w z x : Nat) : Nat :=
  (v + (w + (z + (x + u / 10) / 10) / 10) / 10) / 10

/-- One shared fourth/fifth pair over the entire finite horizon.  In
particular, the fourth edge uses exactly the displayed `n t` and `j t`;
neither the fourth state nor its fifth predecessor can be reselected.
Only the sixth predecessor `m` and its inward carry `l` are edge-local. -/
def CoherentFifthUpTo (T : Nat) (u w z x b : Nat → Nat) : Prop :=
  ∃ v k n j : Nat → Nat,
    (∀ t, t ≤ T →
      v t ≤ 18 ∧ k t ≤ 1 ∧ b t = (v t + k t) / 10 ∧
      n t ≤ 18 ∧ j t ≤ 1 ∧ k t = (n t + j t) / 10) ∧
    (∀ t, t < T → ∃ m l : Nat,
      m ≤ 18 ∧ l ≤ 1 ∧ j t = (m + l) / 10 ∧
      FourTailStep (decide (t % 2 = 0)) false
        (u t) (n t) (v t) (w t) (z t) (x t) (j t)
        (v (t + 1)) (w (t + 1)) (z (t + 1)) (x (t + 1)) ∧
      n (t + 1) = (n t + j t) % 10 +
        (if t % 2 = 0 then
          (m + (n t + highN (u t) (v t) (w t) (z t) (x t)) / 10) % 10
        else (n t + highN (u t) (v t) (w t) (z t) (x t)) % 10)) ∧
    (∀ t, t + 2 ≤ T → t % 2 = 1 →
      ((10 ≤ v t → v t ≤ 14 → v (t + 1) = 2 * (v t - 10) →
          2 * (v t - 10) + 1 ≤ v (t + 2)) ∧
       (4 ≤ v t → v t ≤ 8 → v (t + 1) = 2 * v t + 2 →
          v (t + 2) ≤ 2 * v t + 1)) ∧
      ((10 ≤ n t → n t ≤ 14 → n (t + 1) = 2 * (n t - 10) →
          2 * (n t - 10) + 1 ≤ n (t + 2)) ∧
       (4 ≤ n t → n t ≤ 8 → n (t + 1) = 2 * n t + 2 →
          n (t + 2) ≤ 2 * n t + 1)))

/-- Forget the extra coherent fifth evolution while retaining the same
fourth coefficient, inlet, fifth source, and both fourth odd guards. -/
theorem coherent_fifth_implies_fourth {T : Nat} {u w z x b : Nat → Nat}
    (h : CoherentFifthUpTo T u w z x b) :
    CoherentFourthStream.CoherentFourthUpTo T u w z x b := by
  rcases h with ⟨v,k,n,j,hs,he,hg⟩
  refine ⟨v,k,?_,?_,?_⟩
  · intro t ht
    exact ⟨(hs t ht).1,(hs t ht).2.1,(hs t ht).2.2.1⟩
  · intro t ht
    rcases he t ht with ⟨m,l,_hm,_hl,_hj,hfour,_hn⟩
    exact ⟨n t,j t,(hs t (by omega)).2.2.2.1,
      (hs t (by omega)).2.2.2.2.1,(hs t (by omega)).2.2.2.2.2,hfour⟩
  · intro t ht hodd
    exact (hg t ht hodd).1

/-- The fifth update is extracted from the SAME original physical edge.
Its sixth source is the actual column K-3; the nested high carry comes
from the actual adjacent columns and the established uniform reset. -/
theorem fields_fifth_update {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M (T+1)) (t K : Nat)
    (ht : t<T) (hK : K+5<M)
    (ho : origin t+4≤K) (hn : origin (t+1)+4≤K)
    (hu : Fields.column E t (K+3)=sixValue 0 t) :
    Fields.column E (t+1) (K-2) =
      (Fields.column E t (K-2)+Fields.inlet E t (K-2))%10+
      (if t%2=0 then
        (Fields.column E t (K-3)+
          (Fields.column E t (K-2)+
            highN (sixValue 0 t) (Fields.column E t (K-1))
              (Fields.column E t K) (Fields.column E t (K+1))
              (Fields.column E t (K+2)))/10)%10
       else
        (Fields.column E t (K-2)+
          highN (sixValue 0 t) (Fields.column E t (K-1))
            (Fields.column E t K) (Fields.column E t (K+1))
            (Fields.column E t (K+2)))%10) := by
  have ht0 : t<T+1 := by omega
  let q := Fields.column E t
  let r := Fields.high E t
  let u := sixValue 0 t
  have i0 : K-2+1=K-1 := by omega
  have i1 : K-1+1=K := by omega
  have i2 : K+1+1=K+2 := by omega
  have i3 : K+2+1=K+3 := by omega
  have iM : K-2-1=K-3 := by omega
  have iM' : K-3+1=K-2 := by omega
  have hr3 : r (K+3)=u/10 := by
    have hs := Physical.high_step E h t (K+3) ht0 (by omega) (by omega)
    rw [hu] at hs
    exact hs.trans (six_reset 0 t _ (Physical.high_bound E h t (K+3+1) ht0))
  dsimp only [r,u] at hr3
  have hr2 : r (K+2)=(q (K+2)+u/10)/10 := by
    simpa only [i3,hr3] using
      Physical.high_step E h t (K+2) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr2
  have hr1 : r (K+1)=(q (K+1)+(q (K+2)+u/10)/10)/10 := by
    simpa only [i2,hr2] using
      Physical.high_step E h t (K+1) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr1
  have hr0 : r K=(q K+(q (K+1)+(q (K+2)+u/10)/10)/10)/10 := by
    simpa only [hr1] using
      Physical.high_step E h t K ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hr0
  have hrN : r (K-1)=highN u (q (K-1)) (q K) (q (K+1)) (q (K+2)) := by
    simpa only [highN,i1,hr0] using
      Physical.high_step E h t (K-1) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hrN
  have hrM : r (K-2)=
      (q (K-2)+highN u (q (K-1)) (q K) (q (K+1)) (q (K+2)))/10 := by
    simpa only [i0,hrN] using
      Physical.high_step E h t (K-2) ht0 (by omega) (by omega)
  dsimp only [q,r,u] at hrM
  have step := Physical.column_step E h t (K-2) ht0
    (by omega) (by omega) (by omega)
  by_cases he : t%2=0
  · have hg : growth t=1 := by unfold growth; omega
    simpa only [hg,iM,iM',hrM,if_pos he] using step
  · have hg : growth t=0 := by unfold growth; omega
    simpa only [hg,Nat.sub_zero,i0,hrN,if_neg he] using step

/-- Necessary physical fifth coherence. All six source columns, all
inlets, and all target columns come from one Fields.Laws witness.
The additional origin margin protects K-3 throughout the finite horizon;
no left boundary, high carry, or temporal endpoint is replaced. -/
theorem fields_coherent_fifth_up_to {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M (T+1)) (K : Nat)
    (hK : K+5<M)
    (ho : ∀ t, t≤T → origin t+4≤K)
    (hu : ∀ t, t≤T →
      Fields.column E t (K+3)=sixValue 0 t ∧
      Fields.column E t (K+4)=sixValue 0 t) :
    CoherentFifthUpTo T (sixValue 0)
      (fun t => Fields.column E t K)
      (fun t => Fields.column E t (K+1))
      (fun t => Fields.column E t (K+2))
      (fun t => Fields.inlet E t K) := by
  refine ⟨(fun t => Fields.column E t (K-1)),
    (fun t => Fields.inlet E t (K-1)),
    (fun t => Fields.column E t (K-2)),
    (fun t => Fields.inlet E t (K-2)),?_,?_,?_⟩
  · intro t ht
    have hm := ho t ht
    refine ⟨Physical.column_bound E h t (K-1) (by omega),
      Physical.inlet_bound E h t (K-1) (by omega),?_,
      Physical.column_bound E h t (K-2) (by omega),
      Physical.inlet_bound E h t (K-2) (by omega),?_⟩
    · simpa only [show K-1+1=K by omega] using
        Physical.inlet_step E h t (K-1) (by omega) (by omega) (by omega)
    · simpa only [show K-2+1=K-1 by omega] using
        Physical.inlet_step E h t (K-2) (by omega) (by omega) (by omega)
  · intro t ht
    have hm := ho t (by omega)
    have hm' := ho (t+1) (by omega)
    refine ⟨Fields.column E t (K-3),Fields.inlet E t (K-3),
      Physical.column_bound E h t (K-3) (by omega),
      Physical.inlet_bound E h t (K-3) (by omega),?_,?_,?_⟩
    · simpa only [show K-3+1=K-2 by omega] using
        Physical.inlet_step E h t (K-3) (by omega) (by omega) (by omega)
    · exact CoherentFourthStream.fields_four_tail_step E h t K ht hK
        (by omega) (by omega) (hu t (by omega)).1 (hu t (by omega)).2
        (hu (t+1) (by omega)).1
    · exact fields_fifth_update E h t K ht hK hm hm' (hu t (by omega)).1
  · intro t ht hodd
    have hm : ∀ a, t≤a → a≤t+2 → origin a+3≤K := by
      intro a _ ha
      have hb := ho a (by omega)
      omega
    have hn : ∀ a, t≤a → a≤t+2 → origin a+3≤K-1 := by
      intro a _ ha
      have hb := ho a (by omega)
      omega
    have hK4 : 4≤K := by have hb := ho t (by omega); omega
    have idx : K-1-1=K-2 := by omega
    constructor
    · constructor
      · intro hlo hhi he
        exact OddExtremalTurn.odd_minimal_high_forces_rise E h t K
          (Fields.column E t (K-1)) (by omega) (by omega) hodd hm
          hlo hhi rfl he
      · intro hlo hhi he
        exact OddExtremalTurn.odd_maximal_low_forces_fall E h t K
          (Fields.column E t (K-1)) (by omega) (by omega) hodd hm
          hlo hhi rfl he
    · constructor
      · intro hlo hhi he
        have hh := OddExtremalTurn.odd_minimal_high_forces_rise E h t (K-1)
          (Fields.column E t (K-2)) (by omega) (by omega) hodd hn
          hlo hhi (by simp only [idx]) (by simpa only [idx] using he)
        simpa only [idx] using hh
      · intro hlo hhi he
        have hh := OddExtremalTurn.odd_maximal_low_forces_fall E h t (K-1)
          (Fields.column E t (K-2)) (by omega) (by omega) hodd hn
          hlo hhi (by simp only [idx]) (by simpa only [idx] using he)
        simpa only [idx] using hh

#print axioms coherent_fifth_implies_fourth
#print axioms fields_fifth_update
#print axioms fields_coherent_fifth_up_to

end UniformSixRelaxationProbe.CoherentFifthStream
