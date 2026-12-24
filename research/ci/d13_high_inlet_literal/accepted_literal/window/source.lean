import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A necessary finite projection of one actual four-row predecessor window.
The hidden coefficient and its low inlet are shared across consecutive rows.
The omitted earlier-column digit is bounded by nine; no periodicity or
converse physical realization is asserted. Existing physical laws are reused.
-/
namespace UniformSixRelaxationProbe.SharedPredecessorWindow
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Three finite hidden states support the two observed even updates and the
intervening hidden odd update. The observed middle odd equation is deliberately
not part of this necessary projection. No endpoint identification is imposed. -/
def Supported (a0 a1 a2 a3 l0 l1 l2 h0 h1 h2 : Nat) : Prop :=
  ∃ v0 : Fin 19, ∃ k0 : Fin 2,
  ∃ v1 : Fin 19, ∃ k1 : Fin 2,
  ∃ v2 : Fin 19, ∃ k2 : Fin 2,
    l0 = (v0.val+k0.val)/10 ∧
    l1 = (v1.val+k1.val)/10 ∧
    l2 = (v2.val+k2.val)/10 ∧
    a1 = (a0+l0)%10+(v0.val+h0)%10 ∧
    a3 = (a2+l2)%10+(v2.val+h2)%10 ∧
    (v0.val+k0.val)%10 ≤ v1.val ∧
    v1.val ≤ (v0.val+k0.val)%10+9 ∧
    v2.val = (v1.val+k1.val)%10+(v1.val+h1)%10

/-- Reuse the core bounded-natural existential decision procedure. -/
private def finiteExistsDecidable (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  decidable_of_iff (∃ i : Nat, ∃ hi : i<n, p ⟨i,hi⟩)
    ⟨fun ⟨i,hi,hp⟩ => ⟨⟨i,hi⟩,hp⟩,
      fun ⟨⟨i,hi⟩,hp⟩ => ⟨i,hi,hp⟩⟩

attribute [local instance] finiteExistsDecidable

instance supportedDecidable (a0 a1 a2 a3 l0 l1 l2 h0 h1 h2 : Nat) :
    Decidable (Supported a0 a1 a2 a3 l0 l1 l2 h0 h1 h2) := by
  unfold Supported
  infer_instance

/-- The witnesses are the actual coefficient and low inlet at the same
absolute column c-2, at times t,t+1,t+2. All bounds are source-time bounds;
the last observed row t+3 is permitted to equal T. -/
theorem fields_supported {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c) :
    Supported
      (Fields.column E t (c-1))
      (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1))
      (Fields.column E (t+3) (c-1))
      (Fields.inlet E t (c-1))
      (Fields.inlet E (t+1) (c-1))
      (Fields.inlet E (t+2) (c-1))
      (Fields.high E t (c-1))
      (Fields.high E (t+1) (c-1))
      (Fields.high E (t+2) (c-1)) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have h12 : t+1+1=t+2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have hcol : c-2+1=c-1 := by omega
  have hsub : c-1-1=c-2 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega

  have hv0 := Physical.column_bound E h t (c-2) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hv1 := Physical.column_bound E h (t+1) (c-2) ht1
  have hk1 := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hv2 := Physical.column_bound E h (t+2) (c-2) ht2
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2

  have hl0 := Physical.inlet_step E h t (c-2) ht0 (by omega) (by omega)
  have hl1 := Physical.inlet_step E h (t+1) (c-2) ht1 (by omega) (by omega)
  have hl2 := Physical.inlet_step E h (t+2) (c-2) ht2 (by omega) (by omega)
  rw [hcol] at hl0 hl1 hl2

  have ha01 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  rw [hg0,hsub,hcol] at ha01
  have ha23 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  rw [h23,hg2,hsub,hcol] at ha23

  have hv01 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  rw [hg0] at hv01
  have hd :
      (Fields.column E t (c-2-1)+Fields.high E t (c-2-1+1))%10<10 :=
    Nat.mod_lt _ (by decide)
  have hlo :
      (Fields.column E t (c-2)+Fields.inlet E t (c-2))%10 ≤
        Fields.column E (t+1) (c-2) := by omega
  have hhi :
      Fields.column E (t+1) (c-2) ≤
        (Fields.column E t (c-2)+Fields.inlet E t (c-2))%10+9 := by omega

  have hv12 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  rw [h12,hg1,Nat.sub_zero,hcol] at hv12

  exact ⟨⟨Fields.column E t (c-2),by omega⟩,
    ⟨Fields.inlet E t (c-2),by omega⟩,
    ⟨Fields.column E (t+1) (c-2),by omega⟩,
    ⟨Fields.inlet E (t+1) (c-2),by omega⟩,
    ⟨Fields.column E (t+2) (c-2),by omega⟩,
    ⟨Fields.inlet E (t+2) (c-2),by omega⟩,
    hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩

/-- Genuine First228 supplies all physical laws and the width interface.
The finite support witnesses remain consecutive actual predecessor states. -/
theorem first228_supported
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c) :
    Supported
      (SpatialFourRigidity.column Q t (c-1))
      (SpatialFourRigidity.column Q (t+1) (c-1))
      (SpatialFourRigidity.column Q (t+2) (c-1))
      (SpatialFourRigidity.column Q (t+3) (c-1))
      (Fields.inlet (edge228 Q) t (c-1))
      (Fields.inlet (edge228 Q) (t+1) (c-1))
      (Fields.inlet (edge228 Q) (t+2) (c-1))
      (Fields.high (edge228 Q) t (c-1))
      (Fields.high (edge228 Q) (t+1) (c-1))
      (Fields.high (edge228 Q) (t+2) (c-1)) := by
  exact fields_supported (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c
    (Nat.le_refl _) hc heven ho

#print axioms supportedDecidable
#print axioms fields_supported
#print axioms first228_supported
end UniformSixRelaxationProbe.SharedPredecessorWindow
