import P196.UniformSixRelaxationProbe.OddExtremalTurn
import P196.UniformSixRelaxationProbe.First228Fields

/-! Six observed rows with one shared predecessor across the entire window.
The finite witnesses retain all five source quotients and both hidden odd
updates. The existing odd-extremal theorem is applied one column earlier.
No periodic hidden trajectory or converse realization is imposed. -/
namespace UniformSixRelaxationProbe.SharedPredecessorSix
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- A finite necessary projection, using the core bounded-natural decider.
The middle hidden triple obeys the previously verified odd bounds. -/
def Supported (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : Prop :=
  ∃ v0 : Nat, v0<19 ∧ ∃ k0 : Nat, k0<2 ∧
  ∃ v1 : Nat, v1<19 ∧ ∃ k1 : Nat, k1<2 ∧
  ∃ v2 : Nat, v2<19 ∧ ∃ k2 : Nat, k2<2 ∧
  ∃ v3 : Nat, v3<19 ∧ ∃ k3 : Nat, k3<2 ∧
  ∃ v4 : Nat, v4<19 ∧ ∃ k4 : Nat, k4<2 ∧
    l0=(v0+k0)/10 ∧ l1=(v1+k1)/10 ∧
    l2=(v2+k2)/10 ∧ l3=(v3+k3)/10 ∧ l4=(v4+k4)/10 ∧
    a1=(a0+l0)%10+(v0+h0)%10 ∧
    a3=(a2+l2)%10+(v2+h2)%10 ∧
    a5=(a4+l4)%10+(v4+h4)%10 ∧
    (v0+k0)%10≤v1 ∧ v1≤(v0+k0)%10+9 ∧
    v2=(v1+k1)%10+(v1+h1)%10 ∧
    (v2+k2)%10≤v3 ∧ v3≤(v2+k2)%10+9 ∧
    v4=(v3+k3)%10+(v3+h3)%10 ∧
    (10≤v1 → v1≤14 → v2=2*(v1-10) → 2*(v1-10)+1≤v3) ∧
    (4≤v1 → v1≤8 → v2=2*v1+2 → v3≤2*v1+1)

instance supportedDecidable
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) :
    Decidable (Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) := by
  unfold Supported
  refine @Nat.decidableExistsLT _ (fun v0 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k0 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v1 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k1 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v2 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k2 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v3 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k3 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v4 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k4 => ?_) 2
  infer_instance

/-- The five witnesses are actual source states at c-2.
The extra origin margin permits the imported bound one column earlier.
The final observed row t+5 may equal T; all witnesses are source rows. -/
theorem fields_supported {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    Supported
      (Fields.column E t (c-1))
      (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1))
      (Fields.column E (t+3) (c-1))
      (Fields.column E (t+4) (c-1))
      (Fields.column E (t+5) (c-1))
      (Fields.inlet E t (c-1))
      (Fields.inlet E (t+1) (c-1))
      (Fields.inlet E (t+2) (c-1))
      (Fields.inlet E (t+3) (c-1))
      (Fields.inlet E (t+4) (c-1))
      (Fields.high E t (c-1))
      (Fields.high E (t+1) (c-1))
      (Fields.high E (t+2) (c-1))
      (Fields.high E (t+3) (c-1))
      (Fields.high E (t+4) (c-1)) := by
  have ho0 := ho t (by omega) (by omega)
  have hcol : c-2+1=c-1 := by omega
  have hsub : c-1-1=c-2 := by omega
  have bounds (i : Nat) (hi : i≤4) :
      Fields.column E (t+i) (c-2)<19 ∧ Fields.inlet E (t+i) (c-2)<2 := by
    have hv := Physical.column_bound E h (t+i) (c-2) (by omega)
    have hk := Physical.inlet_bound E h (t+i) (c-2) (by omega)
    omega
  have low (i : Nat) (hi : i≤4) :
      Fields.inlet E (t+i) (c-1)=
        (Fields.column E (t+i) (c-2)+Fields.inlet E (t+i) (c-2))/10 := by
    have hh := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-2)
      (by omega) (by omega) (by omega)
    simpa only [hcol] using hs
  have observed (i : Nat) (hi : i≤4) (hp : i%2=0) :
      Fields.column E (t+i+1) (c-1)=
        (Fields.column E (t+i) (c-1)+Fields.inlet E (t+i) (c-1))%10+
        (Fields.column E (t+i) (c-2)+Fields.high E (t+i) (c-1))%10 := by
    have hs0 := ho (t+i) (by omega) (by omega)
    have hs1 := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [hg,hsub,hcol] using hs
  have hidden_even (i : Nat) (hi : i≤2) (hp : i%2=0) :
      (Fields.column E (t+i) (c-2)+Fields.inlet E (t+i) (c-2))%10≤
        Fields.column E (t+i+1) (c-2) ∧
      Fields.column E (t+i+1) (c-2)≤
        (Fields.column E (t+i) (c-2)+Fields.inlet E (t+i) (c-2))%10+9 := by
    have hs0 := ho (t+i) (by omega) (by omega)
    have hs1 := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-2)
      (by omega) (by omega) (by omega) (by omega)
    rw [hg] at hs
    have hd :
        (Fields.column E (t+i) (c-2-1)+
          Fields.high E (t+i) (c-2-1+1))%10<10 :=
      Nat.mod_lt _ (by decide)
    omega
  have hidden_odd (i : Nat) (hi : i≤3) (hp : i%2=1) :
      Fields.column E (t+i+1) (c-2)=
        (Fields.column E (t+i) (c-2)+Fields.inlet E (t+i) (c-2))%10+
        (Fields.column E (t+i) (c-2)+Fields.high E (t+i) (c-1))%10 := by
    have hs0 := ho (t+i) (by omega) (by omega)
    have hs1 := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-2)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [hg,Nat.sub_zero,hcol] using hs
  have hodd : (t+1)%2=1 := by omega
  have hmargin : ∀ u, t+1≤u → u≤t+1+2 → origin u+3≤c-1 := by
    intro u hu0 hu1
    have h0 := ho u (by omega) (by omega)
    omega
  have rise :
      10≤Fields.column E (t+1) (c-2) →
      Fields.column E (t+1) (c-2)≤14 →
      Fields.column E (t+2) (c-2)=2*(Fields.column E (t+1) (c-2)-10) →
      2*(Fields.column E (t+1) (c-2)-10)+1≤Fields.column E (t+3) (c-2) := by
    intro hlo hhi he
    have hz := OddExtremalTurn.odd_minimal_high_forces_rise E h
      (t+1) (c-1) (Fields.column E (t+1) (c-2))
      (by omega) (by omega) hodd hmargin hlo hhi
      (by simp only [hsub])
      (by simpa only [hsub,show t+1+1=t+2 by omega] using he)
    simpa only [hsub,show t+1+2=t+3 by omega] using hz
  have fall :
      4≤Fields.column E (t+1) (c-2) →
      Fields.column E (t+1) (c-2)≤8 →
      Fields.column E (t+2) (c-2)=2*Fields.column E (t+1) (c-2)+2 →
      Fields.column E (t+3) (c-2)≤2*Fields.column E (t+1) (c-2)+1 := by
    intro hlo hhi he
    have hz := OddExtremalTurn.odd_maximal_low_forces_fall E h
      (t+1) (c-1) (Fields.column E (t+1) (c-2))
      (by omega) (by omega) hodd hmargin hlo hhi
      (by simp only [hsub])
      (by simpa only [hsub,show t+1+1=t+2 by omega] using he)
    simpa only [hsub,show t+1+2=t+3 by omega] using hz
  exact ⟨Fields.column E t (c-2),(bounds 0 (by decide)).1,Fields.inlet E t (c-2),(bounds 0 (by decide)).2,
    Fields.column E (t+1) (c-2),(bounds 1 (by decide)).1,Fields.inlet E (t+1) (c-2),(bounds 1 (by decide)).2,
    Fields.column E (t+2) (c-2),(bounds 2 (by decide)).1,Fields.inlet E (t+2) (c-2),(bounds 2 (by decide)).2,
    Fields.column E (t+3) (c-2),(bounds 3 (by decide)).1,Fields.inlet E (t+3) (c-2),(bounds 3 (by decide)).2,
    Fields.column E (t+4) (c-2),(bounds 4 (by decide)).1,Fields.inlet E (t+4) (c-2),(bounds 4 (by decide)).2,
    low 0 (by decide),low 1 (by decide),low 2 (by decide),
    low 3 (by decide),low 4 (by decide),
    observed 0 (by decide) (by decide),
    observed 2 (by decide) (by decide),
    observed 4 (by decide) (by decide),
    (hidden_even 0 (by decide) (by decide)).1,
    (hidden_even 0 (by decide) (by decide)).2,
    hidden_odd 1 (by decide) (by decide),
    (hidden_even 2 (by decide) (by decide)).1,
    (hidden_even 2 (by decide) (by decide)).2,
    hidden_odd 3 (by decide) (by decide),rise,fall⟩

/-- Genuine First228 supplies all physical laws and actual source witnesses. -/
theorem first228_supported
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    Supported
      (SpatialFourRigidity.column Q t (c-1))
      (SpatialFourRigidity.column Q (t+1) (c-1))
      (SpatialFourRigidity.column Q (t+2) (c-1))
      (SpatialFourRigidity.column Q (t+3) (c-1))
      (SpatialFourRigidity.column Q (t+4) (c-1))
      (SpatialFourRigidity.column Q (t+5) (c-1))
      (Fields.inlet (edge228 Q) t (c-1))
      (Fields.inlet (edge228 Q) (t+1) (c-1))
      (Fields.inlet (edge228 Q) (t+2) (c-1))
      (Fields.inlet (edge228 Q) (t+3) (c-1))
      (Fields.inlet (edge228 Q) (t+4) (c-1))
      (Fields.high (edge228 Q) t (c-1))
      (Fields.high (edge228 Q) (t+1) (c-1))
      (Fields.high (edge228 Q) (t+2) (c-1))
      (Fields.high (edge228 Q) (t+3) (c-1))
      (Fields.high (edge228 Q) (t+4) (c-1)) := by
  exact fields_supported (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho

#print axioms supportedDecidable
#print axioms fields_supported
#print axioms first228_supported
end UniformSixRelaxationProbe.SharedPredecessorSix
