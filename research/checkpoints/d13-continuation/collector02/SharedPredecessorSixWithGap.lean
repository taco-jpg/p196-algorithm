import P196.UniformSixRelaxationProbe.SharedPredecessorSix
import P196.UniformSixRelaxationProbe.EvenLargeGapTurn

/-! A necessity-only strengthening of the existing six-row projection.
The SAME five bounded predecessor states satisfy the original body and
the even large-gap guard. The original proof's actual-witness construction
is exposed as a reusable helper; no arbitrary old existential witness is
assumed to satisfy a new physical constraint.

This source depends on EvenLargeGapTurn, whose own acceptance must precede
this target. No table, query, periodic hidden stream, or realization converse
is asserted. The already accepted SharedPredecessorSix source is unchanged. -/
namespace UniformSixRelaxationProbe.SharedPredecessorSixWithGap
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Bounds for the five actual source states. -/
def WitnessBounds (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 : Nat) : Prop :=
  v0<19 ∧ k0<2 ∧ v1<19 ∧ k1<2 ∧ v2<19 ∧ k2<2 ∧
  v3<19 ∧ k3<2 ∧ v4<19 ∧ k4<2

/-- Exactly the original six-row body, before existential packaging.
The two old odd-extremal guards remain unchanged. -/
def WitnessBody
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 : Nat) : Prop :=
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

private def decideAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) :=
  match dp with
  | Decidable.isFalse hp => Decidable.isFalse (fun h => hp h.1)
  | Decidable.isTrue hp =>
    match dq with
    | Decidable.isFalse hq => Decidable.isFalse (fun h => hq h.2)
    | Decidable.isTrue hq => Decidable.isTrue ⟨hp,hq⟩

private def decideImp {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p → q) :=
  match dp with
  | Decidable.isFalse hp => Decidable.isTrue (fun h => False.elim (hp h))
  | Decidable.isTrue hp =>
    match dq with
    | Decidable.isFalse hq => Decidable.isFalse (fun h => hq (h hp))
    | Decidable.isTrue hq => Decidable.isTrue (fun _ => hq)

instance witnessBodyDecidable
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 : Nat) :
    Decidable (WitnessBody a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4) := by
  unfold WitnessBody
  let d0 : Decidable (l0=(v0+k0)/10) := inferInstance
  let d1 : Decidable (l1=(v1+k1)/10) := inferInstance
  let d2 : Decidable (l2=(v2+k2)/10) := inferInstance
  let d3 : Decidable (l3=(v3+k3)/10) := inferInstance
  let d4 : Decidable (l4=(v4+k4)/10) := inferInstance
  let d5 : Decidable (a1=(a0+l0)%10+(v0+h0)%10) := inferInstance
  let d6 : Decidable (a3=(a2+l2)%10+(v2+h2)%10) := inferInstance
  let d7 : Decidable (a5=(a4+l4)%10+(v4+h4)%10) := inferInstance
  let d8 : Decidable ((v0+k0)%10≤v1) := inferInstance
  let d9 : Decidable (v1≤(v0+k0)%10+9) := inferInstance
  let d10 : Decidable (v2=(v1+k1)%10+(v1+h1)%10) := inferInstance
  let d11 : Decidable ((v2+k2)%10≤v3) := inferInstance
  let d12 : Decidable (v3≤(v2+k2)%10+9) := inferInstance
  let d13 : Decidable (v4=(v3+k3)%10+(v3+h3)%10) := inferInstance
  let dr : Decidable (10≤v1 → v1≤14 → v2=2*(v1-10) → 2*(v1-10)+1≤v3) :=
    decideImp inferInstance (decideImp inferInstance (decideImp inferInstance inferInstance))
  let df : Decidable (4≤v1 → v1≤8 → v2=2*v1+2 → v3≤2*v1+1) :=
    decideImp inferInstance (decideImp inferInstance (decideImp inferInstance inferInstance))
  exact decideAnd d0 (decideAnd d1 (decideAnd d2 (decideAnd d3 (decideAnd d4 (decideAnd d5 (decideAnd d6 (decideAnd d7 (decideAnd d8 (decideAnd d9 (decideAnd d10 (decideAnd d11 (decideAnd d12 (decideAnd d13 (decideAnd dr df))))))))))))))

/-- One shared bounded witness, with the old body and the new guard
inside that SAME existential scope. -/
def Supported (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : Prop :=
  ∃ v0 : Nat, v0<19 ∧ ∃ k0 : Nat, k0<2 ∧
  ∃ v1 : Nat, v1<19 ∧ ∃ k1 : Nat, k1<2 ∧
  ∃ v2 : Nat, v2<19 ∧ ∃ k2 : Nat, k2<2 ∧
  ∃ v3 : Nat, v3<19 ∧ ∃ k3 : Nat, k3<2 ∧
  ∃ v4 : Nat, v4<19 ∧ ∃ k4 : Nat, k4<2 ∧
    WitnessBody a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 ∧
    EvenLargeGapTurn.EvenGapGuard v0 v1 v2 v3 k1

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
  exact decideAnd
    (witnessBodyDecidable a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4)
    inferInstance

/-- Erasing only the extra guard recovers the original necessary relation. -/
theorem supported_implies_old
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (hs : Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) :
    SharedPredecessorSix.Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 := by
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    v3,hv3,k3,hk3,v4,hv4,k4,hk4,hbody,_hgap⟩
  exact ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    v3,hv3,k3,hk3,v4,hv4,k4,hk4,hbody⟩

/-- Public actual-witness interface. The proof block up to its final
packaging is copied byte-for-byte from accepted SharedPredecessorSix.
It exposes its previously local construction for later guarded collectors.
All five witnesses remain source rows; the observed final row may equal T. -/
theorem fields_witness_facts {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    WitnessBounds
      (Fields.column E t (c-2))
      (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-2))
      (Fields.column E (t+2) (c-2))
      (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2))
      (Fields.inlet E (t+3) (c-2))
      (Fields.column E (t+4) (c-2))
      (Fields.inlet E (t+4) (c-2)) ∧
    WitnessBody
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
      (Fields.high E (t+4) (c-1))
      (Fields.column E t (c-2))
      (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-2))
      (Fields.column E (t+2) (c-2))
      (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2))
      (Fields.inlet E (t+3) (c-2))
      (Fields.column E (t+4) (c-2))
      (Fields.inlet E (t+4) (c-2)) := by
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
  constructor
  · exact ⟨(bounds 0 (by decide)).1,(bounds 0 (by decide)).2,
      (bounds 1 (by decide)).1,(bounds 1 (by decide)).2,
      (bounds 2 (by decide)).1,(bounds 2 (by decide)).2,
      (bounds 3 (by decide)).1,(bounds 3 (by decide)).2,
      (bounds 4 (by decide)).1,(bounds 4 (by decide)).2⟩
  · exact ⟨low 0 (by decide),low 1 (by decide),low 2 (by decide),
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

/-- The old witness body and new gap guard use exactly the same actual
coefficient/inlet pairs at the fixed coordinate c-2. -/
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
  have hf := fields_witness_facts E h t c ht hc heven ho
  rcases hf with ⟨hb,hbody⟩
  rcases hb with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  have hgap := EvenLargeGapTurn.fields_hidden_gap_guard E h t c ht hc heven ho
  exact ⟨Fields.column E t (c-2),hv0,Fields.inlet E t (c-2),hk0,
    Fields.column E (t+1) (c-2),hv1,Fields.inlet E (t+1) (c-2),hk1,
    Fields.column E (t+2) (c-2),hv2,Fields.inlet E (t+2) (c-2),hk2,
    Fields.column E (t+3) (c-2),hv3,Fields.inlet E (t+3) (c-2),hk3,
    Fields.column E (t+4) (c-2),hv4,Fields.inlet E (t+4) (c-2),hk4,
    hbody,hgap⟩

/-- Original First228 supplies the physical laws and the SAME actual witnesses. -/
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

#print axioms supported_implies_old
#print axioms fields_witness_facts
#print axioms fields_supported
#print axioms first228_supported
end UniformSixRelaxationProbe.SharedPredecessorSixWithGap
