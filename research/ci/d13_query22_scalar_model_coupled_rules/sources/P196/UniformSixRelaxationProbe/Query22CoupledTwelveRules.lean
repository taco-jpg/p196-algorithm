import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Two accepted twelve-row stencils on the SAME A/L/H arrays, at depth
offsets0 and2. This includes the three observed columns without separating
their hidden carries. All arithmetic laws below are direct shifted uses of
the established Rules. No cyclic closure or physical existence is asserted. -/
namespace UniformSixRelaxationProbe.Query22CoupledTwelveRules
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  base : EvenSeventeenTwelveLowOneTurn.Rules A L H
  shifted : EvenSeventeenTwelveLowOneTurn.Rules
    (fun i d => A i (d+2))
    (fun i d => L i (d+2))
    (fun i d => H i (d+2))

theorem Rules.bounds {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤10) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 :=
  r.base.bounds i hi d

theorem Rules.low {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤10) (d : Nat) (hd : 1≤d) (hd7 : d≤7) :
    L i d=(A i (d+1)+L i (d+1))/10 := by
  by_cases hsmall : d≤5
  · exact r.base.low i hi d hd hsmall
  · have h0 : d-2+2=d := by omega
    have h1 : d-2+1+2=d+1 := by omega
    simpa only [h0,h1] using
      r.shifted.low i hi (d-2) (by omega) (by omega)

theorem Rules.high {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤10) (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    H i d=(A i d+H i (d-1))/10 := by
  by_cases hsmall : d≤6
  · exact r.base.high i hi d hd hsmall
  · have h0 : d-2+2=d := by omega
    have hp : d-2-1+2=d-1 := by omega
    simpa only [h0,hp] using
      r.shifted.high i hi (d-2) (by omega) (by omega)

theorem Rules.even {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤10) (he : i%2=0)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10 := by
  by_cases hsmall : d≤6
  · exact r.base.even i hi he d hd hsmall
  · have h0 : d-2+2=d := by omega
    have h1 : d-2+1+2=d+1 := by omega
    simpa only [h0,h1] using
      r.shifted.even i hi he (d-2) (by omega) (by omega)

theorem Rules.odd {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤9) (ho : i%2=1)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10 := by
  by_cases hsmall : d≤6
  · exact r.base.odd i hi ho d hd hsmall
  · have h0 : d-2+2=d := by omega
    have hp : d-2-1+2=d-1 := by omega
    simpa only [h0,hp] using
      r.shifted.odd i hi ho (d-2) (by omega) (by omega)

theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  exact ⟨EvenSeventeenTwelveLowOneTurn.normalized_rules A L H r.base rotation,
    EvenSeventeenTwelveLowOneTurn.normalized_rules _ _ _ r.shifted rotation⟩

theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+9≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  refine ⟨EvenSeventeenTwelveLowOneTurn.fields_rules E h t c ht hc heven ?_, ?_⟩
  · intro u hu hv
    have hh := ho u hu hv
    omega
  · have hc2 : (c-2)+2<M := by omega
    have ho2 : ∀ u, t≤u → u≤t+11 → origin u+7≤c-2 := by
      intro u hu hv
      have hh := ho u hu hv
      omega
    simpa only [Nat.sub_sub,Nat.add_comm] using
      EvenSeventeenTwelveLowOneTurn.fields_rules E h t (c-2) ht hc2 heven ho2

theorem first228_rules (Q : Nat → List Nat) (hQ : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+9≤c) :
    Rules (fun i d => Fields.column (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.high (edge228 Q) (t+i) (c-d)) := by
  exact fields_rules (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+11)) t c
    (Nat.le_refl _) hc heven ho

theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+9≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation

theorem first228_normalized_rules (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+9≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (first228_rules Q hQ t c hc heven ho) rotation

#print axioms UniformSixRelaxationProbe.Query22CoupledTwelveRules.Rules.bounds
#print axioms UniformSixRelaxationProbe.Query22CoupledTwelveRules.Rules.low
#print axioms UniformSixRelaxationProbe.Query22CoupledTwelveRules.Rules.high
#print axioms UniformSixRelaxationProbe.Query22CoupledTwelveRules.Rules.even
#print axioms UniformSixRelaxationProbe.Query22CoupledTwelveRules.Rules.odd
#print axioms normalized_rules
#print axioms fields_rules
#print axioms first228_rules
#print axioms fields_normalized_rules
#print axioms first228_normalized_rules
end UniformSixRelaxationProbe.Query22CoupledTwelveRules
