import P196.UniformSixRelaxationProbe.Query22CoupledTwelveRules

/-! Three coupled twelve-row windows on the SAME A/L/H arrays, at time
offsets0,10,12. Their source rows cover0 through22; row23 is terminal.
This helper permits observing the saved twelve-row pattern twice without
identifying any hidden cells or ports between laps. Every projection reuses
the corresponding coupled law. No cyclic closure, physical realization,
search result or exclusion is asserted. -/
namespace UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  first : Query22CoupledTwelveRules.Rules A L H
  middle : Query22CoupledTwelveRules.Rules
    (fun i d => A (i+10) d)
    (fun i d => L (i+10) d)
    (fun i d => H (i+10) d)
  last : Query22CoupledTwelveRules.Rules
    (fun i d => A (i+12) d)
    (fun i d => L (i+12) d)
    (fun i d => H (i+12) d)

theorem Rules.bounds {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
  by_cases hfirst : i≤10
  · exact r.first.bounds i hfirst d
  · by_cases hmiddle : i≤20
    · have h0 : i-10+10=i := by omega
      simpa only [h0] using r.middle.bounds (i-10) (by omega) d
    · have h0 : i-12+12=i := by omega
      simpa only [h0] using r.last.bounds (i-12) (by omega) d

theorem Rules.low {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) (hd : 1≤d) (hd7 : d≤7) :
    L i d=(A i (d+1)+L i (d+1))/10 := by
  by_cases hfirst : i≤10
  · exact r.first.low i hfirst d hd hd7
  · by_cases hmiddle : i≤20
    · have h0 : i-10+10=i := by omega
      simpa only [h0] using r.middle.low (i-10) (by omega) d hd hd7
    · have h0 : i-12+12=i := by omega
      simpa only [h0] using r.last.low (i-12) (by omega) d hd hd7

theorem Rules.high {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    H i d=(A i d+H i (d-1))/10 := by
  by_cases hfirst : i≤10
  · exact r.first.high i hfirst d hd hd8
  · by_cases hmiddle : i≤20
    · have h0 : i-10+10=i := by omega
      simpa only [h0] using r.middle.high (i-10) (by omega) d hd hd8
    · have h0 : i-12+12=i := by omega
      simpa only [h0] using r.last.high (i-12) (by omega) d hd hd8

theorem Rules.even {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (he : i%2=0)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10 := by
  by_cases hfirst : i≤10
  · exact r.first.even i hfirst he d hd hd8
  · by_cases hmiddle : i≤20
    · have h0 : i-10+10=i := by omega
      have h1 : i-10+1+10=i+1 := by omega
      have hp : (i-10)%2=0 := by omega
      simpa only [h0,h1] using
        r.middle.even (i-10) (by omega) hp d hd hd8
    · have h0 : i-12+12=i := by omega
      have h1 : i-12+1+12=i+1 := by omega
      have hp : (i-12)%2=0 := by omega
      simpa only [h0,h1] using
        r.last.even (i-12) (by omega) hp d hd hd8

theorem Rules.odd {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤21) (ho : i%2=1)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10 := by
  by_cases hfirst : i≤10
  · exact r.first.odd i (by omega) ho d hd hd8
  · by_cases hmiddle : i≤20
    · have h0 : i-10+10=i := by omega
      have h1 : i-10+1+10=i+1 := by omega
      have hp : (i-10)%2=1 := by omega
      simpa only [h0,h1] using
        r.middle.odd (i-10) (by omega) hp d hd hd8
    · have h0 : i-12+12=i := by omega
      have h1 : i-12+1+12=i+1 := by omega
      have hp : (i-12)%2=1 := by omega
      simpa only [h0,h1] using
        r.last.odd (i-12) (by omega) hp d hd hd8

theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  exact ⟨Query22CoupledTwelveRules.normalized_rules A L H r.first rotation,
    Query22CoupledTwelveRules.normalized_rules _ _ _ r.middle rotation,
    Query22CoupledTwelveRules.normalized_rules _ _ _ r.last rotation⟩

theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+23≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+9≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  refine ⟨Query22CoupledTwelveRules.fields_rules E h t c (by omega) hc heven ?_, ?_, ?_⟩
  · intro u hu hv
    exact ho u hu (by omega)
  · have he10 : (t+10)%2=0 := by omega
    have ho10 : ∀ u, t+10≤u → u≤(t+10)+11 → origin u+9≤c := by
      intro u hu hv
      exact ho u (by omega) (by omega)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      Query22CoupledTwelveRules.fields_rules E h (t+10) c (by omega) hc he10 ho10
  · have he12 : (t+12)%2=0 := by omega
    have ho12 : ∀ u, t+12≤u → u≤(t+12)+11 → origin u+9≤c := by
      intro u hu hv
      exact ho u (by omega) (by omega)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      Query22CoupledTwelveRules.fields_rules E h (t+12) c (by omega) hc he12 ho12

theorem first228_rules (Q : Nat → List Nat) (hQ : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+9≤c) :
    Rules (fun i d => Fields.column (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.high (edge228 Q) (t+i) (c-d)) := by
  exact fields_rules (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+23)) t c
    (Nat.le_refl _) hc heven ho

theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+23≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+9≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation

theorem first228_normalized_rules (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+9≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (first228_rules Q hQ t c hc heven ho) rotation

#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.Rules.bounds
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.Rules.low
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.Rules.high
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.Rules.even
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.Rules.odd
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.normalized_rules
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.fields_rules
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.first228_rules
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.fields_normalized_rules
#print axioms UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules.first228_normalized_rules
end UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules
