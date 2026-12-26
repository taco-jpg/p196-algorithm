import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules

/-! A tenth spatial layer on the SAME36 arrays. The base retains the
three observed ninth-depth laps; the inner rules shift depth by one.
Values and Inlets are exactly the existing ThirdNinth observations.
No extra time window, hidden lap equality, or selected model is used. -/
namespace UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  base : Query22ThirdObservedLapNinthRules.Rules A L H
  inner : Query22ThirdObservedLapNinthRules.Rules
    (fun i d => A i (d+1)) (fun i d => L i (d+1)) (fun i d => H i (d+1))

abbrev Values (A : Nat → Nat → Nat) : Prop :=
  Query22ThirdObservedLapNinthRules.Values A

abbrev Inlets (L : Nat → Nat → Nat) : Prop :=
  Query22ThirdObservedLapNinthRules.Inlets L

theorem Rules.bounds {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 :=
  r.base.bounds i hi d

theorem Rules.low {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    L i d=(A i (d+1)+L i (d+1))/10 := by
  by_cases hs : d≤8
  · exact r.base.low i hi d hd hs
  · have he : d=9 := by omega
    subst d
    exact r.inner.low i hi 8 (by decide) (by decide)

theorem Rules.high {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (d : Nat) (hd : 1≤d) (hdmax : d≤10) :
    H i d=(A i d+H i (d-1))/10 := by
  by_cases hs : d≤9
  · exact r.base.high i hi d hd hs
  · have he : d=10 := by omega
    subst d
    exact r.inner.high i hi 9 (by decide) (by decide)

theorem Rules.even {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤34) (heven : i%2=0)
    (d : Nat) (hd : 1≤d) (hdmax : d≤10) :
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10 := by
  by_cases hs : d≤9
  · exact r.base.even i hi heven d hd hs
  · have he : d=10 := by omega
    subst d
    exact r.inner.even i hi heven 9 (by decide) (by decide)

theorem Rules.odd {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤33) (hodd : i%2=1)
    (d : Nat) (hd : 1≤d) (hdmax : d≤10) :
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10 := by
  by_cases hs : d≤9
  · exact r.base.odd i hi hodd d hd hs
  · have he : d=10 := by omega
    subst d
    exact r.inner.odd i hi hodd 9 (by decide) (by decide)

theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  exact ⟨Query22ThirdObservedLapNinthRules.normalized_rules A L H r.base rotation,
    Query22ThirdObservedLapNinthRules.normalized_rules _ _ _ r.inner rotation⟩

theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+11≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  refine ⟨Query22ThirdObservedLapNinthRules.fields_rules E h t c ht hc heven ?_, ?_⟩
  · intro u hu hv
    have := ho u hu hv
    omega
  · have hci : (c-1)+2<M := by omega
    have hoi : ∀ u, t≤u → u≤t+35 → origin u+10≤c-1 := by
      intro u hu hv
      have := ho u hu hv
      omega
    have hs : ∀ d : Nat, (c-1)-d=c-(d+1) := by
      intro d
      omega
    have hA :
        (fun i d => Fields.column E (t+i) (c-(d+1))) =
          (fun i d => Fields.column E (t+i) ((c-1)-d)) := by
      funext i d
      exact congrArg (fun v => Fields.column E (t+i) v) (hs d).symm
    have hL :
        (fun i d => Fields.inlet E (t+i) (c-(d+1))) =
          (fun i d => Fields.inlet E (t+i) ((c-1)-d)) := by
      funext i d
      exact congrArg (fun v => Fields.inlet E (t+i) v) (hs d).symm
    have hH :
        (fun i d => Fields.high E (t+i) (c-(d+1))) =
          (fun i d => Fields.high E (t+i) ((c-1)-d)) := by
      funext i d
      exact congrArg (fun v => Fields.high E (t+i) v) (hs d).symm
    rw [hA, hL, hH]
    exact Query22ThirdObservedLapNinthRules.fields_rules E h t (c-1)
      ht hci heven hoi

theorem first228_rules (Q : Nat → List Nat) (hQ : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+11≤c) :
    Rules (fun i d => Fields.column (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.high (edge228 Q) (t+i) (c-d)) := by
  exact fields_rules (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+35)) t c
    (Nat.le_refl _) hc heven ho

theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+11≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation

theorem first228_normalized_rules (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+11≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (first228_rules Q hQ t c hc heven ho) rotation

#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.Rules.bounds
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.Rules.low
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.Rules.high
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.Rules.even
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.Rules.odd
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.normalized_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.fields_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.first228_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.fields_normalized_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules.first228_normalized_rules
end UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules
