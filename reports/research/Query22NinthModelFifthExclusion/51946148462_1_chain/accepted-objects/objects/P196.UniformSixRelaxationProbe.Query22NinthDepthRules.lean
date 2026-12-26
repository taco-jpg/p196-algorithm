import P196.UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules

/-! One deeper spatial layer on the SAME24 arrays. The inner stencil is
a depth-one shift, not a new history, selected witness, or temporal seam.
This exposes low8 and high/update9 while retaining all original laws. -/
namespace UniformSixRelaxationProbe.Query22NinthDepthRules
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure Rules (A L H : Nat → Nat → Nat) : Prop where
  base : Query22TwoLapTwentyFourRules.Rules A L H
  inner : Query22TwoLapTwentyFourRules.Rules
    (fun i d => A i (d+1)) (fun i d => L i (d+1)) (fun i d => H i (d+1))

theorem Rules.bounds {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 :=
  r.base.bounds i hi d

theorem Rules.low {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) (hd : 1≤d) (hdmax : d≤8) :
    L i d=(A i (d+1)+L i (d+1))/10 := by
  by_cases hs : d≤7
  · exact r.base.low i hi d hd hs
  · have he : d=8 := by omega
    subst d
    exact r.inner.low i hi 7 (by decide) (by decide)

theorem Rules.high {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    H i d=(A i d+H i (d-1))/10 := by
  by_cases hs : d≤8
  · exact r.base.high i hi d hd hs
  · have he : d=9 := by omega
    subst d
    exact r.inner.high i hi 8 (by decide) (by decide)

theorem Rules.even {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤22) (heven : i%2=0)
    (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10 := by
  by_cases hs : d≤8
  · exact r.base.even i hi heven d hd hs
  · have he : d=9 := by omega
    subst d
    exact r.inner.even i hi heven 8 (by decide) (by decide)

theorem Rules.odd {A L H : Nat → Nat → Nat} (r : Rules A L H)
    (i : Nat) (hi : i≤21) (hodd : i%2=1)
    (d : Nat) (hd : 1≤d) (hdmax : d≤9) :
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10 := by
  by_cases hs : d≤8
  · exact r.base.odd i hi hodd d hd hs
  · have he : d=9 := by omega
    subst d
    exact r.inner.odd i hi hodd 8 (by decide) (by decide)

theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  exact ⟨Query22TwoLapTwentyFourRules.normalized_rules A L H r.base rotation,
    Query22TwoLapTwentyFourRules.normalized_rules _ _ _ r.inner rotation⟩

theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+23≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+10≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  refine ⟨Query22TwoLapTwentyFourRules.fields_rules E h t c ht hc heven ?_, ?_⟩
  · intro u hu hv
    have := ho u hu hv
    omega
  · have hci : (c-1)+2<M := by omega
    have hoi : ∀ u, t≤u → u≤t+23 → origin u+9≤c-1 := by
      intro u hu hv
      have := ho u hu hv
      omega
    have hs : ∀ d : Nat, (c-1)-d=c-(d+1) := by
      intro d
      omega
    simpa only [hs] using
      Query22TwoLapTwentyFourRules.fields_rules E h t (c-1) ht hci heven hoi

theorem first228_rules (Q : Nat → List Nat) (hQ : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+10≤c) :
    Rules (fun i d => Fields.column (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.inlet (edge228 Q) (t+i) (c-d))
      (fun i d => Fields.high (edge228 Q) (t+i) (c-d)) := by
  exact fields_rules (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+23)) t c
    (Nat.le_refl _) hc heven ho

theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+23≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+10≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (fields_rules E h t c ht hc heven ho) rotation

theorem first228_normalized_rules (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+23 → origin u+10≤c) :
    Rules (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact normalized_rules _ _ _ (first228_rules Q hQ t c hc heven ho) rotation

#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.Rules.bounds
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.Rules.low
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.Rules.high
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.Rules.even
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.Rules.odd
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.normalized_rules
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.fields_rules
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.first228_rules
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.fields_normalized_rules
#print axioms UniformSixRelaxationProbe.Query22NinthDepthRules.first228_normalized_rules
end UniformSixRelaxationProbe.Query22NinthDepthRules
