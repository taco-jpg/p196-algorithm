import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules

/-! Pointwise spatial transport of the existing same-36-row Tenth rules
at any inward offset. No hidden temporal equality or fixed model is assumed.
The eleventh-boundary consumer is a separate source-only obligation. -/
namespace UniformSixRelaxationProbe.Query22ShiftedTenthBoundary
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem fields_shifted_tenth_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t c k : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+11+k≤c) :
    Query22ThirdObservedLapTenthRules.Rules
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-(d+k))))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-(d+k))))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-(d+k)))) := by
  have hci : c-k+2<M := by omega
  have hoi : ∀ u, t≤u → u≤t+35 → origin u+11≤c-k := by
    intro u hu hv
    have hu' := ho u hu hv
    omega
  have hs : ∀ d : Nat, c-(d+k)=(c-k)-d := by
    intro d
    omega
  have hA :
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-(d+k)))) =
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) ((c-k)-d))) := by
    funext i d
    exact congrArg (fun v => normalizeCoefficient rotation (Fields.column E (t+i) v)) (hs d)
  have hL :
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-(d+k)))) =
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) ((c-k)-d))) := by
    funext i d
    exact congrArg (fun v => normalizeInlet rotation (Fields.inlet E (t+i) v)) (hs d)
  have hH :
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-(d+k)))) =
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) ((c-k)-d))) := by
    funext i d
    exact congrArg (fun v => normalizeInlet rotation (Fields.high E (t+i) v)) (hs d)
  rw [hA, hL, hH]
  exact Query22ThirdObservedLapTenthRules.fields_normalized_rules E h rotation t (c-k)
    ht hci heven hoi

structure Boundary (A L H : Nat → Nat → Nat) : Prop where
  low10 : ∀ i, i≤34 → L i 10=(A i 11+L i 11)/10
  high11 : ∀ i, i≤34 → H i 11=(A i 11+H i 10)/10
  even11 : ∀ i, i≤34 → i%2=0 →
    A (i+1) 11=(A i 11+L i 11)%10+(A i 12+H i 11)%10
  odd11 : ∀ i, i≤33 → i%2=1 →
    A (i+1) 11=(A i 11+L i 11)%10+(A i 11+H i 10)%10

theorem boundary_of_shifted_tenth {A L H : Nat → Nat → Nat}
    (r : Query22ThirdObservedLapTenthRules.Rules
      (fun i d => A i (d+1)) (fun i d => L i (d+1)) (fun i d => H i (d+1))) :
    Boundary A L H := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact r.low i hi 9 (by decide) (by decide)
  · intro i hi
    exact r.high i hi 10 (by decide) (by decide)
  · intro i hi hp
    exact r.even i hi hp 10 (by decide) (by decide)
  · intro i hi hp
    exact r.odd i hi hp 10 (by decide) (by decide)

theorem fields_eleventh_boundary {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T)
    (rotation t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c) :
    Boundary
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  apply boundary_of_shifted_tenth
  exact fields_shifted_tenth_rules E h rotation t c 1 ht hc heven
    (by intro u hu hv; have hu' := ho u hu hv; omega)

theorem first228_eleventh_boundary (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation t c : Nat) (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c) :
    Boundary
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))) := by
  exact fields_eleventh_boundary (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+35)) rotation t c
    (Nat.le_refl _) hc heven ho

end UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

#print axioms UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.fields_shifted_tenth_rules
#print axioms UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.boundary_of_shifted_tenth
#print axioms UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.fields_eleventh_boundary
#print axioms UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.first228_eleventh_boundary
