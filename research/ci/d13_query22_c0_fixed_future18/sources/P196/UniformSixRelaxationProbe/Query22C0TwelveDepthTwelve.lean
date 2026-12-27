import P196.UniformSixRelaxationProbe.Query22C0TwelveSuccessor

/-! Attach the actual twelfth-depth laws to the complete M12 profile.
The new normalized two-row tuple has the complementary nine-pair carries.
No physical exclusion, complemented field, hidden periodicity or finite
witness is assumed. Existing physical transport supplies every new law. -/
namespace UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

abbrev TwelfthBoundary (A L H : Nat → Nat → Nat) : Prop :=
  Query22ShiftedTenthBoundary.Boundary
    (fun i d => A i (d+1)) (fun i d => L i (d+1)) (fun i d => H i (d+1))

/-- Reuse the accepted spatial transport at offset two. -/
theorem fields_twelfth_boundary {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+35≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c) :
    TwelfthBoundary
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  apply Query22ShiftedTenthBoundary.boundary_of_shifted_tenth
  exact Query22ShiftedTenthBoundary.fields_shifted_tenth_rules
    E h rotation t c 2 ht hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)

structure DepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : TwelveSuccessorProfile A L H
  coefficient1212 : A 12 12=9
  coefficient1312 : A 13 12=9
  inlet1212 : L 12 12=0
  inlet1312 : L 13 12=0
  high1212 : H 12 12=1
  high1312 : H 13 12=0
  coefficient1213 : A 12 13=9
  coefficient1412 : A 14 12=18
  inlet1411 : L 14 11=1
  coefficient1511 : A 15 11=12
  fibres :
    (L 15 11=0 ∧ A 16 11=5 ∧ L 16 10=0 ∧ A 17 10=8) ∨
    (L 15 11=1 ∧ A 16 11=6 ∧ L 16 10=0 ∧ A 17 10=9)

/-- All six actual carry/value facts are derived on the same arrays.
The complete older profile, including every tail correlation, is retained. -/
theorem depth_twelve_attachment_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : TwelveSuccessorProfile A L H) :
    DepthTwelveProfile A L H := by
  have c1212 := p.anchors.coefficient1212
  have l1211 := p.anchors.inlet1211
  have h1211 := p.anchors.high1211
  have c1311 := p.anchors.coefficient1311
  have l1311 := p.anchors.inlet1311
  have bit1212 := (r.bounds 12 (by decide) 12).2.1
  have low12 : L 12 11=(A 12 12+L 12 12)/10 := twelfth.low10 12 (by decide)
  rw [l1211,c1212] at low12
  have l1212 : L 12 12=0 := by omega
  have high12 : H 12 12=(A 12 12+H 12 11)/10 := twelfth.high11 12 (by decide)
  have h1212 : H 12 12=1 := by simpa only [c1212,h1211] using high12
  have even12 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have row12 : A 13 12=9+(A 12 13+1)%10 := by
    simpa only [c1212,l1212,h1212] using even12
  have low13 : L 13 11=(A 13 12+L 13 12)/10 := twelfth.low10 13 (by decide)
  rw [l1311] at low13
  have c1312 : A 13 12=9 := by omega
  have l1312 : L 13 12=0 := by omega
  have bound1213 := (r.bounds 12 (by decide) 13).1
  have c1213 : A 12 13=9 := by omega
  have bit1310 := (r.bounds 13 (by decide) 10).2.2
  have high1311 : H 13 11=(A 13 11+H 13 10)/10 := extra.high11 13 (by decide)
  rw [c1311] at high1311
  have h1311 : H 13 11=0 := by omega
  have high13 : H 13 12=(A 13 12+H 13 11)/10 := twelfth.high11 13 (by decide)
  have h1312 : H 13 12=0 := by simpa only [c1312,h1311] using high13
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  have c1412 : A 14 12=18 := by simpa only [c1312,l1312,h1311] using odd13
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  rw [c1412] at low14
  have l1411 : L 14 11=1 := by omega
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have c1511 : A 15 11=12 := by
    simpa only [p.selected,l1411,c1412,p.anchors.high1411] using even14
  have oldFibres := p.fibres
  unfold InitialFibres at oldFibres
  have fibres :
      (L 15 11=0 ∧ A 16 11=5 ∧ L 16 10=0 ∧ A 17 10=8) ∨
      (L 15 11=1 ∧ A 16 11=6 ∧ L 16 10=0 ∧ A 17 10=9) := by
    rcases oldFibres with nine | ten0 | ten1 | eleven | twelve0 | twelve1
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl twelve0.2
    · exact Or.inr twelve1.2
  exact ⟨p,c1212,c1312,l1212,l1312,h1212,h1312,c1213,c1412,l1411,c1511,fibres⟩

structure RetainedDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedTwelveProfile A L H
  twelve : A 14 11=12 → L 18 7=1 → L 18 8=0 → DepthTwelveProfile A L H

theorem retained_depth_twelve_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (original : RetainedTwelveProfile A L H) :
    RetainedDepthTwelveProfile A L H := by
  refine ⟨original,?_⟩
  intro twelve first second
  exact depth_twelve_attachment_core r extra twelfth (original.twelve twelve first second)

theorem observed_depth_twelve_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedDepthTwelveProfile A L H := by
  obtain ⟨observed,original⟩ := observed_twelve_profile r extra values inlets
  exact ⟨observed,retained_depth_twelve_profile r extra twelfth original⟩

#print axioms UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve.fields_twelfth_boundary
#print axioms UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve.depth_twelve_attachment_core
#print axioms UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve.retained_depth_twelve_profile
#print axioms UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve.observed_depth_twelve_profile
end UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve
