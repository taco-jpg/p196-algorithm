import P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenZeroSuccessor
import P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded

/-! The physical M17/f0 profile retains only its existing nine arm.
The seven arm forces a complementary nine-pair at rows14/15, depth12.
The already supplied physical boundary exclusion is reused unchanged.
All original observations, selected bits and the origin+13 margin remain. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeSeventeenZeroSuccessor
open Query22C0TwelveDepthTwelve Query22C0TwelvePhysicalExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure SevenDepthTwelvePorts (A L H : Nat → Nat → Nat) : Prop where
  coefficient1412 : A 14 12=9
  coefficient1512 : A 15 12=9
  inlet1412 : L 14 12=0
  inlet1512 : L 15 12=0
  high1412 : H 14 12=1
  high1512 : H 15 12=0

/-- These six ports follow from the existing complete seven arm and the
same-array twelfth Boundary. No additional coefficient choice is made. -/
theorem seven_depth_twelve_ports {A L H : Nat → Nat → Nat}
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : SeventeenZeroSuccessorProfile A L H)
    (seven : SevenSuccessorPorts A L) : SevenDepthTwelvePorts A L H := by
  have c1412 := seven.coefficient1412
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  rw [seven.inlet1411,c1412] at low14
  have l1412 : L 14 12=0 := by omega
  have high14 : H 14 12=(A 14 12+H 14 11)/10 := twelfth.high11 14 (by decide)
  have h1412 : H 14 12=1 := by
    simpa only [c1412,p.anchors.high1411] using high14
  have even14 : A 15 12=(A 14 12+L 14 12)%10+(A 14 13+H 14 12)%10 :=
    twelfth.even11 14 (by decide) (by decide)
  have row14 : A 15 12=9+(A 14 13+1)%10 := by
    simpa only [c1412,l1412,h1412] using even14
  have low15 : L 15 11=(A 15 12+L 15 12)/10 := twelfth.low10 15 (by decide)
  rw [seven.inlet1511] at low15
  have c1512 : A 15 12=9 := by omega
  have l1512 : L 15 12=0 := by omega
  have high1511 : H 15 11=(A 15 11+H 15 10)/10 := extra.high11 15 (by decide)
  have h1511 : H 15 11=0 := by
    simpa only [seven.coefficient1511,p.anchors.high1510] using high1511
  have high15 : H 15 12=(A 15 12+H 15 11)/10 := twelfth.high11 15 (by decide)
  have h1512 : H 15 12=0 := by simpa only [c1512,h1511] using high15
  exact ⟨c1412,c1512,l1412,l1512,h1412,h1512⟩

structure PhysicalNineProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SeventeenZeroSuccessorProfile A L H
  nine : NineSuccessorPorts A L H

/-- On actual First228 fields, the old M17/f0 disjunction keeps its nine
arm only. The complete observed, retained and selected profiles survive. -/
theorem first228_seventeen_zero_nine
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17)
    (fifteenth : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=0) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedSeventeenZeroProfile A L H ∧ PhysicalNineProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedSeventeenZeroProfile A L H ∧ PhysicalNineProfile A L H
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven
      (by intro u hu hv; have bound := ho u hu hv; omega)
  have twelfth : TwelfthBoundary A L H := fields_twelfth_boundary
    E laws rotation t c (Nat.le_refl _) hc heven ho
  have profiles := observed_low_mode_seventeen_zero_profile r extra values inlets
  have p := profiles.2.seventeen_zero low one seventeen fifteenth
  rcases p.branches with seven | nine
  · have ports := seven_depth_twelve_ports extra twelfth p seven
    have margin : origin (t+14)+1≤c-12 := by
      have bound := ho (t+14) (by omega) (by omega)
      omega
    have impossible : False := by
      apply first228_no_normalized_nine_pair Q hQ rotation (t+14) (c-12)
        (by omega) margin (by omega)
      · exact ports.coefficient1412
      · simpa only [A,Nat.add_assoc] using ports.coefficient1512
      · exact ports.inlet1412
      · simpa only [L,Nat.add_assoc] using ports.inlet1512
      · exact ports.high1412
      · simpa only [H,Nat.add_assoc] using ports.high1512
    exact False.elim impossible
  · exact ⟨profiles.1,profiles.2,⟨p,nine⟩⟩

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical.seven_depth_twelve_ports
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical.first228_seventeen_zero_nine
end UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical
