import P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement

/-! Pull the surviving M17/f0 nine arm back through its actual twelfth
layer. Both row-twelve alternatives remain, while the row-fourteen
UnitResidue pair is selected by the same finite laws. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeResidueProfile
open Query22C0LowModeSeventeenZeroSuccessor Query22C0TwelveDepthTwelve
open Query22C0SeventeenZeroNineRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure BackwardProfile (A L H : Nat → Nat → Nat) : Prop where
  original : PhysicalNineRefinement A L H
  twelfth_pair : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10)
  coefficient1312 : A 13 12=10
  inlet1312 : L 13 12=1
  high1311 : H 13 11=0
  high1312 : H 13 12=1
  coefficient1412 : A 14 12=1
  inlet1411 : L 14 11=0
  high1412 : H 14 12=0
  coefficient1512 : A 15 12=8
  inlet1512 : L 15 12=1
  high1512 : H 15 12=0
  fourteenth_outer_residue : A 14 13%10+L 14 12=7

/-- The earlier pair is obtained from the complete retained profile,
not introduced as a new condition on the physical branch. -/
theorem backward_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (original : PhysicalNineRefinement A L H) : BackwardProfile A L H := by
  have p := original.original.original
  have nine := original.original.nine
  have early := p.original.one_zero p.anchors.second_bit
  have c1311 : A 13 11=8 := early.1
  have l1311 : L 13 11=1 := early.2.1
  have low12 : L 12 11=(A 12 12+L 12 12)/10 := twelfth.low10 12 (by decide)
  have bit1212 := (r.bounds 12 (by decide) 12).2.1
  have pair12 : (L 12 11=0 ∧ A 12 12=1) ∨ (L 12 11=1 ∧ A 12 12=10) := by
    have choice := early.2.2
    unfold UnitResidue at choice
    rcases choice with ⟨zero,one|eleven⟩ | ⟨one,zero|ten⟩
    · exact Or.inl ⟨zero,one⟩
    · omega
    · omega
    · exact Or.inr ⟨one,ten⟩
  have even12 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have bound1312 : A 13 12≤11 := by
    rcases pair12 with left | right
    · rw [left.2] at even12
      omega
    · rw [right.2] at even12
      omega
  have bit1310 := (r.bounds 13 (by decide) 10).2.2
  have high1311 : H 13 11=(A 13 11+H 13 10)/10 := extra.high11 13 (by decide)
  rw [c1311] at high1311
  have h1311 : H 13 11=0 := by omega
  have low13 : L 13 11=(A 13 12+L 13 12)/10 := twelfth.low10 13 (by decide)
  rw [l1311] at low13
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  rw [h1311,Nat.add_zero] at odd13
  have low14 : L 14 11=(A 14 12+L 14 12)/10 := twelfth.low10 14 (by decide)
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have forced : A 13 12=10 ∧ L 13 12=1 ∧ A 14 12=1 ∧ L 14 11=0 := by
    have choice := nine.outer_pairs
    unfold UnitResidue at choice
    rcases choice with ⟨zero,one|eleven⟩ | ⟨one,zero|ten⟩
    · exact ⟨by omega,by omega,one,zero⟩
    · omega
    · omega
    · omega
  have c1312 := forced.1
  have l1312 := forced.2.1
  have c1412 := forced.2.2.1
  have l1411 := forced.2.2.2
  have high13 : H 13 12=(A 13 12+H 13 11)/10 := twelfth.high11 13 (by decide)
  have h1312 : H 13 12=1 := by simpa only [c1312,h1311] using high13
  have high14 : H 14 12=(A 14 12+H 14 11)/10 := twelfth.high11 14 (by decide)
  have h1412 : H 14 12=0 := by simpa only [c1412,p.anchors.high1411] using high14
  have high1511 : H 15 11=(A 15 11+H 15 10)/10 := extra.high11 15 (by decide)
  have h1511 : H 15 11=1 := by
    simpa only [nine.coefficient1511,p.anchors.high1510] using high1511
  have low15 : L 15 11=(A 15 12+L 15 12)/10 := twelfth.low10 15 (by decide)
  rw [nine.inlet1511] at low15
  have bit1512 := (r.bounds 15 (by decide) 12).2.1
  have odd15 : A 16 12=(A 15 12+L 15 12)%10+(A 15 12+H 15 11)%10 :=
    twelfth.odd11 15 (by decide) (by decide)
  rw [original.ports.coefficient1612,h1511] at odd15
  have c1512 : A 15 12=8 := by omega
  have l1512 : L 15 12=1 := by omega
  have high15 : H 15 12=(A 15 12+H 15 11)/10 := twelfth.high11 15 (by decide)
  have h1512 : H 15 12=0 := by simpa only [c1512,h1511] using high15
  have even14 : A 15 12=(A 14 12+L 14 12)%10+(A 14 13+H 14 12)%10 :=
    twelfth.even11 14 (by decide) (by decide)
  rw [c1512,c1412,h1412,Nat.add_zero] at even14
  have residue : A 14 13%10+L 14 12=7 := by omega
  exact ⟨original,pair12,c1312,l1312,h1311,h1312,c1412,l1411,h1412,
    c1512,l1512,h1512,residue⟩

/-- Actual physical specialization with unchanged observations, selections
and origin margin. The complete previous refinement remains a field. -/
theorem first228_seventeen_zero_backward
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
      RetainedSeventeenZeroProfile A L H ∧ BackwardProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedSeventeenZeroProfile A L H ∧ BackwardProfile A L H
  have original := first228_seventeen_zero_nine_refined Q hQ rotation t c hc heven ho
    values inlets low one seventeen fifteenth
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
  exact ⟨original.1,original.2.1,backward_core r extra twelfth original.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward.backward_core
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward.first228_seventeen_zero_backward
end UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward
