import P196.UniformSixRelaxationProbe.Query22C0LowModeResidueProfile
import P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve

/-! Actual depth-twelve consequences of the surviving low/one M14 and M15
branches. Earlier profiles and correlations remain attached. The original
35-row, origin+13 physical caller supplies every additional law. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeSeamRefinement
open Query22C0LowModeResidueProfile Query22C0TwelveDepthTwelve
open Query22C0OneOneSeamProjection Query22C0LaterTailPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure ZeroResidueDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : NineTailLowOneResidueProfile A L H
  selected : A 14 11=14 ∨ A 14 11=15
  coefficient1311 : A 13 11=7
  inlet1211 : L 12 11=0
  coefficient1212 : A 12 12=0
  high1212 : H 12 12=0
  step1212 : A 13 12=L 12 12+(A 12 13)%10
  upper1312 : A 13 12≤10
  high1311 : H 13 11=0
  high1411 : H 14 11=1
  second_bit : L 18 8=1
  low_correlation : L 13 11+L 15 10=1
  inlet169 : L 16 9=0

/-- The old A(12,12)=10 residue alternative contradicts the actual
depth-twelve low-carry law in both selected branches. -/
theorem zero_residue_depth_twelve_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : NineTailLowOneResidueProfile A L H)
    (selected : A 14 11=14 ∨ A 14 11=15) :
    ZeroResidueDepthTwelveProfile A L H := by
  have row : A 13 11=7 ∧ L 12 11=0 ∧ (A 12 12=0 ∨ A 12 12=10) := by
    rcases p.rows with h14 | h15 | h16 | h17
    · exact ⟨h14.2.1,h14.2.2.2.1,h14.2.2.2.2⟩
    · exact ⟨h15.2.1,h15.2.2.2.1,h15.2.2.2.2⟩
    · have bad := h16.1
      rcases selected with choice | choice <;> omega
    · have bad := h17.1
      rcases selected with choice | choice <;> omega
  have low12 : L 12 11=(A 12 12+L 12 12)/10 :=
    twelfth.low10 12 (by decide)
  have a1212 : A 12 12=0 := by
    have zero := row.2.1
    rcases row.2.2 with good | bad
    · exact good
    · omega
  have high12 : H 12 12=(A 12 12+H 12 11)/10 :=
    twelfth.high11 12 (by decide)
  have h1212 : H 12 12=0 := by
    simpa only [a1212,p.original.layer.high12] using high12
  have bit1212 := (r.bounds 12 (by decide) 12).2.1
  have rem1212 : L 12 12%10=L 12 12 := Nat.mod_eq_of_lt (by omega)
  have even12 : A 13 12=(A 12 12+L 12 12)%10+(A 12 13+H 12 12)%10 :=
    twelfth.even11 12 (by decide) (by decide)
  have step1212 : A 13 12=L 12 12+(A 12 13)%10 := by
    simpa only [a1212,h1212,Nat.zero_add,Nat.add_zero,rem1212] using even12
  have upper1312 : A 13 12≤10 := by
    have rem : A 12 13%10<10 := Nat.mod_lt _ (by decide)
    omega
  have ports := p.original.original.original.later.intersection.ports
  have high13 : H 13 11=(A 13 11+H 13 10)/10 :=
    extra.high11 13 (by decide)
  have h1311 : H 13 11=0 := by
    simpa only [row.1,ports.high1310] using high13
  have high14 : H 14 11=(A 14 11+H 14 10)/10 :=
    extra.high11 14 (by decide)
  have h1411 : H 14 11=1 := by
    rw [ports.high1410] at high14
    rcases selected with choice | choice <;> simpa only [choice] using high14
  have second : L 18 8=1 := by
    have bit := (r.bounds 18 (by decide) 8).2.1
    by_cases zero : L 18 8=0
    · have bad := p.original.one_zero zero
      rcases selected with choice | choice <;> omega
    · omega
  have mode : L 13 11+L 15 10=1 ∧ L 16 9=0 := by
    have modes := p.original.original.original.later.intersection.modes
    have first := p.original.first_bit
    rcases modes with zz | zo | oz | oo
    · have zero := zz.1; omega
    · have zero := zo.1; omega
    · have zero := oz.2.1; omega
    · rcases oo.2.2 with six | eight | seven
      · have a := six.1; have b := row.1; omega
      · have a := eight.1; have b := row.1; omega
      · exact ⟨seven.2.1,seven.2.2.1⟩
  exact ⟨p,selected,row.1,row.2.1,a1212,h1212,step1212,
    upper1312,h1311,h1411,second,mode.1,mode.2⟩

structure FourteenDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ZeroResidueDepthTwelveProfile A L H
  selected : A 14 11=14
  correlated : CorrelatedTuple A L H 14 14 1 9 5
  inlet1311 : L 13 11=0
  upper1312 : A 13 12≤9
  step1312 : A 14 12=2*A 13 12+L 13 12
  coefficient1510 : A 15 10=13
  inlet1510 : L 15 10=1
  coefficient1610 : A 16 10=7

theorem fourteen_depth_twelve_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : NineTailLowOneResidueProfile A L H) (selected : A 14 11=14) :
    FourteenDepthTwelveProfile A L H := by
  have z := zero_residue_depth_twelve_core r extra twelfth p (Or.inl selected)
  have ports := p.original.original.original.later.intersection.ports
  have correlated : CorrelatedTuple A L H 14 14 1 9 5 := by
    rcases p.original.one_one z.second_bit with h16 | h14 | h15
    · have bad := h16.1; omega
    · exact h14
    · have bad := h15.1; omega
  have l1311 : L 13 11=0 := by
    have step := ports.step13
    have a := z.coefficient1311
    omega
  have low13 : L 13 11=(A 13 12+L 13 12)/10 :=
    twelfth.low10 13 (by decide)
  have small : A 13 12+L 13 12<10 := by omega
  have aSmall : A 13 12<10 := by omega
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  rw [z.high1311,Nat.add_zero,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt aSmall] at odd13
  have step1312 : A 14 12=2*A 13 12+L 13 12 := by omega
  have a1510 : A 15 10=13 := by
    have step := ports.step14
    have first := p.original.first_bit
    omega
  have l1510 : L 15 10=1 := by have sum := z.low_correlation; omega
  have a1610 : A 16 10=7 := by
    simpa only [a1510,l1510] using ports.step15
  exact ⟨z,selected,correlated,l1311,by omega,step1312,a1510,l1510,a1610⟩

structure FifteenDepthTwelveProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ZeroResidueDepthTwelveProfile A L H
  selected : A 14 11=15
  correlated : CorrelatedTuple A L H 15 15 1 11 7
  inlet1311 : L 13 11=1
  initial_modes :
    (A 13 12=9 ∧ L 13 12=1 ∧ A 14 12=9) ∨
    (A 13 12=10 ∧ A 14 12=L 13 12)
  coefficient1412 : A 14 12=0 ∨ A 14 12=1 ∨ A 14 12=9
  step1411 : A 15 11=5+L 14 11+(A 14 12+1)%10
  coefficient1511 : A 15 11=5 ∨ A 15 11=6 ∨ A 15 11=7
  coefficient1510 : A 15 10=14
  inlet1510 : L 15 10=0
  high1510 : H 15 10=1
  coefficient1610 : A 16 10=8
  high1610 : H 16 10=0
  step1511 : A 16 11=2*A 15 11+L 15 11+1
  range1611 : 11≤A 16 11 ∧ A 16 11≤16
  inlet1610 : L 16 10=1
  step1610 : A 17 10=2*A 15 11+L 15 11
  range1710 : 10≤A 17 10 ∧ A 17 10≤15
  step1710 : A 18 10+19=4*A 15 11+2*L 15 11+L 17 10
  range1810 : 1≤A 18 10 ∧ A 18 10≤12

theorem fifteen_depth_twelve_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : NineTailLowOneResidueProfile A L H) (selected : A 14 11=15) :
    FifteenDepthTwelveProfile A L H := by
  have z := zero_residue_depth_twelve_core r extra twelfth p (Or.inr selected)
  have ports := p.original.original.original.later.intersection.ports
  have correlated : CorrelatedTuple A L H 15 15 1 11 7 := by
    rcases p.original.one_one z.second_bit with h16 | h14 | h15
    · have bad := h16.1; omega
    · have bad := h14.1; omega
    · exact h15
  have l1311 : L 13 11=1 := by
    have step := ports.step13
    have a := z.coefficient1311
    omega
  have bit1312 := (r.bounds 13 (by decide) 12).2.1
  have low13 : L 13 11=(A 13 12+L 13 12)/10 :=
    twelfth.low10 13 (by decide)
  have digits13 : A 13 12=9 ∨ A 13 12=10 := by
    have upper := z.upper1312
    omega
  have odd13 : A 14 12=(A 13 12+L 13 12)%10+(A 13 12+H 13 11)%10 :=
    twelfth.odd11 13 (by decide) (by decide)
  have modes :
      (A 13 12=9 ∧ L 13 12=1 ∧ A 14 12=9) ∨
      (A 13 12=10 ∧ A 14 12=L 13 12) := by
    rcases digits13 with nine | ten
    · have one : L 13 12=1 := by omega
      have next : A 14 12=9 := by
        simpa only [nine,one,z.high1311] using odd13
      exact Or.inl ⟨nine,one,next⟩
    · have rem : (10+L 13 12)%10=L 13 12 := by omega
      have next : A 14 12=L 13 12 := by
        simpa only [ten,z.high1311,rem,Nat.add_zero] using odd13
      exact Or.inr ⟨ten,next⟩
  have digits14 : A 14 12=0 ∨ A 14 12=1 ∨ A 14 12=9 := by
    rcases modes with nine | ten
    · exact Or.inr (Or.inr nine.2.2)
    · have eqn := ten.2; omega
  have bit1411 := (r.bounds 14 (by decide) 11).2.1
  have bit1412 := (r.bounds 14 (by decide) 12).2.1
  have low14 : L 14 11=(A 14 12+L 14 12)/10 :=
    twelfth.low10 14 (by decide)
  have even14 : A 15 11=(A 14 11+L 14 11)%10+(A 14 12+H 14 11)%10 :=
    extra.even11 14 (by decide) (by decide)
  have rem14 : (15+L 14 11)%10=5+L 14 11 := by omega
  have step14 : A 15 11=5+L 14 11+(A 14 12+1)%10 := by
    simpa only [selected,z.high1411,rem14] using even14
  have digits15 : A 15 11=5 ∨ A 15 11=6 ∨ A 15 11=7 := by
    rcases digits14 with zero | one | nine
    · rw [zero] at low14 step14
      change A 15 11=5+L 14 11+1 at step14
      omega
    · rw [one] at low14 step14
      change A 15 11=5+L 14 11+2 at step14
      omega
    · rw [nine] at step14
      change A 15 11=5+L 14 11 at step14
      omega
  have a1510 : A 15 10=14 := by
    have step := ports.step14
    have first := p.original.first_bit
    omega
  have l1510 : L 15 10=0 := by have sum := z.low_correlation; omega
  have high15 : H 15 10=(A 15 10+H 15 9)/10 :=
    r.high 15 (by decide) 10 (by decide) (by decide)
  have h1510 : H 15 10=1 := by
    simpa only [a1510,ports.high159] using high15
  have a1610 : A 16 10=8 := by
    simpa only [a1510,l1510] using ports.step15
  have high16 : H 16 10=(A 16 10+H 16 9)/10 :=
    r.high 16 (by decide) 10 (by decide) (by decide)
  have h1610 : H 16 10=0 := by
    have bit := (r.bounds 16 (by decide) 9).2.2
    omega
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bounds15 : 5≤A 15 11 ∧ A 15 11≤7 := by
    rcases digits15 with five | six | seven <;> constructor <;> omega
  have smallLow : A 15 11+L 15 11<10 := by omega
  have smallHigh : A 15 11+1<10 := by omega
  have odd15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  rw [h1510,Nat.mod_eq_of_lt smallLow,Nat.mod_eq_of_lt smallHigh] at odd15
  have step15 : A 16 11=2*A 15 11+L 15 11+1 := by omega
  have range16 : 11≤A 16 11 ∧ A 16 11≤16 := by constructor <;> omega
  have bit1611 := (r.bounds 16 (by decide) 11).2.1
  have low16 : L 16 10=(A 16 11+L 16 11)/10 :=
    extra.low10 16 (by decide)
  have l1610 : L 16 10=1 := by omega
  have even16 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  rw [a1610,l1610,h1610,Nat.add_zero] at even16
  change A 17 10=9+(A 16 11)%10 at even16
  have rem16 : A 16 11%10+10=A 16 11 := by omega
  have step16 : A 17 10=2*A 15 11+L 15 11 := by omega
  have range17 : 10≤A 17 10 ∧ A 17 10≤15 := by constructor <;> omega
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have rem17Low : (A 17 10+L 17 10)%10+10=A 17 10+L 17 10 := by omega
  have rem17High : (A 17 10+1)%10+10=A 17 10+1 := by omega
  have odd17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  rw [correlated.2.2.1] at odd17
  have step17 : A 18 10+19=4*A 15 11+2*L 15 11+L 17 10 := by omega
  have range18 : 1≤A 18 10 ∧ A 18 10≤12 := by constructor <;> omega
  exact ⟨z,selected,correlated,l1311,modes,digits14,step14,digits15,
    a1510,l1510,h1510,a1610,h1610,step15,range16,l1610,step16,range17,step17,range18⟩

/-- The unchanged physical caller retains every original profile and both
conditional branch conclusions; it asserts neither branch is realizable. -/
theorem first228_fourteen_fifteen_depth_twelve
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedLowModeResidueProfile A L H ∧
      (A 14 11=14 → FourteenDepthTwelveProfile A L H) ∧
      (A 14 11=15 → FifteenDepthTwelveProfile A L H) := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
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
  obtain ⟨observed,retained⟩ := observed_low_mode_residue_profile r extra values inlets
  have p := retained.low_one low one
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedLowModeResidueProfile A L H ∧
    (A 14 11=14 → FourteenDepthTwelveProfile A L H) ∧
    (A 14 11=15 → FifteenDepthTwelveProfile A L H)
  exact ⟨observed,retained,
    fun fourteen => fourteen_depth_twelve_core r extra twelfth p fourteen,
    fun fifteen => fifteen_depth_twelve_core r extra twelfth p fifteen⟩

#print axioms UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.zero_residue_depth_twelve_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.fourteen_depth_twelve_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.fifteen_depth_twelve_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.first228_fourteen_fifteen_depth_twelve
end UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve
