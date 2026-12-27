import P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical

/-! Continue the surviving physical M17/f0 nine arm on the same arrays.
The twelfth Boundary fixes the previously free row-nineteen inner carry.
The joint outer carries (1,1) force the original nine-pair obstruction.
Every original observed, retained and selected profile remains attached. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeSeventeenZeroSuccessor
open Query22C0TwelveDepthTwelve Query22C0SeventeenZeroPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure NineDepthTwelvePorts (A L H : Nat → Nat → Nat) : Prop where
  coefficient1612 : A 16 12=18
  high1611 : H 16 11=1
  coefficient1711 : A 17 11=9
  inlet1711 : L 17 11=1
  high1710 : H 17 10=0
  high1711 : H 17 11=0
  coefficient1811 : A 18 11=9
  inlet1811 : L 18 11=L 18 10
  high1810 : H 18 10=0
  high1811 : H 18 11=0
  coefficient1910 : A 19 10=17+L 18 10
  inlet199 : L 19 9=1
  high199 : H 19 9=0
  high1910 : H 19 10=1
  coefficient209 : A 20 9=17
  coefficient2010 : A 20 10=14+2*L 18 10+L 19 10
  inlet209 : L 20 9=1
  high209 : H 20 9=1
  coefficient218 : A 21 8=9+H 19 7
  coefficient219 : A 21 9=13+2*L 18 10+L 19 10
  inlet218 : L 21 8=1

/-- The old nine-arm correlation becomes an exact inner carry. The two
outer carries L(18,10) and L(19,10) are still explicit, not selected. -/
theorem nine_depth_twelve_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (p : SeventeenZeroSuccessorProfile A L H)
    (nine : NineSuccessorPorts A L H) : NineDepthTwelvePorts A L H := by
  have ten_mod_zero : (9+1)%10=0 := by decide
  have high16 : H 16 11=(A 16 11+H 16 10)/10 := extra.high11 16 (by decide)
  have h1611 : H 16 11=1 := by
    simpa only [nine.coefficient1611,p.anchors.high1610] using high16
  have even16 : A 17 11=(A 16 11+L 16 11)%10+(A 16 12+H 16 11)%10 :=
    extra.even11 16 (by decide) (by decide)
  have row16 : A 17 11=(A 16 12+1)%10 := by
    simpa only [nine.coefficient1611,nine.inlet1611,h1611,ten_mod_zero,Nat.zero_add] using even16
  have low17 : L 17 10=(A 17 11+L 17 11)/10 := extra.low10 17 (by decide)
  rw [nine.inlet1710] at low17
  have bit1711 := (r.bounds 17 (by decide) 11).2.1
  have c1711 : A 17 11=9 := by omega
  have l1711 : L 17 11=1 := by omega
  have low1611 : L 16 11=(A 16 12+L 16 12)/10 := twelfth.low10 16 (by decide)
  rw [nine.inlet1611] at low1611
  have bound1612 := (r.bounds 16 (by decide) 12).1
  have bit1612 := (r.bounds 16 (by decide) 12).2.1
  have c1612 : A 16 12=18 := by omega
  have high1710 : H 17 10=(A 17 10+H 17 9)/10 :=
    r.high 17 (by decide) 10 (by decide) (by decide)
  have h1710 : H 17 10=0 := by
    simpa only [nine.coefficient1710,p.anchors.high179] using high1710
  have high17 : H 17 11=(A 17 11+H 17 10)/10 := extra.high11 17 (by decide)
  have h1711 : H 17 11=0 := by simpa only [c1711,h1710] using high17
  have odd17 : A 18 11=(A 17 11+L 17 11)%10+(A 17 11+H 17 10)%10 :=
    extra.odd11 17 (by decide) (by decide)
  have c1811 : A 18 11=9 := by simpa only [c1711,l1711,h1710] using odd17
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=0 := by
    simpa only [nine.coefficient1810,p.anchors.high189] using high1810
  have high18 : H 18 11=(A 18 11+H 18 10)/10 := extra.high11 18 (by decide)
  have h1811 : H 18 11=0 := by simpa only [c1811,h1810] using high18
  have low18 : L 18 10=(A 18 11+L 18 11)/10 := extra.low10 18 (by decide)
  rw [c1811] at low18
  have bit1811 := (r.bounds 18 (by decide) 11).2.1
  have l1811 : L 18 11=L 18 10 := by omega
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have even18 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  rw [nine.coefficient1810,c1811,h1810] at even18
  have c1910 : A 19 10=17+L 18 10 := by omega
  have low19 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have l199 : L 19 9=1 := by omega
  have c209 : A 20 9=17 := by simpa only [l199] using nine.coefficient209
  have c218 : A 21 8=9+H 19 7 := by simpa only [l199] using nine.coefficient218
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=0 := by
    simpa only [nine.coefficient199,p.anchors.high198] using high199
  have high1910 : H 19 10=(A 19 10+H 19 9)/10 :=
    r.high 19 (by decide) 10 (by decide) (by decide)
  have h1910 : H 19 10=1 := by omega
  have odd19 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  rw [c1910,h199] at odd19
  have c2010 : A 20 10=14+2*L 18 10+L 19 10 := by omega
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have low20 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have l209 : L 20 9=1 := by omega
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by simpa only [c209,p.anchors.high208] using high209
  have even20 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  rw [c209,l209,c2010,h209] at even20
  have c219 : A 21 9=13+2*L 18 10+L 19 10 := by omega
  have bit219 := (r.bounds 21 (by decide) 9).2.1
  have low21 : L 21 8=(A 21 9+L 21 9)/10 :=
    r.low 21 (by decide) 8 (by decide) (by decide)
  have l218 : L 21 8=1 := by omega
  exact ⟨c1612,h1611,c1711,l1711,h1710,h1711,c1811,l1811,h1810,h1811,
    c1910,l199,h199,h1910,c209,c2010,l209,h209,c218,c219,l218⟩

structure OriginalNinePorts (A L H : Nat → Nat → Nat) : Prop where
  coefficient1811 : A 18 11=9
  coefficient1911 : A 19 11=9
  inlet1811 : L 18 11=1
  inlet1911 : L 19 11=1
  high1811 : H 18 11=0
  high1911 : H 19 11=1

/-- Only the joint outer-carry choice is used here. No whole nine-arm
exclusion is inferred from this conditional six-port consequence. -/
theorem joint_one_seed {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (ports : NineDepthTwelvePorts A L H)
    (g : L 18 10=1) (h : L 19 10=1) : OriginalNinePorts A L H := by
  have ten_mod_zero : (9+1)%10=0 := by decide
  have l1811 : L 18 11=1 := ports.inlet1811.trans g
  have even18 : A 19 11=(A 18 11+L 18 11)%10+(A 18 12+H 18 11)%10 :=
    extra.even11 18 (by decide) (by decide)
  have step : A 19 11=A 18 12%10 := by
    simpa only [ports.coefficient1811,l1811,ports.high1811,ten_mod_zero,
      Nat.add_zero,Nat.zero_add] using even18
  have low19 : L 19 10=(A 19 11+L 19 11)/10 := extra.low10 19 (by decide)
  rw [h] at low19
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have c1911 : A 19 11=9 := by omega
  have l1911 : L 19 11=1 := by omega
  have high19 : H 19 11=(A 19 11+H 19 10)/10 := extra.high11 19 (by decide)
  have h1911 : H 19 11=1 := by simpa only [c1911,ports.high1910] using high19
  exact ⟨ports.coefficient1811,c1911,l1811,l1911,ports.high1811,h1911⟩

/-- The opposite normalized orientation uses the existing two actual
boundary theorems. No complemented Fields.Laws is manufactured. -/
theorem first228_no_normalized_original_nine_pair
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t k : Nat)
    (heven : t%2=0) (ho : origin t+1≤k) (hk : k<(Q 0).length)
    (a0 : normalizeCoefficient rotation (Fields.column (edge228 Q) t k)=9)
    (a1 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) k)=9)
    (l0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t k)=1)
    (l1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) k)=1)
    (h0 : normalizeInlet rotation (Fields.high (edge228 Q) t k)=0)
    (h1 : normalizeInlet rotation (Fields.high (edge228 Q) (t+1) k)=1) : False := by
  by_cases even : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos even] at a0 a1 l0 l1 h0 h1
    exact NinePairBoundary.first228_no_seed Q hQ t k heven ho hk ⟨a0,a1,l0,l1,h0,h1⟩
  · simp only [normalizeCoefficient,normalizeInlet,if_neg even] at a0 a1 l0 l1 h0 h1
    have laws := First228Fields.first228_column_laws Q hQ (t+2)
    have high0 := Physical.high_bound (edge228 Q) laws t k (by omega)
    have seed : NinePairDualPropagation.Seed (edge228 Q) t k := by
      constructor <;> omega
    exact NinePairDualBoundary.first228_no_seed Q hQ t k heven ho hk seed

structure PhysicalNineRefinement (A L H : Nat → Nat → Nat) : Prop where
  original : PhysicalNineProfile A L H
  ports : NineDepthTwelvePorts A L H
  outer_joint_excluded : ¬(L 18 10=1 ∧ L 19 10=1)

/-- Preserve the complete physical nine arm and add its forced carry
plus the exact excluded joint choice, under unchanged original hypotheses. -/
theorem first228_seventeen_zero_nine_refined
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
      RetainedSeventeenZeroProfile A L H ∧ PhysicalNineRefinement A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedSeventeenZeroProfile A L H ∧ PhysicalNineRefinement A L H
  have original := first228_seventeen_zero_nine Q hQ rotation t c hc heven ho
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
  have ports := nine_depth_twelve_ports r extra twelfth original.2.2.original original.2.2.nine
  have exclude : ¬(L 18 10=1 ∧ L 19 10=1) := by
    intro joint
    have seed := joint_one_seed r extra ports joint.1 joint.2
    have margin : origin (t+18)+1≤c-11 := by
      have bound := ho (t+18) (by omega) (by omega)
      omega
    apply first228_no_normalized_original_nine_pair Q hQ rotation (t+18) (c-11)
      (by omega) margin (by omega)
    · exact seed.coefficient1811
    · simpa only [A,Nat.add_assoc] using seed.coefficient1911
    · exact seed.inlet1811
    · simpa only [L,Nat.add_assoc] using seed.inlet1911
    · exact seed.high1811
    · simpa only [H,Nat.add_assoc] using seed.high1911
  exact ⟨original.1,original.2.1,⟨original.2.2,ports,exclude⟩⟩

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement.nine_depth_twelve_ports
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement.joint_one_seed
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement.first228_no_normalized_original_nine_pair
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement.first228_seventeen_zero_nine_refined
end UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement
