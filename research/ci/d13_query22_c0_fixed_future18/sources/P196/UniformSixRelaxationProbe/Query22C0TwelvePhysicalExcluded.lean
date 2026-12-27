import P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve
import P196.UniformSixRelaxationProbe.NinePairDualBoundary

/-! The M12/b1/c0 branch is impossible in an actual First228 window
with its original normalized observations and explicit depth margin.
Both rotation cases use genuine physical boundary theorems. No
complemented Fields.Laws, finite-witness realization or entry is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- Denormalize the six actual facts, with explicit original bit bounds.
Even rotation uses the new dual boundary; odd rotation reuses the
previously established original nine-pair boundary unchanged. -/
theorem first228_no_normalized_nine_pair
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t k : Nat)
    (heven : t%2=0) (ho : origin t+1≤k) (hk : k<(Q 0).length)
    (a0 : normalizeCoefficient rotation (Fields.column (edge228 Q) t k)=9)
    (a1 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) k)=9)
    (l0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t k)=0)
    (l1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) k)=0)
    (h0 : normalizeInlet rotation (Fields.high (edge228 Q) t k)=1)
    (h1 : normalizeInlet rotation (Fields.high (edge228 Q) (t+1) k)=0) : False := by
  by_cases even : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos even] at a0 a1 l0 l1 h0 h1
    have seed : NinePairDualPropagation.Seed (edge228 Q) t k :=
      ⟨a0,a1,l0,l1,h0,h1⟩
    exact NinePairDualBoundary.first228_no_seed Q hQ t k heven ho hk seed
  · simp only [normalizeCoefficient,normalizeInlet,if_neg even] at a0 a1 l0 l1 h0 h1
    have laws := First228Fields.first228_column_laws Q hQ (t+2)
    have low0 := Physical.inlet_bound (edge228 Q) laws t k (by omega)
    have low1 := Physical.inlet_bound (edge228 Q) laws (t+1) k (by omega)
    have high1 := Physical.high_bound (edge228 Q) laws (t+1) k (by omega)
    have seed : NinePairPropagation.Seed (edge228 Q) t k := by
      constructor <;> omega
    exact NinePairBoundary.first228_no_seed Q hQ t k heven ho hk seed

/-- A genuine same-array physical exclusion. The original three observed
laps and inlets remain explicit, and the thirteen-column origin margin
supplies the actual twelfth-depth laws. This is not a First228 witness. -/
theorem first228_m12_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    ¬(normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=12 ∧
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1 ∧
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-8))=0) := by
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
  have profiles := observed_depth_twelve_profile r extra twelfth values inlets
  intro selected
  change A 14 11=12 ∧ L 18 7=1 ∧ L 18 8=0 at selected
  have p := profiles.2.twelve selected.1 selected.2.1 selected.2.2
  have margin : origin (t+12)+1≤c-12 := by
    have bound := ho (t+12) (by omega) (by omega)
    omega
  apply first228_no_normalized_nine_pair Q hQ rotation (t+12) (c-12)
    (by omega) margin (by omega)
  · exact p.coefficient1212
  · simpa only [A,Nat.add_assoc] using p.coefficient1312
  · exact p.inlet1212
  · simpa only [L,Nat.add_assoc] using p.inlet1312
  · exact p.high1212
  · simpa only [H,Nat.add_assoc] using p.high1312

#print axioms UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded.first228_no_normalized_nine_pair
#print axioms UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded.first228_m12_excluded
end UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded
