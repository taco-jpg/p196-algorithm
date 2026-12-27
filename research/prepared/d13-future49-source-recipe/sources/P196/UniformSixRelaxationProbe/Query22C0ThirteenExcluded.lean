import P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded
import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau
import P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound
import P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion

/-! Exclude both actual M13 carry arms by composition of the complete profiles.
The zero arm uses the explicitly supplied twelfth-depth boundary. Therefore
the physical endpoint requires origin+13 on the original 35-step window. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
open Query22C0ThirteenZeroLateBridge Query22C0ThirteenOneExcluded
open Query22C0ThirteenZeroNinePlateau Query22C0NinePlateauNextBound
open Query22C0LateSevenPost20Exclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem thirteen_zero_excluded_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H) (p : ThirteenZeroLateProfile A L H) : False := by
  have plateau := thirteen_zero_nine_plateau_core r extra p
  have next := nine_plateau_next_bound r extra twelfth
    ⟨plateau.coefficient1911,plateau.inlet1911,plateau.high1911,
      plateau.coefficient2011,plateau.inlet2011,plateau.high2011⟩
  exact late_seven_nine_corner_excluded r extra p.late p.seven
    plateau.coefficient217 plateau.coefficient209 p.high208
    plateau.inlet209 plateau.coefficient2010 plateau.inlet2010
    plateau.coefficient2011 next.2.2

structure RetainedThirteenExcluded (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedThirteenZeroSelection A L H
  excluded : L 18 7=1 → L 18 8=0 → A 14 11≠13

/-- The complete prior observed and retained profiles survive. Only the M13
branch under the original first/second inlet selection is excluded. -/
theorem first228_thirteen_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedThirteenExcluded A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have ho12 : ∀ u, t≤u → u≤t+35 → origin u+12≤c := by
    intro u hu hv
    have bound := ho u hu hv
    omega
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven ho12
  have twelfth : TwelfthBoundary A L H :=
    fields_twelfth_boundary E laws rotation t c (Nat.le_refl _) hc heven ho
  have old := first228_thirteen_zero_selection
    Q hQ rotation t c hc heven ho12 values inlets
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedThirteenExcluded A L H
  refine ⟨old.1,{original := old.2,excluded := ?_}⟩
  intro first second thirteen
  have zero : L 17 9=0 := old.2.zero_forced thirteen first second
  have profile : ThirteenZeroLateProfile A L H :=
    old.2.original.original.zero_late thirteen first second zero
  exact thirteen_zero_excluded_core r extra twelfth profile

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenExcluded.thirteen_zero_excluded_core
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenExcluded.first228_thirteen_excluded
end UniformSixRelaxationProbe.Query22C0ThirteenExcluded
