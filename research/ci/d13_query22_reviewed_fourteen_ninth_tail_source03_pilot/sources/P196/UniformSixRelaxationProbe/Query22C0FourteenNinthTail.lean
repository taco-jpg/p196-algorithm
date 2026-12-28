import P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection

/-! The accepted selected temporal profile has incompatible row18 low-carry ports.
Its original profile gives L 18 9 = 1, while its selected coefficient gives
A 18 10 = 8. The actual low rule and the bit bound contradict those fields.
The public ninth-tail interface is retained by elimination of this impossible
branch; no later modular chain or additional physical premise is needed. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenNinthTail
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenTemporalSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure FourteenNinthTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenSelectedTemporalProfile A L H
  coefficient1910 : A 19 10=9
  inlet1910 : L 19 10=0
  coefficient2010 : A 20 10=18
  inlet209 : L 20 9=1
  coefficient219 : A 21 9=18
  inlet219 : L 21 9=1
  coefficient229 : A 22 9=18
  inlet228 : L 22 8=1
  coefficient238 : A 23 8=12
  inlet238 : L 23 8=1
  coefficient248 : A 24 8=5
  inlet247 : L 24 7=0
  coefficient257 : A 25 7=11
  inlet257 : L 25 7=1
  coefficient267 : A 26 7=3
  coefficient276 : A 27 6=12
  inlet276 : L 27 6=0
  coefficient286 : A 28 6=5
  inlet285 : L 28 5=0
  coefficient277 : A 27 7=5
  inlet277 : L 27 7=0
  coefficient287 : A 28 7=11
  inlet286 : L 28 6=1
  eighth_modes :
    (A 25 8=10 ∧ L 25 8=1 ∧ A 26 8=2 ∧ L 26 7=0) ∨
    (A 25 8=15 ∧ L 25 8=0 ∧ A 26 8=11 ∧ L 26 7=1)

/-- The selected M14 temporal profile cannot satisfy the actual low rule. -/
theorem fourteen_selected_temporal_profile_impossible {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenSelectedTemporalProfile A L H) :
    False := by
  have bit : L 18 10≤1 := (r.bounds 18 (by decide) 10).2.1
  have carry : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  rw [p.original.inlet189,p.coefficient1810] at carry
  have small : 8+L 18 10<10 := by
    clear r p carry
    omega
  rw [Nat.div_eq_of_lt small] at carry
  exact Nat.one_ne_zero carry

/-- Preserve the existing profile interface for the already excluded branch. -/
theorem fourteen_ninth_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenSelectedTemporalProfile A L H) :
    FourteenNinthTailProfile A L H := by
  exact (fourteen_selected_temporal_profile_impossible r p).elim

theorem first228_m14_ninth_tail
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fourteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=14) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
      FourteenNinthTailProfile A L H := by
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
  have profiles := first228_m14_temporal_selection
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenNinthTailProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_ninth_tail_core r profiles.2.2⟩


#print axioms UniformSixRelaxationProbe.Query22C0FourteenNinthTail.fourteen_selected_temporal_profile_impossible
#print axioms UniformSixRelaxationProbe.Query22C0FourteenNinthTail.fourteen_ninth_tail_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenNinthTail.first228_m14_ninth_tail
end UniformSixRelaxationProbe.Query22C0FourteenNinthTail
