import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection

/-! The preserved generic M14 temporal profile contradicts its actual
row18 ninth-depth low-carry equation. The public tail profile and core
contract are retained, while unused downstream arithmetic is removed.
The scalar contradiction uses only the inlet equation and one bit bound. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenTemporalSelection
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

private theorem selected_low_port_impossible
    (b : Nat) (bit : b≤1) (low : 1=(8+b)/10) : False := by
  omega

/-- The selected temporal coefficient and its retained inlet violate
the existing row18 ninth-depth low-carry law. -/
theorem fourteen_selected_temporal_profile_impossible {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenSelectedTemporalProfile A L H) :
    False := by
  have low : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have bit : L 18 10≤1 := (r.bounds 18 (by decide) 10).2.1
  rw [p.original.inlet189,p.coefficient1810] at low
  exact selected_low_port_impossible (L 18 10) bit low

/-- Preserve the complete tail interface using the actual contradiction
already present in its selected temporal parent. -/
theorem fourteen_ninth_tail_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenSelectedTemporalProfile A L H) :
    FourteenNinthTailProfile A L H := by
  exact False.elim (fourteen_selected_temporal_profile_impossible r p)

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail.fourteen_selected_temporal_profile_impossible
#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail.fourteen_ninth_tail_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail
