import P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules

/-! Eighteen source/target rows from two accepted twelve-row collectors.
The temporal offsets are exactly 0 and 6. The same A/L/H functions occur
in both windows; source bounds retain every natural depth. The final row
has no imposed port bounds or port observations. -/
namespace UniformSixRelaxationProbe.EvenFourSixEighteenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Glue the same stencil at temporal offsets zero and six. -/
theorem rules_of_twelve_windows (A L H : Nat → Nat → Nat)
    (r0 : EvenSeventeenTwelveLowOneTurn.Rules A L H)
    (r6 : EvenSeventeenTwelveLowOneTurn.Rules
      (fun i d => A (6+i) d) (fun i d => L (6+i) d)
      (fun i d => H (6+i) d)) : Rules A L H := by
  constructor
  · intro i hi d
    by_cases h0 : i≤10
    · exact r0.bounds i h0 d
    · have h6 : i-6≤10 := by omega
      have hs : 6+(i-6)=i := by omega
      simpa only [hs] using r6.bounds (i-6) h6 d
  · intro i hi d hd hd5
    by_cases h0 : i≤10
    · exact r0.low i h0 d hd hd5
    · have h6 : i-6≤10 := by omega
      have hs : 6+(i-6)=i := by omega
      simpa only [hs] using r6.low (i-6) h6 d hd hd5
  · intro i hi d hd hd6
    by_cases h0 : i≤10
    · exact r0.high i h0 d hd hd6
    · have h6 : i-6≤10 := by omega
      have hs : 6+(i-6)=i := by omega
      simpa only [hs] using r6.high (i-6) h6 d hd hd6
  · intro i hi he d hd hd6
    by_cases h0 : i≤10
    · exact r0.even i h0 he d hd hd6
    · have h6 : i-6≤10 := by omega
      have hp : (i-6)%2=0 := by omega
      have hs : 6+(i-6)=i := by omega
      have hn : 6+(i-6+1)=i+1 := by omega
      simpa only [hs,hn] using r6.even (i-6) h6 hp d hd hd6
  · intro i hi he d hd hd6
    by_cases h0 : i≤9
    · exact r0.odd i h0 he d hd hd6
    · have h6 : i-6≤9 := by omega
      have hp : (i-6)%2=1 := by omega
      have hs : 6+(i-6)=i := by omega
      have hn : 6+(i-6+1)=i+1 := by omega
      simpa only [hs,hn] using r6.odd (i-6) h6 hp d hd hd6

/-- Same-field physical collector. Target row seventeen may equal T. -/
theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  apply rules_of_twelve_windows
  · exact EvenSeventeenTwelveLowOneTurn.fields_rules E h t c
      (by omega) hc heven
      (by intro u hu hv; exact ho u hu (by omega))
  · have r6 := EvenSeventeenTwelveLowOneTurn.fields_rules E h (t+6) c
      (by omega) hc (by omega)
      (by intro u hu hv; exact ho u (by omega) (by omega))
    simpa only [Nat.add_assoc] using r6

/-- A single fixed rotation is applied to both accepted collector windows. -/
theorem fields_normalized_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c) :
    Rules
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  have r0 := EvenSeventeenTwelveLowOneTurn.fields_rules E h t c
    (by omega) hc heven
    (by intro u hu hv; exact ho u hu (by omega))
  have r6 := EvenSeventeenTwelveLowOneTurn.fields_rules E h (t+6) c
    (by omega) hc (by omega)
    (by intro u hu hv; exact ho u (by omega) (by omega))
  apply rules_of_twelve_windows
  · exact EvenSeventeenTwelveLowOneTurn.normalized_rules _ _ _ r0 rotation
  · simpa only [Nat.add_assoc] using
      (EvenSeventeenTwelveLowOneTurn.normalized_rules _ _ _ r6 rotation)

#print axioms rules_of_twelve_windows
#print axioms fields_rules
#print axioms fields_normalized_rules
end UniformSixRelaxationProbe.EvenFourSixEighteenTurn
