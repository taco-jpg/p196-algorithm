import P196.Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore

/-!
The genuine growing A->B equation at the SAME large-Z departure.
No fresh CoupledRows premise will be added to an original29 caller.
The next-before-first-high guard remains explicit.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore

set_option autoImplicit false
set_option Elab.async false

/-- Full current/next information used to reject the E7 branch.
Both reflected-A orientations remain explicit. -/
def EightNinePhysicalRows (A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  A i = 8 ∧ A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
  B (i + 1) = 17 + backCarry A V (i + 1) ∧
  backCarry B U (i + 1) = 1 ∧ E i = 8 ∧ G i = 17 ∧
  ((B (i + 1) = 17 ∧ backCarry A V (i + 1) = 0 ∧
      backCarry A V (i + 1 + 1) = 0) ∨
    (B (i + 1) = 18 ∧ backCarry A V (i + 1) = 1 ∧
      backCarry A V (i + 1 + 1) = 1))

theorem eight_nine_physical_rows
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hRoom : i + 1 < V) (hA8 : A i = 8) (hANine : A (i + 1) = 9) :
    EightNinePhysicalRows A B G E V U i := by
  have hWidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hAfter : carry A (i + 1 + 1) = 0 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = 0
    simp only [hANine, hD.incoming_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hMap := hC.incoming_columns (i + 1) (by omega)
  have hGrow := next_column_overflow_interior A V (i + 1)
    (by omega) hRoom ha.2.2.2.1 hC.incoming_growing
  have hOuter : V - (i + 1) + 1 = V - i := by omega
  have hBalance :
      B (i + 1) + 10 * (carry A (i + 1 + 1) + backCarry A V i) =
        A (i + 1) + A i + carry A (i + 1) + backCarry A V (i + 1) := by
    simpa only [hMap, backCarry, hOuter, Nat.add_sub_cancel] using hGrow
  rw [hAfter, hD.incoming_cut.back, hANine, hA8,
    hD.incoming_next_low] at hBalance
  have ha1 := backCarry_bounded A V (i + 1) ha.2.2.1
  have ha2 := backCarry_bounded A V (i + 1 + 1) ha.2.2.1
  have hb2 := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have hBValue : B (i + 1) = 17 + backCarry A V (i + 1) := by omega
  have hAReflect := (folded_carry_transition A V (i + 1)
    hRoom ha.2.2.2.1).2
  have hAIndex : V - (i + 1 + 1) = V - 1 - (i + 1) := by omega
  have hAEquation : backCarry A V (i + 1) =
      (A (i + 1) + backCarry A V (i + 1 + 1)) / 10 := by
    simpa only [backCarry, hAIndex] using hAReflect
  rw [hANine] at hAEquation
  have hBReflect := (folded_carry_transition B U (i + 1)
    (by omega) hb.2.2.2.1).2
  have hBIndex : U - (i + 1 + 1) = U - 1 - (i + 1) := by omega
  have hBEquation : backCarry B U (i + 1) =
      (B (i + 1) + backCarry B U (i + 1 + 1)) / 10 := by
    simpa only [backCarry, hBIndex] using hBReflect
  have hBBack : backCarry B U (i + 1) = 1 := by omega
  have hEmit := hD.emitted_balance
  have hMiddle := hD.exit.middle_balance
  have hE8 : E i = 8 := by omega
  have hG17 : G i = 17 := by omega
  unfold EightNinePhysicalRows
  refine ⟨hA8, hANine, hAfter, hBValue, hBBack, hE8, hG17, ?_⟩
  by_cases hZero : backCarry A V (i + 1) = 0
  · exact Or.inl ⟨by omega, hZero, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- CoupledRows is explicit in the raw theorem. The Actual attachment
derives it from the unchanged caller through its existing public supplier. -/
theorem large_endpoint_eight_physical
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hGap : j + 1 < m) (hA8 : A j = 8) :
    EightNinePhysicalRows A B G E V U j := by
  have hNext := large_endpoint_next_before_high S P Q Z Y A B G E
    K m V U j hRows hFirst hClass hRetained hLarge hGap
  rcases hNext with ⟨_edge, _column, _odd, _four, _one, _two,
    _three, _fourE, hEight⟩
  have hANine := (hEight hA8).2
  have hmK := hFirst.valid
  exact eight_nine_physical_rows A B G E V U j hC hRetained.1
    (by omega) hA8 hANine

/-- E7 is confined to the untouched first-high equality boundary.
No conclusion about that boundary is asserted here. -/
theorem large_endpoint_seven_is_first_high
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hSeven : E j = 7) : m = j + 1 := by
  by_cases hGap : j + 1 < m
  · have hD := hRetained.1
    have hEmit := hD.emitted_balance
    have hBit := hD.exit.source_next_back_bound
    have hA8 : A j = 8 := by omega
    have hPhysical := large_endpoint_eight_physical S P Q Z Y A B G E
      K m V U j hRows hFirst hC hVK hClass hRetained hLarge hGap hA8
    rcases hPhysical with ⟨_a, _an, _al, _bv, _bb, hE8, _g, _cases⟩
    omega
  · have hjm := hClass.2.1
    omega

#print axioms EightNinePhysicalRows
#print axioms eight_nine_physical_rows
#print axioms large_endpoint_eight_physical
#print axioms large_endpoint_seven_is_first_high

end Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore
