import P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming

/-!
SOURCE_ONLY_UNCOMPILED.
The existing public triple classifier supplies the first three actual cells.
That source dependency aba7 remains native pending in its owner's separate lane.
Its growth exclusion reuses the accepted FiveTwoIncomingGrowth supplier.
Four additional nongrowing physical cells uniquely force the surviving first00
predecessor. All seven coefficients and all eight low/reflected carry cuts
belong to the same finite row. No actual occurrence or exclusion is claimed.
The private balance helper is byte-exact from source885a, originally from aba7.
Every specialized successor/subtraction expression is explicitly normalized.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem same_nongrowing_cell_balance
    (u : Nat → Nat) (U i : Nat) (hu : Admissible U u)
    (hi : i < U) (hNG : carry u U = 0) :
    carry u (i+1) = (u i + carry u i) / 10 ∧
    carry u (U-i) = (u i + carry u (U-(i+1))) / 10 ∧
    nextColumns u U i + 10 * (carry u (i+1) + carry u (U-i)) =
      2 * u i + carry u i + carry u (U-(i+1)) := by
  have hIndex : U-1-i = U-(i+1) := by omega
  obtain ⟨hLow, hHigh⟩ :=
    folded_carry_transition u U i hi hu.2.2.2.1
  have hEmit := next_column_no_overflow u U i hi hu.2.2.2.1 hNG
  rw [hIndex] at hHigh hEmit
  exact ⟨hLow, hHigh, hEmit⟩

theorem five_two_three_twelve_four_nine_four_incoming_profile
    (u t : Nat → Nat) (U T : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hT : 7 ≤ T)
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [5,2,3,12,4,9,4]) :
    7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,11,1,6,2,4,12] ∧
      [carry u 0,carry u 1,carry u 2,carry u 3,
        carry u 4,carry u 5,carry u 6,carry u 7] = [0,0,1,0,0,0,0,1] ∧
      [carry u U,carry u (U-1),carry u (U-2),carry u (U-3),
        carry u (U-4),carry u (U-5),carry u (U-6),carry u (U-7)] =
        [0,1,0,0,0,0,1,0] := by
  have h0 : t 0 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hHead
  have h1 : t 1 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hHead
  have h2 : t 2 = 3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hHead
  have h3 : t 3 = 12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hHead
  have h4 : t 4 = 4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hHead
  have h5 : t 5 = 9 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hHead
  have h6 : t 6 = 4 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hHead
  have hOld := five_leading_selected_triples_nongrowing
    u t U T hu hWidth hEdge (by omega) ⟨h0, Or.inl ⟨h1,h2⟩⟩
  have hUT := hOld.2.1
  have hNG := hOld.2.2.1
  have hUSeven : 7 ≤ U := by omega
  have hTrip := hOld.2.2.2
  unfold FiveLeadingSelectedTripleProfile at hTrip
  have hInitial : [u 0,u 1,u 2] = [2,11,1] ∧
      [carry u 0,carry u 1,carry u 2,carry u 3] = [0,0,1,0] ∧
      [carry u U,carry u (U-1),carry u (U-2),carry u (U-3)] = [0,1,0,0] := by
    rcases hTrip with hA | hB | hC
    · exact hA.2.2
    · have hx := hB.1
      omega
    · have hx := hC.1
      omega
  obtain ⟨hCoefficients,hLowPorts,hHighPorts⟩ := hInitial
  have hL3 : carry u 3 = 0 := by
    simpa using congrArg (fun xs : List Nat => xs.getD 3 0) hLowPorts
  have hH3 : carry u (U-3) = 0 := by
    simpa using congrArg (fun xs : List Nat => xs.getD 3 0) hHighPorts
  have b3 := hu.2.2.1 3 (by omega)
  have bL4 := carry_bounded u U hu.2.2.1 4 (by omega)
  have bH4 := carry_bounded u U hu.2.2.1 (U-4) (Nat.sub_le U 4)
  obtain ⟨hLow4,hHigh3,hEmit3⟩ :=
    same_nongrowing_cell_balance u U 3 hu (by omega) hNG
  change carry u 4 = (u 3 + carry u 3) / 10 at hLow4
  change carry u (U-3) = (u 3 + carry u (U-4)) / 10 at hHigh3
  change nextColumns u U 3 + 10 * (carry u 4 + carry u (U-3)) =
    2 * u 3 + carry u 3 + carry u (U-4) at hEmit3
  have hOut3 : nextColumns u U 3 = 12 := (hEdge 3 (by omega)).trans h3
  rw [hL3] at hLow4 hEmit3
  rw [hH3] at hHigh3 hEmit3
  rw [hOut3] at hEmit3
  have hCell3 : u 3 = 6 ∧ carry u 4 = 0 ∧
      carry u (U-4) = 0 := by omega
  obtain ⟨hu3,hL4,hH4⟩ := hCell3
  have b4 := hu.2.2.1 4 (by omega)
  have bL5 := carry_bounded u U hu.2.2.1 5 (by omega)
  have bH5 := carry_bounded u U hu.2.2.1 (U-5) (Nat.sub_le U 5)
  obtain ⟨hLow5,hHigh4,hEmit4⟩ :=
    same_nongrowing_cell_balance u U 4 hu (by omega) hNG
  change carry u 5 = (u 4 + carry u 4) / 10 at hLow5
  change carry u (U-4) = (u 4 + carry u (U-5)) / 10 at hHigh4
  change nextColumns u U 4 + 10 * (carry u 5 + carry u (U-4)) =
    2 * u 4 + carry u 4 + carry u (U-5) at hEmit4
  have hOut4 : nextColumns u U 4 = 4 := (hEdge 4 (by omega)).trans h4
  rw [hL4] at hLow5 hEmit4
  rw [hH4] at hHigh4 hEmit4
  rw [hOut4] at hEmit4
  have hCell4 : u 4 = 2 ∧ carry u 5 = 0 ∧
      carry u (U-5) = 0 := by omega
  obtain ⟨hu4,hL5,hH5⟩ := hCell4
  have b5 := hu.2.2.1 5 (by omega)
  have bL6 := carry_bounded u U hu.2.2.1 6 (by omega)
  have bH6 := carry_bounded u U hu.2.2.1 (U-6) (Nat.sub_le U 6)
  obtain ⟨hLow6,hHigh5,hEmit5⟩ :=
    same_nongrowing_cell_balance u U 5 hu (by omega) hNG
  change carry u 6 = (u 5 + carry u 5) / 10 at hLow6
  change carry u (U-5) = (u 5 + carry u (U-6)) / 10 at hHigh5
  change nextColumns u U 5 + 10 * (carry u 6 + carry u (U-5)) =
    2 * u 5 + carry u 5 + carry u (U-6) at hEmit5
  have hOut5 : nextColumns u U 5 = 9 := (hEdge 5 (by omega)).trans h5
  rw [hL5] at hLow6 hEmit5
  rw [hH5] at hHigh5 hEmit5
  rw [hOut5] at hEmit5
  have hCell5 : u 5 = 4 ∧ carry u 6 = 0 ∧
      carry u (U-6) = 1 := by omega
  obtain ⟨hu5,hL6,hH6⟩ := hCell5
  have b6 := hu.2.2.1 6 (by omega)
  have bL7 := carry_bounded u U hu.2.2.1 7 (by omega)
  have bH7 := carry_bounded u U hu.2.2.1 (U-7) (Nat.sub_le U 7)
  obtain ⟨hLow7,hHigh6,hEmit6⟩ :=
    same_nongrowing_cell_balance u U 6 hu (by omega) hNG
  change carry u 7 = (u 6 + carry u 6) / 10 at hLow7
  change carry u (U-6) = (u 6 + carry u (U-7)) / 10 at hHigh6
  change nextColumns u U 6 + 10 * (carry u 7 + carry u (U-6)) =
    2 * u 6 + carry u 6 + carry u (U-7) at hEmit6
  have hOut6 : nextColumns u U 6 = 4 := (hEdge 6 (by omega)).trans h6
  rw [hL6] at hLow7 hEmit6
  rw [hH6] at hHigh6 hEmit6
  rw [hOut6] at hEmit6
  have hCell6 : u 6 = 12 ∧ carry u 7 = 1 ∧
      carry u (U-7) = 0 := by omega
  obtain ⟨hu6,hL7,hH7⟩ := hCell6
  refine ⟨hUSeven,hUT,hNG,?_,?_,?_⟩
  · simpa [hu3,hu4,hu5,hu6] using
      congrArg (fun xs : List Nat => xs ++ [u 3,u 4,u 5,u 6]) hCoefficients
  · simpa [hL4,hL5,hL6,hL7] using
      congrArg (fun xs : List Nat =>
        xs ++ [carry u 4,carry u 5,carry u 6,carry u 7]) hLowPorts
  · simpa [hH4,hH5,hH6,hH7] using
      congrArg (fun xs : List Nat =>
        xs ++ [carry u (U-4),carry u (U-5),carry u (U-6),carry u (U-7)]) hHighPorts

#print axioms five_two_three_twelve_four_nine_four_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming
