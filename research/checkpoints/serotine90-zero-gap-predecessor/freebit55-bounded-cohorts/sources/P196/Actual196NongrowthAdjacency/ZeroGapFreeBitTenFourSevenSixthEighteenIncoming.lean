import P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles

/-!
SOURCE_ONLY_NATIVE_PENDING.
This extension reuses the complete existing five-cell incoming profile.
For a growing predecessor its fifth input is7 or16, so its delayed
sixth output summand is at most8; the other summand is at most9.
Thus the SAME sixth output18 excludes growth.
The full edge, both widths, admissibility, both free bounded bits and all six outputs are explicit.
No actual196 occurrence or full18 original caller is asserted here.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem free_bit_sixth_eighteen_forces_nongrowing_predecessor
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hT : 7 ≤ T)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4 + 9 * a)
    (h2 : t 2 = 7 + 9 * b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9)
    (h5 : t 5 = 18) :
    7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      NongrowingTenFourSevenProfile u U a b := by
  obtain ⟨hUFive, hTFive, hCases⟩ :=
    ten_four_seven_earlier_incoming_profiles
      u t U T a b hu hWidth hEdge ha hb h0 h1 h2 h3 h4
  rcases hCases with ⟨hNG, hUT, hProfile⟩ | ⟨hG, hUT, hProfile⟩
  · exact ⟨by omega, hUT, hNG, hProfile⟩
  · exfalso
    have hUSix : 6 ≤ U := by omega
    unfold GrowingTenFourSevenFiveCellProfile at hProfile
    obtain ⟨ha0, hb0, r, s, e, z, hr, hs, he, hz,
      hCoefficients, hLowPorts, hHighPorts⟩ := hProfile
    have huFour : u 4 = 7 + 9 * e := by
      simpa using congrArg (fun xs : List Nat => xs.getD 4 0) hCoefficients
    have hHighFive : carry u (U-5) = z := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    have hReflectedIndex : U-1-4 = U-5 := by omega
    have hDelay := folded_delay_update u U 4 (by omega) hu.2.2.2.1
    change extended u U (U-5) =
      (u 4 + carry u (U-1-4)) % 10 at hDelay
    rw [hReflectedIndex, huFour, hHighFive] at hDelay
    have hDelayBound : (7 + 9 * e + z) % 10 ≤ 8 := by omega
    have hFirstSummand : (u 5 + carry u 5) % 10 < 10 :=
      Nat.mod_lt _ (by decide)
    have hEmission := folded_emission_overflow u U 5 (by omega) hG
    have hOutput : nextColumns u U 5 = 18 := (hEdge 5 (by omega)).trans h5
    rw [hOutput, hDelay] at hEmission
    omega

#print axioms free_bit_sixth_eighteen_forces_nongrowing_predecessor

end P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming
