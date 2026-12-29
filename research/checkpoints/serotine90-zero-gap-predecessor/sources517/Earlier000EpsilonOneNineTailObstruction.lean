import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
The accepted SAME epsilon1 P -> H -> G history has an exact neutral-nine seed
at P index4. The generalized obstruction reuses the original B12 recurrence.
Its provider chain remains native pending until each original admission completes. -/
namespace P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open SevenColumnProjection
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

/-- The original output eleven fixes the SAME inner reverse carry. -/
theorem five_eleven_reverse_zero
    (b : Nat) (hb : b ≤ 1)
    (hEmit : 11 = (5 + 1) % 10 + (5 + b) % 10) : b = 0 := by
  have hSmall : 5 + b < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hEmit
  simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
  omega

/-- Only the supplied flat map at index4 is needed for the reverse-five port. -/
theorem fixed_flat_fifth_reverse_zero
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 5 ≤ L) (hFlat : carry q L = 0)
    (hPrefix : wordPrefix q 5 = [7,11,11,13,5])
    (hOut : nextColumns q L 4 = 11) :
    carry q (L - 5) = 0 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hPrefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hPrefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hPrefix
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hPrefix
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hPrefix
  change q 0 = 7 at h0
  change q 1 = 11 at h1
  change q 2 = 11 at h2
  change q 3 = 13 at h3
  change q 4 = 5 at h4
  have hLow4 : carry q 4 = 1 := by
    change (q 3 + (q 2 + (q 1 + (q 0 + 0) / 10) / 10) / 10) / 10 = 1
    rw [h0, h1, h2, h3]
  have hBound := carry_bounded q L ha.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hEmit : 11 = (5 + 1) % 10 + (5 + carry q (L - 5)) % 10 := by
    simpa only [hOut, h4, hLow4, Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow q L 4 (by omega) ha.2.2.2.1 hFlat
  exact five_eleven_reverse_zero (carry q (L - 5)) hBound hEmit

/-- The complete accepted SAME-H/P history contradicts the index4 neutral seed. -/
theorem actual_zero_theta_epsilon_one_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) : False := by
  have hOld := actual_zero_theta_epsilon_one_growing_history t L d hL hd hPorts
  obtain ⟨e, K, hFixed, p, J, hp, haP, hJK, hJ5,
    hWidthP, hMapP, hGrowP, hPPorts⟩ := hOld.2
  obtain ⟨hC0, hLast, hLowG5, hG5, hNo, hH5⟩ := hFixed
  obtain ⟨he, hKL, hWidthH, hMapH, hFlatH, hNo4, hH3⟩ := hC0.1
  have haH : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hG4 := congrArg (fun xs : List Nat => xs.getD 4 0) hG5
  change columnSum d L 4 = 11 at hG4
  have hOutput : nextColumns (columnSum e K) K 4 = 11 :=
    (hMapH 4 (by omega)).trans hG4
  have hBackH5 := fixed_flat_fifth_reverse_zero (columnSum e K) K haH
    (by omega) hFlatH hH5 hOutput
  rcases hPPorts with ⟨hPrefixP, hLowP1, hBackP1, hBackP2,
    hLowP2, hLowP3, hBackP3, hLowP4, hBackP4, hLowP5, hBackP5⟩
  have hP0 := congrArg (fun xs : List Nat => xs.getD 0 0) hPrefixP
  have hP4 := congrArg (fun xs : List Nat => xs.getD 4 0) hPrefixP
  change columnSum p J 0 = 16 at hP0
  change columnSum p J 4 = 9 at hP4
  have hHead : columnSum p J 0 ≠ 9 := by
    rw [hP0]
    decide
  exact growing_nine_tail_from_index (columnSum p J) (columnSum e K)
    J K 4 haP haH hJK.symm (by omega) hGrowP hMapP
    hHead hP4 hLowP5 hBackP5 hBackH5

#print axioms five_eleven_reverse_zero
#print axioms fixed_flat_fifth_reverse_zero
#print axioms actual_zero_theta_epsilon_one_impossible
end P196.Direct196Nongrowth.Earlier000EpsilonOneNineTailObstruction
