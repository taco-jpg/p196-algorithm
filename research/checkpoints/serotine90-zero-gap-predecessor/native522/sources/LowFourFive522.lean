import P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
import P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The low G3=4/5 branch is incompatible with the SAME growing Q3=2 predecessor.
The established input-band classification and reverse-one fifth lower bound
are reused; no fourth-profile enumeration or generic inverse is repeated. -/
namespace P196.Direct196Nongrowth.Earlier000LowFourFiveFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Exact original fourth profile for either low output four or five. -/
theorem low_four_five_fourth_profiles
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z)
    (hG : g = 4 ∨ g = 5) :
    FourthNineProfiles a b c g x y z ∧
    a = 12 ∧ b = 5 ∧ c = 12 ∧ x = 1 ∧ y = 1 ∧ g = 4 + z := by
  have hRef : RefinedFourthScalars g 0 3 9 := by
    refine Or.inl ⟨rfl, rfl, rfl, ?_⟩
    rcases hG with h4 | h5
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
  have hLink := terminal_fourth_upstream_link a b c g x y z 0 3 9 hP hRef
  have hA : a = 12 := hLink.2.2.1 hG
  have hKeep := hP
  rcases hP with ⟨ha, hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩
  rw [hA] at hUV
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 4 ≤ b ∧ b ≤ 5 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hC : 9 ≤ c ∧ c ≤ 12 := by omega
  have hNotNine : c ≠ 9 := by
    intro hNine
    have hZ : z = 1 := by omega
    rw [hNine, hZ] at hRG
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hRG
    rcases hG with h4 | h5 <;> omega
  have hCQ : c / 10 = 1 := by omega
  rw [hCQ] at hRG
  have hC12 : c = 12 := by
    rcases hG with h4 | h5 <;> omega
  have hB5 : b = 5 := by omega
  have hX : x = 1 := by omega
  have hY : y = 1 := by omega
  have hGValue : g = 4 + z := by omega
  exact ⟨hKeep, hA, hB5, hC12, hX, hY, hGValue⟩

/-- The delayed third coefficient at most two bounds the growing next fourth. -/
theorem growing_fourth_upper_of_third_at_most_two
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 ≤ 2) :
    nextColumns q K 4 ≤ 12 := by
  have h3 : 3 < K := by omega
  have h4 : 4 < K := by omega
  have hBit := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hDelay : extended q K (K - 4) = (q 3 + carry q (K - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 3 h3 hq.2.2.2.1
  have hEmit := folded_emission_overflow q K 4 h4 hGrow
  rw [hDelay] at hEmit
  have hSmall : q 3 + carry q (K - 4) < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hEmit
  omega

/-- Preserve the entire fourth contract and apply the established lower bound. -/
theorem physical_four_five_fifth_lower
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L) (hcU : carry u L = 0)
    (hFourth : FourthNineResult u L g3) (hG : g3 = 4 ∨ g3 = 5) :
    FourthNineResult u L g3 ∧ u 3 = 12 ∧ 14 ≤ u 4 := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hPorts : FourthNineProfiles (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  have hSelected := low_four_five_fourth_profiles (u 3) (v 3) (r 3) g3
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hG
  obtain ⟨_hOldPorts, hU3, _hV3, _hR3, hBackU4, hBackV4, _hGValue⟩ := hSelected
  have hLowU3 : carry u 3 = 0 := hFourth.2.2.2.2.2.1
  have hLowU4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    rw [hU3, hLowU3]
  have hLowU5 : carry u 5 = (u 4 + 1) / 10 := by
    change (u 4 + carry u 4) / 10 = (u 4 + 1) / 10
    rw [hLowU4]
  have hi : 4 < L := by omega
  have hA : 1 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hB : 1 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hAB : v 4 + 10 * ((u 4 + 1) / 10 + 1) =
      2 * u 4 + 1 + carry u (L - 5) := by
    have h := next_column_no_overflow u L 4 hi hu.2.2.2.1 hcU
    change v 4 + 10 * (carry u 5 + carry u (L - 4)) =
      2 * u 4 + carry u 4 + carry u (L - 1 - 4) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU5, hBackU4, hLowU4] using h
  have hx := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5)
  exact ⟨hFourth, hU3, reverse_one_fifth_lower
    (u 4) (v 4) (carry u (L - 5)) (carry v (L - 5)) hx hy hA hB hAB⟩

/-- The supplied SAME Q -> U growth map cannot meet both fifth-column bounds. -/
theorem physical_four_five_impossible
    (q u : Nat → Nat) (K L g3 : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowQ : carry q K = 1) (hFlatU : carry u L = 0)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ3 : q 3 = 2) (hFourth : FourthNineResult u L g3)
    (hG : g3 = 4 ∨ g3 = 5) : False := by
  have hLower := physical_four_five_fifth_lower u L g3 hu (by omega)
    hFlatU hFourth hG
  have hUpper := growing_fourth_upper_of_third_at_most_two q K hq hK
    hGrowQ (by simpa only [hQ3] using (Nat.le_refl 2))
  have hMap4 := hMap 4 (by omega)
  rw [hMap4] at hUpper
  have hBound := hLower.2.2
  omega

#print axioms low_four_five_fourth_profiles
#print axioms growing_fourth_upper_of_third_at_most_two
#print axioms physical_four_five_fifth_lower
#print axioms physical_four_five_impossible
end P196.Direct196Nongrowth.Earlier000LowFourFiveFifthObstruction
