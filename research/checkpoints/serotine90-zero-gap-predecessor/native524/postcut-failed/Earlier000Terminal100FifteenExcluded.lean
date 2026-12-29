import Lean
import P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
import P196.Direct196Nongrowth.Earlier000S12SixteenSixthSeventeen
import P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction

/-! SOURCE_ONLY_UNCOMPILED. Original22 inputs; SAME ancestor chain; G15 is excluded. G16 remains open. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100FifteenExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineSecondPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineCorrelatedFourth
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
open P196.Direct196Nongrowth.Earlier000Terminal100UpstreamFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
open P196.Direct196Nongrowth.Earlier000FifteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthAncestors
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTen
open P196.Direct196Nongrowth.Earlier000Terminal100HighThirteenExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourteenExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 600000
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthFour
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTwelve

open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthThree
open P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta

open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
open P196.Direct196Nongrowth.Earlier000S12SixteenSixthSeventeen
open P196.Direct196Nongrowth.Earlier000SixteenSeventeenUpperObstruction

local macro "RefinedFifteenSecondOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
    `P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth.refined_fifteen_second_one))

theorem actual196000_terminal100_fifteen_excluded
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hD2 : columnSum d Z 2 ≤ 9) 
    (hD3 : columnSum d Z 3 ≤ 9) :
    columnSum g W 3 ≠ 15 := by
  have hTwo := actual196000_terminal100_twelve_fifth_two
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hFifteen := actual196000_terminal100_fifteen_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  intro hG15
  have hRefined := hFifteen.1.1.1.1
  have hDOne : columnSum d Z 2 = 1 := RefinedFifteenSecondOne
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hRefined.2 hG15
  obtain ⟨a, K, e, J, b, H, hInherited, hTwoLink⟩ := hTwo.2
  have hOriginal := hInherited.1.1.1.1.1
  have hS12 : columnSum e J 3 = 12 := by
    rcases (hInherited.1.1.1.2 hDOne).2.2 with h13 | hHigh
    · have hBad := h13.2.2.2.1
      omega
    · exact hHigh.1
  have hBoundary := hInherited.1.1.1.1.2.2.2 hS12
  obtain ⟨_hCases, hB11, _hNe10, _hNe12, _hNe14, _hProfiles,
    _hValues, hG15Link, _hB15⟩ := hTwoLink hDOne
  obtain ⟨_hU4Link, hQ4, hS4, hB16, _hBackS5, _hBackQ4⟩ := hG15Link hG15
  obtain ⟨ha, he, hb, hHistory, _hAncestor, hAge, hH6, hJH,
    hGrowB, hMapB, _hIterB, _hWholeB, _hTail⟩ := hOriginal
  have hAgeB : 2 ≤ T - 9 := by omega
  have hB17 := (actual196_s12_sixteen_sixth_seventeen
    (T - 9) H 1 b hAgeB hH6 (by decide) hb hGrowB.2.2.1
    (by simpa only [Nat.reduceMul, Nat.reduceAdd] using hB11)
    hBoundary.1 hBoundary.2.1).2 hB16
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIterSQ, _hWholeSQ, hQ, hS⟩ := hHistory
  let u := columnSum p L
  let v := nextColumns u L
  have haB : Admissible H (columnSum b H) := canonical_admissible _ _ _ hb
  have haS : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have haQ : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have haU : Admissible L u := canonical_admissible _ _ _ hp
  have haV : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L haU
  have hPorts := (hFifteen.1.2 hDOne).1
  have hU3 : u 3 = 14 := by
    rcases hPorts with h13 | h14 | h15 | h16
    · have hBad := h13.2.2.2.1
      omega
    · exact h14.1
    · exact h15.1
    · exact h16.1
  obtain ⟨_hEq, hU4, _hV4, _hR4, _hBackU5, hBackV5,
    _hG4, _hGCase⟩ := hFifteen.2 hG15
  have hLowU4 : carry u 4 = 1 := by
    have hc := carry_bounded u L haU.2.2.1 3 (by omega)
    change (u 3 + carry u 3) / 10 = 1
    rw [hU3]
    omega
  have hLowU5 : carry u 5 = 1 := by
    change (u 4 + carry u 4) / 10 = 1
    rw [hU4, hLowU4]
    decide
  exact physical_sixteen_seventeen_upper_impossible
    (columnSum b H) (columnSum e J) (columnSum a K) u v H J K L L
    haB haS haQ haU haV hH6 (by omega) (by omega) (by omega) (by omega)
    hGrowB.1 hS.1 hQ.1 hcU
    (hMapB 5 (by omega)) (hMapS 5 (by omega)) (hMapQ 5 (by omega)) rfl
    hB16 hS4 hQ4 hB17 hLowU5 hBackV5

#print axioms actual196000_terminal100_fifteen_excluded
end P196.Direct196Nongrowth.Earlier000Terminal100FifteenExcluded
