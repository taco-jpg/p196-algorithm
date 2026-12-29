import P196.Direct196Nongrowth.Earlier000Terminal100FifteenExcluded
import P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenExcluded

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The original22 terminal inputs exclude D2=1. Under that assumption, the
existing Two theorem supplies G3=15 or G3=16 on its SAME original tuple.
Both alternatives meet their existing actual exclusions. No D4, mode,
age, width, or predecessor assumption is added. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100SecondNeOne
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthTwo
open P196.Direct196Nongrowth.Earlier000Terminal100FifteenExcluded
open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual196000_terminal100_second_ne_one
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
    columnSum d Z 2 ≠ 1 := by
  intro hDOne
  have hTwo := actual196000_terminal100_twelve_fifth_two
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  obtain ⟨_a, _K, _e, _J, _b, _H, _hInherited, hTwoLink⟩ := hTwo.2
  rcases (hTwoLink hDOne).1 with hFifteen | hSixteen
  · exact (actual196000_terminal100_fifteen_excluded
      T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3) hFifteen
  · exact (actual196000_terminal100_high_sixteen_excluded
      T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3).2 hSixteen

#print axioms actual196000_terminal100_second_ne_one
end P196.Direct196Nongrowth.Earlier000Terminal100SecondNeOne
