import P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar

/-! SOURCE_ONLY_UNCOMPILED.
The G8 next output15 forces three inward carries1.
Reuse the existing small-input classifier after excluding only its new
boundary u=11. No finite enumeration or native evaluation is used. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar

open P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

private theorem reverse_one_large_linear
    (a z g : Nat) (hz : z ≤ 1) (hG : 10 ≤ g)
    (hReverse : 1 = (a + z) / 10)
    (hOutput : g = a % 10 + (a + z) % 10) :
    g + 20 = 2 * a + z := by
  have hA9 : 9 ≤ a := by omega
  by_cases hA10 : 10 ≤ a
  · have hDiv : a / 10 = 1 := by omega
    omega
  · have hANine : a = 9 := by omega
    have hZOne : z = 1 := by omega
    have hGNine : g = 9 := by
      simpa only [hANine, hZOne, Nat.reduceAdd, Nat.reduceMod] using hOutput
    omega

theorem zero_one_one_fifteen_ports
    (u v r x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (u + x) / 10)
    (hV : 1 = (v + y) / 10)
    (hR : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : 15 = r % 10 + (r + z) % 10) :
    u = 8 ∧ v = 18 ∧ r = 17 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  have hRLinear := reverse_one_large_linear r z 15 hz (by decide) hR hRG
  have hRZ : r = 17 ∧ z = 1 := by omega
  have hVOutput : 17 = v % 10 + (v + y) % 10 := by
    simpa only [hRZ.1] using hVR
  have hVLinear := reverse_one_large_linear v y 17 hy (by decide) hV hVOutput
  have hVY : v = 18 ∧ y = 1 := by omega
  have hU9 : u ≤ 9 := by omega
  have hU8 : u ≤ 8 := by
    by_cases h : u ≤ 8
    · exact h
    · have hUNine : u = 9 := by omega
      have hXZero : x = 0 := by omega
      have hVNine : v = 9 := by
        simpa only [hUNine, hXZero, Nat.add_zero, Nat.reduceAdd,
          Nat.reduceMod] using hUV
      omega
  have hULinear : v = 2 * u + 1 + x := by omega
  have hUX : u = 8 ∧ x = 1 := by omega
  exact ⟨hUX.1, hVY.1, hRZ.1, hUX.2, hVY.2, hRZ.2⟩

private theorem two_reverse_one_eleven_upper
    (u v x y : Nat) (hu : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hVB : 1 = (v + y) / 10)
    (hUV : v = u % 10 + (u + x) % 10) :
    u ≤ 10 := by
  by_cases h : u ≤ 10
  · exact h
  · have hUEleven : u = 11 := by omega
    have hVSmall : v = 2 + x := by omega
    omega

theorem three_reverse_one_small_input_impossible
    (u v r x y z : Nat) (hu : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUB : 1 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hRB : 1 = (r + z) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10) : False := by
  have hU10 := two_reverse_one_eleven_upper u v x y hu hx hy hVB hUV
  have hOld := two_reverse_one_small_input u v r x y
    hU10 hx hy hUB hVB hUV hVR
  have hRZero : r = 0 := hOld.2.2.1
  omega

#print axioms zero_one_one_fifteen_ports
#print axioms three_reverse_one_small_input_impossible
end P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar
