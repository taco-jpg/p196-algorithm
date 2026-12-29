import P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar

/-! SOURCE_ONLY_UNCOMPILED.
The SAME G3=10,G4=8,G5=8 branch has reverse sixth state000.
Reuse the existing lower-two classifier with both original arms.
The terminal ordinary11 high17/18 observation is a distinct shifted case. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightScalar

open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

private theorem reverse_one_eight
    (r z : Nat) (hz : z ≤ 1)
    (hReverse : 1 = (r + z) / 10)
    (hOutput : 8 = r % 10 + (r + z) % 10) :
    r = 14 ∧ z = 0 := by
  have hR9 : 9 ≤ r := by omega
  by_cases hNine : r = 9
  · have hZOne : z = 1 := by omega
    have hBad : 8 = 9 := by
      simpa only [hNine, hZOne, Nat.reduceAdd, Nat.reduceMod] using hOutput
    omega
  · have hDiv : r / 10 = 1 := by omega
    have hMod := Nat.mod_add_div r 10
    have hModZ := Nat.mod_add_div (r + z) 10
    constructor <;> omega

theorem zero_one_one_eight_ports
    (u v r x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU : 0 = (u + x) / 10)
    (hV : 1 = (v + y) / 10)
    (hR : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : 8 = r % 10 + (r + z) % 10) :
    u = 8 ∧ v = 17 ∧ r = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hR14, hZ0⟩ := reverse_one_eight r z hz hR hRG
  have hV9 : 9 ≤ v := by omega
  have hNotNine : v ≠ 9 := by
    intro hNine
    have hYOne : y = 1 := by omega
    have hRNine : r = 9 := by
      simpa only [hNine, hYOne, Nat.reduceAdd, Nat.reduceMod] using hVR
    omega
  have hVDiv : v / 10 = 1 := by omega
  have hVLinear : r + 20 = 2 * v + y := by omega
  have hVY : v = 17 ∧ y = 0 := by constructor <;> omega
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
  have hUX : u = 8 ∧ x = 0 := by constructor <;> omega
  exact ⟨hUX.1, hVY.1, hR14, hUX.2, hVY.2, hZ0⟩

theorem zero_reverse_two_emits_nine
    (u v r g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hU2 : 2 ≤ u)
    (hUReverse : 0 = (u + x) / 10)
    (hVReverse : 0 = (v + y) / 10)
    (hRReverse : 0 = (r + z) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10)
    (hRG : g = (r + 1) % 10 + (r + z) % 10) :
    r = 9 ∧ z = 0 ∧ g = 9 := by
  have hOld := zero_reverse_lower_two u v r x y z hx hy hz
    hU2 hUReverse hVReverse hRReverse hUV hVR
  have hRZ : r = 9 ∧ z = 0 := by
    rcases hOld with hTwo | hFour
    · exact ⟨hTwo.2.2.1, hTwo.2.2.2.2.2⟩
    · exact ⟨hFour.2.2.1, hFour.2.2.2.2.2⟩
  have hG : g = 9 := by
    simpa only [hRZ.1, hRZ.2, Nat.add_zero, Nat.reduceAdd,
      Nat.reduceMod] using hRG
  exact ⟨hRZ.1, hRZ.2, hG⟩

theorem two_flat_one_high_values
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 17 ∨ e = 18)
    (hEB : b = (e + 1) % 10 + (e + x) % 10)
    (hBD : d = (b + 1) % 10 + (b + y) % 10) :
    11 ≤ d := by
  have hE17 : 17 ≤ e := by rcases hE with h | h <;> omega
  have hE18 : e ≤ 18 := by rcases hE with h | h <;> omega
  have hEOneDiv : (e + 1) / 10 = 1 := by omega
  have hEXDiv : (e + x) / 10 = 1 := by omega
  have hBLinear : b + 20 = 2 * e + 1 + x := by omega
  have hB15 : 15 ≤ b := by omega
  have hB18 : b ≤ 18 := by omega
  have hBOneDiv : (b + 1) / 10 = 1 := by omega
  have hBYDiv : (b + y) / 10 = 1 := by omega
  have hDLinear : d + 20 = 2 * b + 1 + y := by omega
  omega

#print axioms zero_one_one_eight_ports
#print axioms zero_reverse_two_emits_nine
#print axioms two_flat_one_high_values
end P196.Direct196Nongrowth.Earlier000TenEightEightScalar
