import Std

/-! SOURCE_ONLY_UNCOMPILED.
New scalar consequences for the original G3=10,G4=8 branch.
The physical consumer must retain the SAME Q/U/V/R rows and actual carries. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem seven_same_base_delay_le_one
    (a p x y : Nat) (ha : a ≤ 18)
    (hp : p ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hReverse : x = (a + y) / 10)
    (hOutput : 7 = (a + p) % 10 + (7 + 9 * p + x) % 10) :
    (a + y) % 10 ≤ 1 := by
  have hpCases : p = 0 ∨ p = 1 := by omega
  have hxCases : x = 0 ∨ x = 1 := by omega
  rcases hpCases with hp0 | hp1
  · subst hp0
    rcases hxCases with hx0 | hx1
    · subst hx0
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMod] at hOutput
      omega
    · subst hx1
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hOutput
      omega
  · subst hp1
    rcases hxCases with hx0 | hx1
    · subst hx0
      simp only [Nat.mul_one, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hOutput
      omega
    · subst hx1
      simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hOutput
      omega

private theorem reverse_one_emits_six_seven
    (r g z : Nat) (hr : r ≤ 18) (hz : z ≤ 1)
    (hBack : 1 = (r + z) / 10)
    (hOutput : g = r % 10 + (r + z) % 10)
    (hCase : g = 6 ∨ g = 7) :
    r = 13 ∧ g = 6 + z := by
  have hr9 : 9 ≤ r := by omega
  by_cases hrEq : r = 9
  · have hzEq : z = 1 := by omega
    have hgEq : g = 9 := by
      simpa only [hrEq, hzEq, Nat.reduceAdd, Nat.reduceMod] using hOutput
    exfalso
    rcases hCase with hg6 | hg7 <;> omega
  · have hq : r / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div r 10
    have hm2 := Nat.mod_add_div (r + z) 10
    have hLinear : g + 20 = 2 * r + z := by omega
    rcases hCase with hg6 | hg7
    · constructor <;> omega
    · constructor <;> omega

private theorem reverse_one_emits_thirteen
    (v r y : Nat) (hv : v ≤ 18) (hy : y ≤ 1)
    (hBack : 1 = (v + y) / 10)
    (hOutput : r = v % 10 + (v + y) % 10) (hr : r = 13) :
    v = 16 ∧ y = 1 := by
  have hv9 : 9 ≤ v := by omega
  by_cases hvEq : v = 9
  · have hyEq : y = 1 := by omega
    have hrEq : r = 9 := by
      simpa only [hvEq, hyEq, Nat.reduceAdd, Nat.reduceMod] using hOutput
    exfalso
    omega
  · have hq : v / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div v 10
    have hm2 := Nat.mod_add_div (v + y) 10
    have hLinear : r + 20 = 2 * v + y := by omega
    constructor <;> omega

private theorem reverse_zero_emits_sixteen
    (u v x : Nat) (hx : x ≤ 1)
    (hBack : 0 = (u + x) / 10)
    (hOutput : v = (u + 1) % 10 + (u + x) % 10) (hv : v = 16) :
    u = 7 ∧ x = 1 := by
  have hu9 : u ≤ 9 := by omega
  by_cases huEq : u = 9
  · have hxEq : x = 0 := by omega
    have hvEq : v = 9 := by
      simpa only [huEq, hxEq, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hOutput
    exfalso
    omega
  · have hFirst : (u + 1) % 10 = u + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hSecond : (u + x) % 10 = u + x :=
      Nat.mod_eq_of_lt (by omega)
    rw [hFirst, hSecond] at hOutput
    constructor <;> omega

theorem zero_one_one_six_seven_ports
    (u v r g x y z : Nat) (hv : v ≤ 18) (hr : r ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUB : 0 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hRB : 1 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : g = r % 10 + (r + z) % 10)
    (hCase : g = 6 ∨ g = 7) :
    u = 7 ∧ v = 16 ∧ r = 13 ∧ x = 1 ∧ y = 1 ∧ g = 6 + z := by
  rcases reverse_one_emits_six_seven r g z hr hz hRB hRG hCase with
    ⟨hr13, hg⟩
  rcases reverse_one_emits_thirteen v r y hv hy hVB hVR hr13 with
    ⟨hv16, hy1⟩
  rcases reverse_zero_emits_sixteen u v x hx hUB hUV hv16 with
    ⟨hu7, hx1⟩
  exact ⟨hu7, hv16, hr13, hx1, hy1, hg⟩

theorem two_reverse_one_small_input
    (u v r x y : Nat) (hu : u ≤ 10)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hUB : 1 = (u + x) / 10)
    (hVB : 1 = (v + y) / 10)
    (hUV : v = u % 10 + (u + x) % 10)
    (hVR : r = (v + 1) % 10 + (v + y) % 10) :
    u = 9 ∧ v = 9 ∧ r = 0 ∧ x = 1 ∧ y = 1 := by
  have huLower : 9 ≤ u := by omega
  have hu9 : u = 9 := by
    by_cases hu10 : u = 10
    · have hMod : (10 + x) % 10 = x := by omega
      have hvx : v = x := by
        simpa only [hu10, Nat.reduceMod, hMod, Nat.zero_add] using hUV
      exfalso
      omega
    · omega
  have hx1 : x = 1 := by omega
  have hv9 : v = 9 := by
    simpa only [hu9, hx1, Nat.reduceAdd, Nat.reduceMod] using hUV
  have hy1 : y = 1 := by omega
  have hr0 : r = 0 := by
    simpa only [hv9, hy1, Nat.reduceAdd, Nat.reduceMod] using hVR
  exact ⟨hu9, hv9, hr0, hx1, hy1⟩

#print axioms seven_same_base_delay_le_one
#print axioms zero_one_one_six_seven_ports
#print axioms two_reverse_one_small_input
end P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar
