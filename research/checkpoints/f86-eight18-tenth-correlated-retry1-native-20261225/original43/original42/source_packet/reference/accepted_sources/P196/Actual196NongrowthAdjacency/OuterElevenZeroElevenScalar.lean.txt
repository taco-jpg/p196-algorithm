import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-! SOURCE_ONLY. Q-third11 fixes actual third high carries000.
This is distinct from the zero/third7 fourth carry100. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenScalar
open OuterElevenThirdColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem zero_eleven_third_tuple (x y v hn kn jn : Nat)
    (hd : ThirdData 7 15 10 1 0 0 x y v 11 hn kn jn) :
    x = 11 ∧ y = 2 ∧ v = 5 ∧ hn = 0 ∧ kn = 0 ∧ jn = 0 := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  have hy9 : y ≤ 9 := by omega
  have hv9 : v ≤ 9 := by omega
  have hy8 : y ≤ 8 := by
    by_cases hgood : y ≤ 8
    · exact hgood
    · have hy_eq : y = 9 := by omega
      have hkn_eq : kn = 0 := by omega
      simp only [hy_eq, hkn_eq] at hev
      omega
  have hv8 : v ≤ 8 := by
    by_cases hgood : v ≤ 8
    · exact hgood
    · have hv_eq : v = 9 := by omega
      have hjn_eq : jn = 0 := by omega
      simp only [hv_eq, hjn_eq] at hew
      omega
  have hx10 : 10 ≤ x := by
    by_cases hgood : 10 ≤ x
    · exact hgood
    · have hx_eq : x = 9 := by omega
      have hhn_eq : hn = 1 := by omega
      simp only [hx_eq, hhn_eq] at hey
      omega
  have hxm : x % 10 = x - 10 := by omega
  have hxnm : (x + hn) % 10 = x + hn - 10 := by omega
  have hym : (y + 1) % 10 = y + 1 := by omega
  have hynm : (y + kn) % 10 = y + kn := by omega
  have hvm : (v + 1) % 10 = v + 1 := by omega
  have hvnm : (v + jn) % 10 = v + jn := by omega
  change y = x % 10 + (x + hn) % 10 at hey
  change v = (y + 1) % 10 + (y + kn) % 10 at hev
  change 11 = (v + 1) % 10 + (v + jn) % 10 at hew
  rw [hxm, hxnm] at hey
  rw [hym, hynm] at hev
  rw [hvm, hvnm] at hew
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem zero_eleven_fourth_le_one (x y v w hn kn jn : Nat)
    (hd : ThirdData 11 2 5 0 0 0 x y v w hn kn jn) : x ≤ 1 := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  have hx9 : x ≤ 9 := by omega
  have hy9 : y ≤ 9 := by omega
  have hv9 : v ≤ 9 := by omega
  have hxm : (x + hn) % 10 = x + hn := by omega
  have hym : y % 10 = y := by omega
  have hynm : (y + kn) % 10 = y + kn := by omega
  change y = (x + 1) % 10 + (x + hn) % 10 at hey
  change v = y % 10 + (y + kn) % 10 at hev
  rw [hxm] at hey
  rw [hym, hynm] at hev
  by_cases hxnine : x = 9
  · have hhnzero : hn = 0 := by omega
    simp only [hxnine, hhnzero] at hey
    omega
  · have hx8 : x ≤ 8 := by omega
    have hxone : (x + 1) % 10 = x + 1 := by omega
    rw [hxone] at hey
    omega

#print axioms zero_eleven_third_tuple
#print axioms zero_eleven_fourth_le_one
end P196.Actual196NongrowthAdjacency.OuterElevenZeroElevenScalar
