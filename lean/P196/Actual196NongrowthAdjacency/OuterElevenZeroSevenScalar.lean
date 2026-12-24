import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-! SOURCE_ONLY. Exact arithmetic for the zero/third-seven leaf.
All coordinates remain quantified; physical carry binding is supplied by
the companion source. No native acceptance is claimed. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenZeroSevenScalar

open OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem third_tuple (x y v hn kn jn : Nat)
    (hd : ThirdData 7 15 10 1 0 0 x y v 7 hn kn jn) :
    x = 10 ∧ y = 1 ∧ v = 3 ∧ hn = 1 ∧ kn = 0 ∧ jn = 0 := by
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
  change 7 = (v + 1) % 10 + (v + jn) % 10 at hew
  rw [hxm, hxnm] at hey
  rw [hym, hynm] at hev
  rw [hvm, hvnm] at hew
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem fourth_tuple (x y v hn kn jn : Nat)
    (hd : ThirdData 10 1 3 1 0 0 x y v 0 hn kn jn) :
    x = 9 ∧ y = 0 ∧ v = 0 ∧ hn = 1 ∧ kn = 0 ∧ jn = 0 := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  have hy9 : y ≤ 9 := by omega
  have hv9 : v ≤ 9 := by omega
  have hvm : v % 10 = v := by omega
  have hvnm : (v + jn) % 10 = v + jn := by omega
  change 0 = v % 10 + (v + jn) % 10 at hew
  rw [hvm, hvnm] at hew
  have hym : y % 10 = y := by omega
  have hynm : (y + kn) % 10 = y + kn := by omega
  change v = y % 10 + (y + kn) % 10 at hev
  rw [hym, hynm] at hev
  change y = (x + 1) % 10 + (x + hn) % 10 at hey
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms third_tuple
#print axioms fourth_tuple
end P196.Actual196NongrowthAdjacency.OuterElevenZeroSevenScalar
