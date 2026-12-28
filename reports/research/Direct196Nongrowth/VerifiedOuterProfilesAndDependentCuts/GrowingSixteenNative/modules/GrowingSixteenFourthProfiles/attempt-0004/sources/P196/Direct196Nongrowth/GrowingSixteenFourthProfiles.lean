import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
Seven necessary fourth-column profiles in the growingG3sixteen arm.
Following G reflected carry5 stays free; no orbit occurrence is asserted. -/
namespace P196.Direct196Nongrowth.GrowingSixteenFourthProfiles
open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FourthProfiles (u v r g e ua va ra gn gb un vn rn : Nat) : Prop :=
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [4,9,9,18,16,0,1,0,1,1,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [5,11,3,7,14,0,1,1,0,0,0,1,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [5,12,4,8,15,1,0,0,0,0,0,1,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [6,14,8,16,14,1,0,0,1,1,0,1,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [6,14,8,17,15,1,0,1,1,1,0,1,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [6,14,9,18,16,1,1,0,1,1,0,1,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb,un,vn,rn] = [9,9,9,18,16,0,1,0,1,1,1,0,0]

private theorem profiles_of_physical_columns
    (x v r g e a b c d f : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hUBack : (x + a) / 10 = 0)
    (hVBack : (v + b) / 10 = 1)
    (hRBack : (r + c) / 10 = 0)
    (hUV : v = (x + 1) % 10 + (x + a) % 10)
    (hVR : r = v % 10 + (v + b) % 10)
    (hRG : g = r % 10 + (r + c) % 10)
    (hGBack : f = (g + d) / 10)
    (hGE : e = (g + 1) % 10 + (16 + f) % 10)
    (hHigh : 14 ≤ e) :
    FourthProfiles x v r g e a b c ((g + 1) / 10) f
      ((x + 1) / 10) (v / 10) (r / 10) := by
  have hXCases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9 := by
    clear hRG hGBack hGE hHigh hd
    have hx9 : x ≤ 9 := by omega
    have hv9 : 9 ≤ v := by omega
    by_cases hx8 : x ≤ 8
    · have hUVExact : v = 2 * x + 1 + a := by omega
      have hv18 : v ≤ 18 := by omega
      by_cases hv10 : 10 ≤ v
      · have hVRExact : r + 20 = 2 * v + b := by omega
        omega
      · omega
    · omega
  have hACases : a = 0 ∨ a = 1 := by omega
  have hBCases : b = 0 ∨ b = 1 := by omega
  have hCCases : c = 0 ∨ c = 1 := by omega
  have hDCases : d = 0 ∨ d = 1 := by omega
  rcases hXCases with hX | hX | hX | hX
  all_goals rcases hACases with hA | hA
  all_goals rcases hBCases with hB | hB
  all_goals rcases hCCases with hC | hC
  all_goals rcases hDCases with hD | hD
  all_goals simp only [FourthProfiles, List.cons.injEq, and_true]
  all_goals subst x
  all_goals subst a
  all_goals subst b
  all_goals subst c
  all_goals subst d
  all_goals simp_all
  all_goals omega

theorem growing_sixteen_fourth_profiles
    (u v r : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hRoom : 4 < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v 4 = nextColumns u L 4) (hVR : r 4 = nextColumns v L 4)
    (hLow : carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 0)
    (hReflected : carry u (L - 4) = 0 ∧ carry v (L - 4) = 1 ∧ carry r (L - 4) = 0)
    (hGrowG : carry (nextColumns r L) L = 1)
    (hPrefixG : nextColumns r L 0 = 11 ∧ nextColumns r L 1 = 2 ∧
      nextColumns r L 2 = 7 ∧ nextColumns r L 3 = 16)
    (hHigh : 14 ≤ nextColumns (nextColumns r L) L 4) :
    carry (nextColumns r L) 4 = 1 ∧
    carry (nextColumns r L) (L - 3) = 1 ∧
    nextColumns (nextColumns r L) L 4 +
      10 * (carry (nextColumns r L) 5 + 1) =
        nextColumns r L 4 + 17 + carry (nextColumns r L) (L - 4) ∧
    FourthProfiles (u 4) (v 4) (r 4) (nextColumns r L 4)
      (nextColumns (nextColumns r L) L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry (nextColumns r L) 5) (carry (nextColumns r L) (L - 4))
      (carry u 5) (carry v 5) (carry r 5) := by
  let g := nextColumns r L
  let e := nextColumns g L
  have hg : Admissible L g := by
    simpa only [g, nextWidth, hRNg, if_true] using
      NormalizationBridge.admissible_next r L hr
  have hG0 : g 0 = 11 := hPrefixG.1
  have hG1 : g 1 = 2 := hPrefixG.2.1
  have hG2 : g 2 = 7 := hPrefixG.2.2.1
  have hG3 : g 3 = 16 := hPrefixG.2.2.2
  have hGLow1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hG0]
  have hGLow2 : carry g 2 = 0 := by
    change (g 1 + carry g 1) / 10 = 0
    rw [hG1, hGLow1]
  have hGLow3 : carry g 3 = 0 := by
    change (g 2 + carry g 2) / 10 = 0
    rw [hG2, hGLow2]
  have hGLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3, hGLow3]
  have hIndex : L - 1 - 4 = L - 5 := by omega
  have hUBack := (folded_carry_transition u L 4 hRoom hu.2.2.2.1).2
  have hVBack := (folded_carry_transition v L 4 hRoom hv.2.2.2.1).2
  have hRBack := (folded_carry_transition r L 4 hRoom hr.2.2.2.1).2
  rw [hIndex, hReflected.1] at hUBack
  rw [hIndex, hReflected.2.1] at hVBack
  rw [hIndex, hReflected.2.2] at hRBack
  have hUVImage := hUV.trans
    (folded_emission_no_overflow u L 4 hRoom hu.2.2.2.1 hUNg)
  have hVRImage := hVR.trans
    (folded_emission_no_overflow v L 4 hRoom hv.2.2.2.1 hVNg)
  have hRGImage := folded_emission_no_overflow r L 4 hRoom hr.2.2.2.1 hRNg
  simp only [hIndex, hLow.1] at hUVImage
  simp only [hIndex, hLow.2.1, Nat.add_zero] at hVRImage
  simp only [hIndex, hLow.2.2, Nat.add_zero] at hRGImage
  have hGBack := (folded_carry_transition g L 4 hRoom hg.2.2.2.1).2
  rw [hIndex] at hGBack
  have hMirrorIn : L - 4 < L := by omega
  have hMirrorIndex : L - 1 - (L - 4) = 3 := by omega
  have hSym : g (L - 4) = g 3 := by
    simpa only [hMirrorIndex] using hg.2.2.2.1 (L - 4) hMirrorIn
  have hGEImage := folded_emission_overflow g L 4 hRoom hGrowG
  simp only [extended, hMirrorIn, if_true, output, hSym, hGLow4, hG3] at hGEImage
  have hProfiles := profiles_of_physical_columns
    (u 4) (v 4) (r 4) (g 4) (e 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (carry g (L - 5)) (carry g (L - 4))
    (hu.2.2.1 4 hRoom)
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le _ _))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le _ _))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le _ _))
    (carry_bounded g L hg.2.2.1 (L - 5) (Nat.sub_le _ _))
    hUBack.symm hVBack.symm hRBack.symm
    hUVImage hVRImage hRGImage hGBack hGEImage hHigh
  have hUNext : carry u 5 = (u 4 + 1) / 10 := by
    change (u 4 + carry u 4) / 10 = (u 4 + 1) / 10
    rw [hLow.1]
  have hVNext : carry v 5 = v 4 / 10 := by
    change (v 4 + carry v 4) / 10 = v 4 / 10
    rw [hLow.2.1, Nat.add_zero]
  have hRNext : carry r 5 = r 4 / 10 := by
    change (r 4 + carry r 4) / 10 = r 4 / 10
    rw [hLow.2.2, Nat.add_zero]
  have hGNext : carry g 5 = (g 4 + 1) / 10 := by
    change (g 4 + carry g 4) / 10 = (g 4 + 1) / 10
    rw [hGLow4]
  rw [← hUNext, ← hVNext, ← hRNext, ← hGNext] at hProfiles
  have hBackBit := carry_bounded g L hg.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hIndex3 : L - 1 - 3 = L - 4 := by omega
  have hBack3 := (folded_carry_transition g L 3 (by omega) hg.2.2.2.1).2
  rw [hIndex3, hG3] at hBack3
  have hGBack3 : carry g (L - 3) = 1 := by omega
  have hBalance := next_column_overflow_interior g L 4
    (by decide) hRoom hg.2.2.2.1 hGrowG
  have hWidthIndex : L - 4 + 1 = L - 3 := by omega
  change e 4 + 10 * (carry g 5 + carry g (L - 4 + 1)) =
    g 4 + g 3 + carry g 4 + carry g (L - 4) at hBalance
  rw [hWidthIndex, hGBack3, hG3, hGLow4] at hBalance
  refine ⟨hGLow4, hGBack3, ?_, hProfiles⟩
  change e 4 + 10 * (carry g 5 + 1) = g 4 + 17 + carry g (L - 4)
  omega

#print axioms growing_sixteen_fourth_profiles
end P196.Direct196Nongrowth.GrowingSixteenFourthProfiles
