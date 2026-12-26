import P196.Direct196Nongrowth.Q1127161716NineTailStep

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.Q1127161716NineExitCenter

private theorem ordinary_exit_profile
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi0 : 1 ≤ i) (hi : i < L) (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (hprev : q (i-1) = 9) (hqLow : carry q i = 1)
    (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (hBound : q i ≤ 4) :
    let S := nextColumns q L
    let Z := nextColumns S (L+1)
    let beta := carry S (L+1-(i+1))
    carry q (i+1) = 0 ∧ carry S (i+1) = 1 ∧
    S i = q i+10 ∧ Z i = 2*q i+beta ∧
    carry Z (i+1) = (2*q i+beta+1)/10 ∧ beta ≤ 1 := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let beta := carry S (L+1-(i+1))
  change carry S (L+1) = 0 at hs0
  change carry S i = 0 at hsLow
  change carry Z i = 1 at hzLow
  have hQL : carry q (i+1) = 0 := by
    change (q i+carry q i)/10 = 0
    rw [hqLow]
    omega
  have wQ : nextWidth q L = L+1 := by simp [nextWidth,hg]
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next q L hq
  have hBeta : beta ≤ 1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(i+1)) (Nat.sub_le _ _)
  have hMirror : L-1-(i-1) = L-i := by omega
  have hPrevHigh : q (L-i) = 9 := by
    have h := hq.2.2.2.1 (i-1) (by omega)
    rw [hMirror,hprev] at h
    exact h.symm
  have hHigh : L-i < L := by omega
  have hExt : extended q L (L-i) = 9 := by
    simp [extended,hHigh,output,hPrevHigh,hqBack]
  have hMod : (q i+1)%10 = q i+1 := Nat.mod_eq_of_lt (by omega)
  have hS : S i = q i+10 := by
    have h := folded_emission_overflow q L i hi hg
    change S i = (q i+carry q i)%10+extended q L (L-i) at h
    rw [hqLow,hMod,hExt] at h
    omega
  have hSL : carry S (i+1) = 1 := by
    change (S i+carry S i)/10 = 1
    rw [hS,hsLow]
    omega
  have hIndex : (L+1)-1-i = L+1-(i+1) := by omega
  have hZ : Z i = 2*q i+beta := by
    have h := folded_emission_no_overflow S (L+1) i (by omega)
      hSAdm.2.2.2.1 hs0
    rw [hIndex] at h
    change Z i = (S i+carry S i)%10+(S i+beta)%10 at h
    rw [hS,hsLow] at h
    omega
  have hZL : carry Z (i+1) = (2*q i+beta+1)/10 := by
    change (Z i+carry Z i)/10 = (2*q i+beta+1)/10
    rw [hZ,hzLow]
  exact ⟨hQL,hSL,hS,hZ,hZL,hBeta⟩

theorem ordinary_nine_exit_center_restriction
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 1) (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : ∀ k, k < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k ≤ 9)
    (hExit : q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 4)
    (hHalf : 2*i+1 ≤ L) :
    q i = 0 ∨ 2*i+3 ≤ L := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  let beta := carry S (L+1-(i+1))
  change carry S (L+1) = 0 at hs0
  change carry Z (L+1) = 0 at hz0
  have hBackIndex : L-1-(i-1) = L-i := by omega
  have hBackPrev : carry q (L-(i-1)) = 0 := by
    have h := (folded_carry_transition q L (i-1) (by omega) hq.2.2.2.1).2
    rw [hBackIndex,hprev,hqBack] at h
    simpa using h
  have hPoint := Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    q L i hq hi0 hi hg hs0 hz0 hprev hqLow hBackPrev hqBack
    hsLow hsBack hzLow hzBack (hsmall i (by omega))
  have hBound : q i ≤ 4 := by
    rcases hExit with h | h | h | h <;> omega
  have hPhysical :
      carry q (i+1) = 0 ∧ carry S (i+1) = 1 ∧
      S i = q i+10 ∧ Z i = 2*q i+beta ∧
      carry Z (i+1) = (2*q i+beta+1)/10 ∧ beta ≤ 1 :=
    ordinary_exit_profile q L i hq hi0 hi hg hs0 hprev hqLow hqBack hsLow hzLow hBound
  rcases hPhysical with ⟨hQL,hSL,_hS,_hZ,hZL,hBeta⟩
  by_cases hZero : q i = 0
  · exact Or.inl hZero
  apply Or.inr
  by_cases hMargin : 2*i+3 ≤ L
  · exact hMargin
  have hShape : L = 2*i+1 ∨ L = 2*i+2 := by omega
  have hRest : q i = 1 ∨ q i = 2 ∨ q i = 4 := by
    rcases hExit with h | h | h | h
    · exact False.elim (hZero h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exfalso
  rcases hShape with hOdd | hEven
  · have hIndex : L+1-(i+1) = i+1 := by omega
    rcases hRest with hOne | hTwo | hFour
    · have hParity := hq.2.2.2.2 i hi (by omega)
      omega
    · have hCuts : carry S (L+1-(i+1)) = 0 ∧
          carry Z (L+1-(i+1)) = 0 := hPoint.2.1 hTwo
      rw [hIndex,hSL] at hCuts
      omega
    · have hCuts : carry S (L+1-(i+1)) = 1 ∧
          carry Z (L+1-(i+1)) = 0 := hPoint.2.2.1 hFour
      have hBetaOne : beta = 1 := hCuts.1
      have hGammaZero : carry Z (i+1) = 0 := by
        simpa only [hIndex] using hCuts.2
      rw [hFour,hBetaOne] at hZL
      omega
  · have hL : L = 2*(i+1) := by omega
    have hM : L+1 = 2*(i+1)+1 := by omega
    have hIndex : L+1-(i+1) = i+2 := by omega
    have hMidInside : i+1 < L := by omega
    have hReflect : L-1-i = i+1 := by omega
    have hQCenter : q (i+1) = q i := by
      have h := hq.2.2.2.1 i hi
      rw [hReflect] at h
      exact h.symm
    have hExt : extended q L (i+1) = q i := by
      have hMod : q i % 10 = q i := Nat.mod_eq_of_lt (by omega)
      simp [extended,hMidInside,output,hQCenter,hQL,hMod]
    have hSCenter : S (i+1) = 2*q i := by
      have h := even_center_overflow q (i+1) (by simpa only [← hL] using hg)
      simpa only [← hL,hExt] using h
    have hZCenter : Z (i+1) = 2*((S (i+1)+carry S (i+1))%10) := by
      have h := odd_center_no_overflow S (i+1) (by simpa only [← hM] using hs0)
      simpa only [← hM] using h
    have hWCenter : W (i+1) = 2*((Z (i+1)+carry Z (i+1))%10) := by
      have h := odd_center_no_overflow Z (i+1) (by simpa only [← hM] using hz0)
      simpa only [← hM] using h
    rw [hSCenter,hSL] at hZCenter
    have hSmallCenter : W (i+1) ≤ 9 := hsmall (i+1) (by omega)
    rcases hRest with hOne | hTwo | hFour
    · have hZLowZero : carry Z (i+1) = 0 := by
        rw [hOne] at hZL
        omega
      have hZSix : Z (i+1) = 6 := by omega
      rw [hZSix,hZLowZero] at hWCenter
      omega
    · have hCuts : carry S (L+1-(i+1)) = 0 ∧
          carry Z (L+1-(i+1)) = 0 := hPoint.2.1 hTwo
      have hZLowZero : carry Z (i+1) = 0 := by
        rw [hTwo] at hZL
        omega
      have hZTen : Z (i+1) = 10 := by omega
      have hNext : carry Z (i+2) = 1 := by
        change (Z (i+1)+carry Z (i+1))/10 = 1
        omega
      rw [hIndex,hNext] at hCuts
      omega
    · have hCuts : carry S (L+1-(i+1)) = 1 ∧
          carry Z (L+1-(i+1)) = 0 := hPoint.2.2.1 hFour
      have hNext : carry S (i+2) = 0 := by
        change (S (i+1)+carry S (i+1))/10 = 0
        rw [hSCenter,hSL]
        omega
      rw [hIndex,hNext] at hCuts
      omega

#print axioms ordinary_nine_exit_center_restriction

end P196.Direct196Nongrowth.Q1127161716NineExitCenter
