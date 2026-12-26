import P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter

private theorem state_center_impossible
    (a e u : Nat → Nat) (A E L m k : Nat)
    (he : Admissible E e)
    (hShape : E = 2*m+1 ∨ E = 2*m+2)
    (hstate : NineRunState a e u A E L m k) : False := by
  rcases hstate with ⟨_,_,_,hNine,hLow,_,hBack,_,_,_,_,_,_⟩
  rcases hShape with hOdd | hEven
  · have hm : m < E := by omega
    have hIndex : m = E-1-m := by omega
    have hParity := he.2.2.2.2 m hm hIndex
    omega
  · have hIndex : E-(m+1) = m+1 := by omega
    rw [hIndex,hLow] at hBack
    omega

private theorem incoming_four_has_fourteen
    (e : Nat → Nat) (E i : Nat) (he : Admissible E e)
    (hi0 : 1 ≤ i) (hi : i < E) (heg : carry e E = 1)
    (hPrev : e (i-1) = 9)
    (hLow : carry e i = 0) (hBack : carry e (E-i) = 1)
    (hFour : nextColumns e E i = 4) :
    e i = 14 ∧ carry e (i+1) = 1 := by
  have hBound := he.2.2.1 i hi
  have hBitBound := carry_bounded e E he.2.2.1 (E-1-i) (by omega)
  have hBackEquation := (folded_carry_transition e E i hi he.2.2.2.1).2
  rw [hBack] at hBackEquation
  have hMirror : E-1-(i-1) = E-i := by omega
  have hPreviousHigh : e (E-i) = 9 := by
    have h := he.2.2.2.1 (i-1) (by omega)
    rw [hMirror,hPrev] at h
    exact h.symm
  have hHighInside : E-i < E := by omega
  have hExt : extended e E (E-i) = 0 := by
    simp [extended,hHighInside,output,hPreviousHigh,hBack]
  have hEmit := folded_emission_overflow e E i hi heg
  rw [hFour,hLow,hExt] at hEmit
  have hFourteen : e i = 14 := by omega
  have hNext : carry e (i+1) = 1 := by
    change (e i+carry e i)/10 = 1
    omega
  exact ⟨hFourteen,hNext⟩

private theorem four_profile_center_impossible
    (e u : Nat → Nat) (E L m : Nat)
    (he : Admissible E e) (hm0 : 1 ≤ m)
    (heg : carry e E = 1) (hEL : L = E+1)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hPrev : e (m-1) = 9)
    (hLow : carry e m = 0) (hBack : carry e (E-m) = 1)
    (hFour : u m = 4) (hProfile : OutgoingNineProfile u L m)
    (hShape : E = 2*m+1 ∨ E = 2*m+2) : False := by
  rcases hProfile with ⟨_,hUB,_,hTB,_,_,_,hTL,_,hLowCases⟩
  have hUL : carry u (m+1) = 0 := by
    rcases hLowCases with h | h
    · exact h.2
    · omega
  rcases hShape with hOdd | hEven
  · have hIndex : L-(m+1) = m+1 := by omega
    rw [hIndex,hTL] at hTB
    omega
  · have hm : m < E := by omega
    have hInputFour : nextColumns e E m = 4 :=
      (heu m (by omega)).trans hFour
    have hE := incoming_four_has_fourteen e E m he hm0 hm heg
      hPrev hLow hBack hInputFour
    have hPairIndex : E-1-m = m+1 := by omega
    have hOther : e (m+1) = 14 := by
      have h := he.2.2.2.1 m hm
      rw [hPairIndex,hE.1] at h
      exact h.symm
    have hInside : m+1 < E := by omega
    have hExt : extended e E (m+1) = 5 := by
      simp [extended,hInside,output,hOther,hE.2]
    have hWidth : E = 2*(m+1) := by omega
    have hUCenter : u (m+1) = 10 := by
      have h := even_center_overflow e (m+1) (by simpa only [← hWidth] using heg)
      have hCenter : nextColumns e E (m+1) = 2*extended e E (m+1) := by
        simpa only [← hWidth] using h
      rw [hExt,heu (m+1) (by omega)] at hCenter
      omega
    have hNext : carry u (m+2) = 1 := by
      change (u (m+1)+carry u (m+1))/10 = 1
      omega
    have hIndex : L-(m+1) = m+2 := by omega
    rw [hIndex,hNext] at hUB
    omega

theorem same_rows_first_four_before_e_center
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E = A+1) (hEL : L = E+1)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae : ∀ j, j < E → nextColumns a A j = e j)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hstate : NineRunState a e u A E L i k)
    (hLeft : 2*i+1 ≤ E) :
    ∃ r, r < (E-1)/2-i ∧
      NineRunState a e u A E L (i+r) (alternatingPhase k r) ∧
      u (i+r+1) = 4 ∧
      (∀ j, j < r → u (i+j+1) = 9) ∧
      (∀ j, j ≤ r → OutgoingNineProfile u L (i+j+1)) ∧
      i+r+1 < (E-1)/2 := by
  let m := (E-1)/2
  have hiM : i ≤ m := by
    dsimp [m]
    omega
  have hmA : m < A := by
    have hAPos := ha.1
    dsimp [m]
    omega
  have hShape : E = 2*m+1 ∨ E = 2*m+2 := by
    dsimp [m]
    omega
  have hIndex : i+(m-i) = m := by omega
  have hFinite := same_rows_nine_run_or_first_four a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hstate (m-i) (by omega)
  rcases hFinite with hExit | hRun
  · obtain ⟨r,hr,hStateR,hFour,hBefore,hProfiles⟩ := hExit
    have hExitBound : i+r+1 ≤ m := by omega
    have hStrict : i+r+1 < m := by
      by_cases hlt : i+r+1 < m
      · exact hlt
      have hAt : i+r+1 = m := by omega
      have hBeforeIndex : i+r = m-1 := by omega
      have hPrev : e (m-1) = 9 := by
        have h := hStateR.2.2.2.1
        simpa only [hBeforeIndex] using h
      have hLow : carry e m = 0 := by
        have h := hStateR.2.2.2.2.1
        simpa only [hAt] using h
      have hBack : carry e (E-m) = 1 := by
        have h := hStateR.2.2.2.2.2.2.1
        simpa only [hAt] using h
      have hFourM : u m = 4 := by
        simpa only [hAt] using hFour
      have hProfileM : OutgoingNineProfile u L m := by
        have h := hProfiles r (by omega)
        simpa only [hAt] using h
      exact False.elim (four_profile_center_impossible e u E L m he (by omega)
        heg hEL heu hPrev hLow hBack hFourM hProfileM hShape)
    exact ⟨r,hr,hStateR,hFour,hBefore,hProfiles,hStrict⟩
  · have hCenter : NineRunState a e u A E L m (alternatingPhase k (m-i)) := by
      simpa only [hIndex] using hRun.1
    exact False.elim (state_center_impossible a e u A E L m
      (alternatingPhase k (m-i)) he hShape hCenter)

#print axioms same_rows_first_four_before_e_center

end P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter
