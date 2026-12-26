import P196.Foundations.LychrelDigitSums

/-! Exact SAME-row center obstruction for the phase5 C continuation profile. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PhaseFiveCCenterProfile (e u : Nat → Nat) (E L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
  u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
  carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
  carry T (w+1)=1 ∧ carry T (L-(w+1))=0 ∧
  carry R (w+1)=1 ∧ carry R (L-(w+1))=1 ∧
  Q (w-1)=9 ∧ carry Q w=1 ∧
  carry Q (L-(w-1))=0 ∧ carry Q (L-w)=0 ∧
  carry S w=0 ∧ carry S (L+1-w)=1 ∧
  carry Z w=1 ∧ carry Z (L+1-w)=0

private theorem even_pair_emission
    (q : Nat → Nat) (N v c ell : Nat)
    (hq : Admissible N q) (hN : N=2*v+2)
    (hZero : carry q N=0) (hValue : q v=c) (hLow : carry q v=ell) :
    nextColumns q N v=(c+ell)%10+(c+(c+ell)/10)%10 := by
  have hv : v<N := by omega
  have hIndex : N-1-v=v+1 := by omega
  have hLowNext : carry q (v+1)=(c+ell)/10 := by
    change (q v+carry q v)/10=(c+ell)/10
    rw [hValue,hLow]
  have h := folded_emission_no_overflow q N v hv hq.2.2.2.1 hZero
  rw [hIndex,hValue,hLow,hLowNext] at h
  exact h

private theorem odd_ancestor_center_impossible
    (e u : Nat → Nat) (E L w : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (hw0 : 1≤w)
    (hEWidth : E=2*(w+1))
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQ1 : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hProfile : PhaseFiveCCenterProfile e u E L w)
    (hsmall : let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      ∀ j, j<L+1 → W j≤9) : False := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  obtain ⟨hE6,hELowNext,_hEBack,_hU9,_hT9,_hR9,hQZero,
    hULowNext,_hUBackNext,hTLowNext,_hTBackNext,hRLowNext,_hRBackNext,
    hQPrevious,hQLow,hQBackPrevious,hQBack,hSLow,hSBack,hZLow,_hZBack⟩ := hProfile
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQ1
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change Q w=0 at hQZero
  change carry T (w+1)=1 at hTLowNext
  change carry R (w+1)=1 at hRLowNext
  change Q (w-1)=9 at hQPrevious
  change carry Q w=1 at hQLow
  change carry Q (L-(w-1))=0 at hQBackPrevious
  change carry Q (L-w)=0 at hQBack
  change carry S w=0 at hSLow
  change carry S (L+1-w)=1 at hSBack
  change carry Z w=1 at hZLow
  change ∀ j, j<L+1 → W j≤9 at hsmall
  have hwE : w+1<E := by omega
  have hwL : w+1<L := by omega
  have hw : w<L := by omega
  have hLWidth : L=2*(w+1)+1 := by omega
  have hNWidth : L+1=2*(w+1)+2 := by omega
  have hTAdm : Admissible L T := by
    have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]
    simpa only [hWidth] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    have hWidth : nextWidth T L=L := by simp [nextWidth,hT0]
    simpa only [hWidth] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    have hWidth : nextWidth R L=L := by simp [nextWidth,hR0]
    simpa only [hWidth] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    have hWidth : nextWidth Q L=L+1 := by simp [nextWidth,hQ1]
    simpa only [hWidth] using NormalizationBridge.admissible_next Q L hQAdm
  have hZAdm : Admissible (L+1) Z := by
    have hWidth : nextWidth S (L+1)=L+1 := by simp [nextWidth,hS0]
    simpa only [hWidth] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hEIndex : E-1-(w+1)=w := by omega
  have hEMirror : e (w+1)=6 := by
    have h := he.2.2.2.1 (w+1) hwE
    rw [hEIndex,hE6] at h
    exact h
  have hExtendedE : extended e E (w+1)=6 := by
    simp only [extended,if_pos hwE,output,hEMirror,hELowNext]
  have hU12 : u (w+1)=12 := by
    have h0 := even_center_overflow e (w+1)
      (by simpa only [hEWidth] using heg)
    have h : nextColumns e E (w+1)=2*extended e E (w+1) := by
      simpa only [← hEWidth] using h0
    rw [heu (w+1) hwL,hExtendedE] at h
    exact h
  have hT4 : T (w+1)=4 := by
    have h0 := odd_center_no_overflow u (w+1)
      (by simpa only [hLWidth] using hU0)
    have h : T (w+1)=2*((u (w+1)+carry u (w+1))%10) := by
      simpa only [← hLWidth] using h0
    rw [hU12,hULowNext] at h
    exact h
  have hR10 : R (w+1)=10 := by
    have h0 := odd_center_no_overflow T (w+1)
      (by simpa only [hLWidth] using hT0)
    have h : R (w+1)=2*((T (w+1)+carry T (w+1))%10) := by
      simpa only [← hLWidth] using h0
    rw [hT4,hTLowNext] at h
    exact h
  have hQ2 : Q (w+1)=2 := by
    have h0 := odd_center_no_overflow R (w+1)
      (by simpa only [hLWidth] using hR0)
    have h : Q (w+1)=2*((R (w+1)+carry R (w+1))%10) := by
      simpa only [← hLWidth] using h0
    rw [hR10,hRLowNext] at h
    exact h
  have hQLowNext : carry Q (w+1)=0 := by
    change (Q w+carry Q w)/10=0
    rw [hQZero,hQLow]
  have hQLowNextNext : carry Q ((w+1)+1)=0 := by
    change (Q (w+1)+carry Q (w+1))/10=0
    rw [hQ2,hQLowNext]
  have hQNextRoom : (w+1)+1<L := by omega
  have hQIndex : L-1-((w+1)+1)=w := by omega
  have hQMirror : Q ((w+1)+1)=0 := by
    have h := hQAdm.2.2.2.1 ((w+1)+1) hQNextRoom
    rw [hQIndex,hQZero] at h
    exact h
  have hExtendedQ : extended Q L ((w+1)+1)=0 := by
    simp only [extended,if_pos hQNextRoom,output,hQMirror,hQLowNextNext]
  have hS2 : S (w+1)=2 := by
    have h0 := odd_center_overflow Q (w+1)
      (by simpa only [hLWidth] using hQ1)
    have h : S (w+1)=(Q (w+1)+carry Q (w+1))%10+
        extended Q L ((w+1)+1) := by
      simpa only [← hLWidth] using h0
    rw [hQ2,hQLowNext,hExtendedQ] at h
    exact h
  have hQBackIndex : L-w+1=L-(w-1) := by omega
  have hS10 : S w=10 := by
    have h := next_column_overflow_interior Q L w (by omega) hw hQAdm.2.2.2.1 hQ1
    rw [hQBackIndex,hQLowNext,hQBackPrevious,hQZero,hQPrevious,hQLow,hQBack] at h
    exact h
  have hSLowNext : carry S (w+1)=1 := by
    change (S w+carry S w)/10=1
    rw [hS10,hSLow]
  have hSLowNextNext : carry S ((w+1)+1)=0 := by
    change (S (w+1)+carry S (w+1))/10=0
    rw [hS2,hSLowNext]
  have hSRightRoom : (w+1)+1<L+1 := by omega
  have hSIndex : (L+1)-1-((w+1)+1)=w+1 := by omega
  have hSMirror : S ((w+1)+1)=2 := by
    have h := hSAdm.2.2.2.1 ((w+1)+1) hSRightRoom
    rw [hSIndex,hS2] at h
    exact h
  have hSLowThird : carry S (((w+1)+1)+1)=0 := by
    change (S ((w+1)+1)+carry S ((w+1)+1))/10=0
    rw [hSMirror,hSLowNextNext]
  have hSBackIndex : (L+1)-1-w=((w+1)+1)+1 := by omega
  have hZZero : Z w=0 := by
    have h := next_column_no_overflow S (L+1) w (by omega) hSAdm.2.2.2.1 hS0
    rw [hSLowNext,hSBack,hS10,hSLow,hSBackIndex,hSLowThird] at h
    exact Nat.add_right_cancel h
  have hZLowNext : carry Z (w+1)=0 := by
    change (Z w+carry Z w)/10=0
    rw [hZZero,hZLow]
  have hZ5 : Z (w+1)=5 :=
    even_pair_emission S (L+1) (w+1) 2 1 hSAdm hNWidth hS0 hS2 hSLowNext
  have hW10 : W (w+1)=10 :=
    even_pair_emission Z (L+1) (w+1) 5 0 hZAdm hNWidth hZ0 hZ5 hZLowNext
  have hSmall := hsmall (w+1) (by omega)
  rw [hW10] at hSmall
  exact (by decide : ¬ (10≤9)) hSmall

theorem exact_phase_five_c_profile_forces_second_center_gap
    (e u : Nat → Nat) (A E L w : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1) (hw0 : 1≤w) (hHalf : w≤A/2)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQ1 : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hProfile : PhaseFiveCCenterProfile e u E L w)
    (hsmall : let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      ∀ j, j<L+1 → W j≤9) :
    w<A/2 := by
  by_cases hGap : w<A/2
  · exact hGap
  have hCenter : A/2=w := by omega
  have hParity : A=2*w ∨ A=2*w+1 := by omega
  rcases hParity with hEven | hOdd
  · obtain ⟨_hE6,_hELow,_hEBack,_hU9,_hT9,_hR9,_hQ0,hULow,hUBack,
      _hTL,_hTB,_hRL,_hRB,_hPrev,_hQL,_hQBP,_hQB,_hSL,_hSB,_hZL,_hZB⟩ := hProfile
    have hIndex : L-(w+1)=w+1 := by omega
    rw [hIndex,hULow] at hUBack
    exact False.elim ((by decide : ¬ (0=1)) hUBack)
  · exact False.elim (odd_ancestor_center_impossible e u E L w he hu hEL hw0
      (by omega) heg heu hU0 hT0 hR0 hQ1 hS0 hZ0 hProfile hsmall)

#print axioms exact_phase_five_c_profile_forces_second_center_gap

end P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore

