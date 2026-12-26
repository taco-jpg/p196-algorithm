import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap
import P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap

/-!
Retain the complete strengthened Q4/Q9 parent and attach the extra Q5 gap
on the same selected rows and indices. All new helper premises are derived
from that parent; no additional room or predecessor hypothesis is introduced.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem same_rows_five_four_five_next_center_gap
    (a e u : Nat → Nat) (A E L i : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9)
    (hBefore : i+1<A/2)
    (hProfile : FiveFollowingProfile a e u A E L i) :
    (
    ((FiveFollowingProfile a e u A E L i ∧
    (nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9 →
      FiveNineReturnProfile a e u A E L i)) ∧
    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i))) ∧
    ((i+1)+1)+1<A/2
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    Q j=4 → Q m=5 →
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
      S m=9 ∧ Z m=0 ∧ W m=1+carry Z (L+1-(m+1))) ∧
    (carry u (m+1)=0 ∧ carry u (L-(m+1))=0 ∧
      carry T (m+1)=1 ∧ carry T (L-(m+1))=0 ∧
      carry R (L-(m+1))=1 ∧ carry Q (L-m)=0 ∧
      carry S (m+1)=1 ∧ carry S (L+1-(m+1))=1 ∧ carry Z (m+1)=0) ∧
    carry R k=0 ∧ carry Q k=0 ∧
    ((u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1) ∧
    k<A/2
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourCenterGap.same_rows_five_following_strict_next_center_gap
      a e u A E L i ha he hu hAE hEL hag heg hae heu
      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile
  refine ⟨hParent,?_⟩
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  let j := (i+1)+1
  let m := j+1
  change Q j=4 → Q m=5 → _
  intro hQFour hQFive
  have hMBefore : m<A/2 := hParent.2
  have hNext := hParent.1.2.2 hQFour
  obtain ⟨_hMA,hML,_hQJ,_hULM,_hUBM,_hTLM,_hTBM,_hRLM,_hRBM,
    hFour,hOutput,hEM,_hELM,hEB,hELNext,_hALM,hAM,hALNext,_hAB⟩ := hNext
  change m<L at hML
  change FourTailPoint Q L m at hFour
  change FiveFourOutputProfile u L m at hOutput
  change e m=u m+5 at hEM
  change carry e (E-m)=1 at hEB
  change carry e (m+1)=1 at hELNext
  change a m=u m+9*carry a (A-m) at hAM
  change carry a (m+1)=carry a (A-m) at hALNext
  obtain ⟨hRows,_hUCover,hULNext,hTLNext,_hRLNext,_hEtaBound,_hThetaBound,_hPhiBound⟩ := hOutput
  have hSelected :
      u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
      carry u (L-(m+1))=0 ∧ carry T (L-(m+1))=0 ∧
      carry R (L-(m+1))=1 := by
    rcases hRows with h | h | h | h | h | h | h
    · exact h
    all_goals
      obtain ⟨_hU,_hT,_hR,hWrong,_hEta,_hTheta,_hPhi⟩ := h
      change Q m=_ at hWrong
      omega
  obtain ⟨hUM,hTM,hRM,_hQM,hEta,hTheta,hPhi⟩ := hSelected
  change carry u (m+1)=0 at hULNext
  change carry T (m+1)=1 at hTLNext
  obtain ⟨_hQCover,_hSCover,hSLNext,hFiveArm,_hSixArm,_hSevenArm,_hNineArm⟩ := hFour
  change carry S (m+1)=1 at hSLNext
  have hFive := hFiveArm (Or.inl hQFive)
  obtain ⟨hSM,hSB,hZM,hWM,hZLNext⟩ := hFive
  change S m=9 at hSM
  change carry S (L+1-(m+1))=1 at hSB
  change Z m=0 at hZM
  change W m=1+carry Z (L+1-(m+1)) at hWM
  change carry Z (m+1)=0 at hZLNext
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change (∀ p, p<L+1 → W p≤9) at hSmall
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hQInner : carry Q (L-1-m)≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-1-m) (by omega)
  have hQBackEquation := (folded_carry_transition Q L m hML hQAdm.2.2.2.1).2
  rw [hQFive] at hQBackEquation
  have hQBack : carry Q (L-m)=0 := by omega
  have hE10 : e m=10 := by omega
  have hASelected : a m=5+9*carry a (A-m) := by omega
  exact ElevenFiveFourFiveCenterGap.same_rows_five_tail_next_center_gap
    a e u A E L m ha he hu hAE hEL hag heg hae heu
    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hMBefore
    ⟨hUM,hTM,hRM,hQFive,hSM,hZM,hWM⟩
    hE10 hEB hELNext hASelected hALNext
    ⟨hULNext,hEta,hTLNext,hTheta,hPhi,hQBack,hSLNext,hSB,hZLNext⟩

#print axioms same_rows_five_four_five_next_center_gap
end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap
