import P196.Direct196Nongrowth.Q1127161716NineExitCenter
import P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore

/-! Universal second center gap for the literal retained continuation rows.
All cuts are actual. The prior C-center proof and accepted ordinary center
restriction are reused; the only new downstream obstruction is Q2/center6. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenAfterFourUniversalSecondCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


def FourCenterOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=9 ∨ u w=14 ∨ u w=17 ∨ u w=18) ∧
    ((u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=0 ∧ carry R (w+1)=0) ∨
     (u w=14 ∧ T w=9 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=0) ∨
     (u w=17 ∧ T w=14 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0) ∨
     (u w=17 ∧ T w=15 ∧ R w=10 ∧ Q w=0 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=17 ∧ T w=15 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=17 ∧ T w=15 ∧ R w=11 ∧ Q w=2 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=18 ∧ T w=16 ∧ R w=12 ∧ Q w=4 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=18 ∧ T w=17 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1))

def SevenCenterOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=7 ∨ u w=8) ∧
    ((u w=7 ∧ T w=14 ∧ R w=9 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0) ∨
     (u w=7 ∧ T w=14 ∧ R w=10 ∧ Q w=0 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=14 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=15 ∧ R w=11 ∧ Q w=2 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=7 ∧ T w=15 ∧ R w=12 ∧ Q w=4 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=8 ∧ T w=16 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1))

def EightCenterOutgoing (u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u w=9 ∨ u w=12 ∨ u w=13) ∧
    ((u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=9 ∧ Q w=0 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=10 ∧ Q w=1 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=4 ∧ R w=10 ∧ Q w=2 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=12 ∧ T w=5 ∧ R w=11 ∧ Q w=4 ∧ carry u (L-(w+1))=1 ∧ carry T (L-(w+1))=0 ∧ carry R (L-(w+1))=1 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
     (u w=13 ∧ T w=6 ∧ R w=14 ∧ Q w=9 ∧ carry u (L-(w+1))=0 ∧ carry T (L-(w+1))=1 ∧ carry R (L-(w+1))=0 ∧ carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1))

def FourCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  ((u w=9 ∧ e w=9 ∧ carry e (w+1)=1 ∧ carry e (E-(w+1))=0) ∨
   (u w=14 ∧ e w=4 ∧ carry e (w+1)=0) ∨
   (u w=17 ∧ e w=7 ∧ carry e (w+1)=0) ∨
   (u w=18 ∧ e w=8 ∧ carry e (w+1)=0)) ∧ carry e (E-w)=0

def SevenCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  e w+2=u w ∧ carry e (E-w)=0 ∧ carry e (w+1)=0

def EightCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  (u w=9 ∧ e w=6 ∧ carry e (E-w)=0 ∧ carry e (w+1)=0) ∨
  (u w=12 ∧ e w=9 ∧ carry e (E-w)=0 ∧ carry e (E-(w+1))=0 ∧ carry e (w+1)=0) ∨
  (u w=13 ∧ e w=9 ∧ carry e (E-w)=1 ∧ carry e (E-(w+1))=1 ∧ carry e (w+1)=0)

def ContinuationCenterProfile (e u : Nat → Nat) (E L w : Nat) : Prop :=
  (FourCenterOutgoing u L w ∧ FourCenterIncoming e u E w) ∨
  (SevenCenterOutgoing u L w ∧ SevenCenterIncoming e u E w) ∨
  (EightCenterOutgoing u L w ∧ EightCenterIncoming e u E w)

def OrdinaryCenterPorts (q : Nat → Nat) (L w : Nat) : Prop :=
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  q (w-1)=9 ∧ carry q w=1 ∧ carry q (L-(w-1))=0 ∧ carry q (L-w)=0 ∧
  carry S w=0 ∧ carry S (L+1-w)=1 ∧ carry Z w=1 ∧ carry Z (L+1-w)=0

def OddCResidual (e u : Nat → Nat) (E L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
  u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
  carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
  carry T (w+1)=1 ∧ carry T (L-(w+1))=0 ∧
  carry R (w+1)=1 ∧ carry R (L-(w+1))=1


private theorem center_room
    (A E L w : Nat) (_hAE : E=A+1) (_hEL : L=E+1) (_hHalf : w≤A/2) :
    w<L ∧ w<L+1 ∧ 2*w+1≤L := by
  omega

private theorem center_width_cases
    (A E L w : Nat) (_hAE : E=A+1) (_hEL : L=E+1)
    (_hHalf : w≤A/2) (_hNo : ¬ w<A/2) :
    (A=2*w ∧ L=2*w+2) ∨
      (A=2*w+1 ∧ E=2*(w+1) ∧ L=2*(w+1)+1) := by
  omega

private theorem even_width_index
    (L w : Nat) (_hL : L=2*w+2) : L-(w+1)=w+1 := by
  omega

private theorem no_even_margin
    (L w : Nat) (_hL : L=2*w+2) (_hMargin : 2*w+3≤L) : False := by
  omega


private def OddCenterEquations (e u : Nat → Nat) (L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u (w+1)=2*((e w+carry e (w+1))%10) ∧
  T (w+1)=2*((u (w+1)+carry u (w+1))%10) ∧
  R (w+1)=2*((T (w+1)+carry T (w+1))%10) ∧
  Q (w+1)=2*((R (w+1)+carry R (w+1))%10) ∧
  carry u (L-(w+1))=(u (w+1)+carry u (w+1))/10 ∧
  carry T (L-(w+1))=(T (w+1)+carry T (w+1))/10 ∧
  carry R (L-(w+1))=(R (w+1)+carry R (w+1))/10

private theorem even_four_classification
    (u : Nat → Nat) (L w : Nat)
    (hRows : FourCenterOutgoing u L w)
    (_hU : carry u (L-(w+1))=carry u (w+1))
    (_hT : carry (nextColumns u L) (L-(w+1))=carry (nextColumns u L) (w+1))
    (_hR : carry (nextColumns (nextColumns u L) L) (L-(w+1))=
      carry (nextColumns (nextColumns u L) L) (w+1)) :
    False := by
  rcases hRows.2 with h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

private theorem even_seven_classification
    (u : Nat → Nat) (L w : Nat)
    (hRows : SevenCenterOutgoing u L w)
    (_hU : carry u (L-(w+1))=carry u (w+1))
    (_hT : carry (nextColumns u L) (L-(w+1))=carry (nextColumns u L) (w+1))
    (_hR : carry (nextColumns (nextColumns u L) L) (L-(w+1))=
      carry (nextColumns (nextColumns u L) L) (w+1)) :
    nextColumns (nextColumns (nextColumns u L) L) L w=1 ∨ nextColumns (nextColumns (nextColumns u L) L) L w=9 := by
  rcases hRows.2 with h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

private theorem even_eight_classification
    (u : Nat → Nat) (L w : Nat)
    (hRows : EightCenterOutgoing u L w)
    (_hU : carry u (L-(w+1))=carry u (w+1))
    (_hT : carry (nextColumns u L) (L-(w+1))=carry (nextColumns u L) (w+1))
    (_hR : carry (nextColumns (nextColumns u L) L) (L-(w+1))=
      carry (nextColumns (nextColumns u L) L) (w+1)) :
    nextColumns (nextColumns (nextColumns u L) L) L w=4 := by
  rcases hRows.2 with h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

private theorem odd_four_classification
    (e u : Nat → Nat) (E L w : Nat)
    (hRows : FourCenterOutgoing u L w)
    (hE : FourCenterIncoming e u E w)
    (hEq : OddCenterEquations e u L w) :
    nextColumns (nextColumns (nextColumns u L) L) L w=2 ∧ nextColumns (nextColumns (nextColumns u L) L) L (w+1)=6 := by
  obtain ⟨_hUc,_hTc,_hRc,_hQc,_hUBc,_hTBc,_hRBc⟩ := hEq
  rcases hE.1 with ⟨_hev,_he,_hEl,_hEBn⟩ | ⟨_hev,_he,_hEl⟩ |
    ⟨_hev,_he,_hEl⟩ | ⟨_hev,_he,_hEl⟩
  all_goals rcases hRows.2 with h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

private theorem odd_seven_classification
    (e u : Nat → Nat) (E L w : Nat)
    (hRows : SevenCenterOutgoing u L w)
    (hE : SevenCenterIncoming e u E w)
    (hEq : OddCenterEquations e u L w) :
    nextColumns (nextColumns (nextColumns u L) L) L w=2 ∧ nextColumns (nextColumns (nextColumns u L) L) L (w+1)=6 := by
  obtain ⟨_hUc,_hTc,_hRc,_hQc,_hUBc,_hTBc,_hRBc⟩ := hEq
  obtain ⟨_he,_hEB,_hEl⟩ := hE
  all_goals rcases hRows.2 with h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega

private theorem odd_eight_classification
    (e u : Nat → Nat) (E L w : Nat)
    (hRows : EightCenterOutgoing u L w)
    (hE : EightCenterIncoming e u E w)
    (hEq : OddCenterEquations e u L w) :
    OddCResidual e u E L w := by
  obtain ⟨_hUc,_hTc,_hRc,_hQc,_hUBc,_hTBc,_hRBc⟩ := hEq
  rcases hE with ⟨_hev,_he,_hEB,_hEl⟩ | ⟨_hev,_he,_hEB,_hEBn,_hEl⟩ |
    ⟨_hev,_he,_hEB,_hEBn,_hEl⟩
  all_goals
    change e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
      u w=9 ∧ nextColumns u L w=9 ∧ nextColumns (nextColumns u L) L w=9 ∧
      nextColumns (nextColumns (nextColumns u L) L) L w=0 ∧
      carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
      carry (nextColumns u L) (w+1)=1 ∧ carry (nextColumns u L) (L-(w+1))=0 ∧
      carry (nextColumns (nextColumns u L) L) (w+1)=1 ∧
      carry (nextColumns (nextColumns u L) L) (L-(w+1))=1
  all_goals rcases hRows.2 with h | h | h | h | h | h
  all_goals
    rcases h with ⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,_hrl⟩
    omega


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

private theorem derive_odd_center_equations
    (e u : Nat → Nat) (E L w : Nat)
    (he : Admissible E e) (hE : E=2*(w+1)) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0) :
    OddCenterEquations e u L w := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  have hL : L=2*(w+1)+1 := by omega
  have hvE : w+1<E := by omega
  have hvL : w+1<L := by omega
  have hMirrorIndex : E-1-(w+1)=w := by omega
  have hMirror : e (w+1)=e w := by
    have h := he.2.2.2.1 (w+1) hvE
    rw [hMirrorIndex] at h
    exact h
  have hExt : extended e E (w+1)=(e w+carry e (w+1))%10 := by
    simp only [extended,if_pos hvE,output,hMirror]
  have hUc : u (w+1)=2*((e w+carry e (w+1))%10) := by
    have h0 := even_center_overflow e (w+1) (by simpa only [hE] using heg)
    have h : nextColumns e E (w+1)=2*extended e E (w+1) := by
      simpa only [← hE] using h0
    rw [heu (w+1) hvL,hExt] at h
    exact h
  have hTc : T (w+1)=2*((u (w+1)+carry u (w+1))%10) := by
    have h := odd_center_no_overflow u (w+1) (by simpa only [hL] using hU0)
    simpa only [← hL] using h
  have hRc : R (w+1)=2*((T (w+1)+carry T (w+1))%10) := by
    have h := odd_center_no_overflow T (w+1) (by simpa only [hL] using hT0)
    simpa only [← hL] using h
  have hQc : Q (w+1)=2*((R (w+1)+carry R (w+1))%10) := by
    have h := odd_center_no_overflow R (w+1) (by simpa only [hL] using hR0)
    simpa only [← hL] using h
  have hIndex : L-(w+1)=(w+1)+1 := by omega
  have hCut (p : Nat → Nat) :
      carry p (L-(w+1))=(p (w+1)+carry p (w+1))/10 := by
    rw [hIndex]
    rfl
  exact ⟨hUc,hTc,hRc,hQc,hCut u,hCut T,hCut R⟩

private theorem odd_q_two_center_six_impossible
    (q : Nat → Nat) (L w : Nat)
    (hq : Admissible L q) (hw0 : 1≤w) (hL : L=2*(w+1)+1)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hPorts : OrdinaryCenterPorts q L w)
    (hQTwo : q w=2) (hQSix : q (w+1)=6)
    (hGamma : carry (nextColumns (nextColumns q L) (L+1)) (L+1-(w+1))=0) :
    False := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  change carry S (L+1)=0 at hs0
  change carry Z (L+1-(w+1))=0 at hGamma
  obtain ⟨hPrevious,hQLow,hQBackPrevious,hQBack,hSLow,_hSBack,_hZLow,_hZBack⟩ := hPorts
  change carry S w=0 at hSLow
  have hw : w<L := by omega
  have hvN : w+1<L+1 := by omega
  have hN : L+1=2*(w+1)+2 := by omega
  have hSAdm : Admissible (L+1) S := by
    have hWidth : nextWidth q L=L+1 := by simp [nextWidth,hg]
    simpa only [hWidth] using NormalizationBridge.admissible_next q L hq
  have hZAdm : Admissible (L+1) Z := by
    have hWidth : nextWidth S (L+1)=L+1 := by simp [nextWidth,hs0]
    simpa only [hWidth] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hQLowNext : carry q (w+1)=0 := by
    change (q w+carry q w)/10=0
    rw [hQTwo,hQLow]
  have hQLowNextNext : carry q ((w+1)+1)=0 := by
    change (q (w+1)+carry q (w+1))/10=0
    rw [hQSix,hQLowNext]
  have hRightRoom : (w+1)+1<L := by omega
  have hQIndex : L-1-((w+1)+1)=w := by omega
  have hQMirror : q ((w+1)+1)=2 := by
    have h := hq.2.2.2.1 ((w+1)+1) hRightRoom
    rw [hQIndex,hQTwo] at h
    exact h
  have hExt : extended q L ((w+1)+1)=2 := by
    simp only [extended,if_pos hRightRoom,output,hQMirror,hQLowNextNext]
  have hS8 : S (w+1)=8 := by
    have h0 := odd_center_overflow q (w+1) (by simpa only [hL] using hg)
    have h : S (w+1)=(q (w+1)+carry q (w+1))%10+
        extended q L ((w+1)+1) := by
      simpa only [← hL] using h0
    rw [hQSix,hQLowNext,hExt] at h
    exact h
  have hQBackIndex : L-w+1=L-(w-1) := by omega
  have hS12 : S w=12 := by
    have h := next_column_overflow_interior q L w (by omega) hw hq.2.2.2.1 hg
    rw [hQBackIndex,hQLowNext,hQBackPrevious,hQTwo,hPrevious,hQLow,hQBack] at h
    exact h
  have hSLowNext : carry S (w+1)=1 := by
    change (S w+carry S w)/10=1
    rw [hS12,hSLow]
  have hZ17 : Z (w+1)=17 :=
    even_pair_emission S (L+1) (w+1) 8 1 hSAdm hN hs0 hS8 hSLowNext
  have hBack := (folded_carry_transition Z (L+1) (w+1) hvN hZAdm.2.2.2.1).2
  rw [hGamma,hZ17] at hBack
  omega



theorem exact_continuation_profiles_force_second_center_gap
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
    (hProfile : ContinuationCenterProfile e u E L w)
    (hPorts : OrdinaryCenterPorts (nextColumns (nextColumns (nextColumns u L) L) L) L w)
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
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQ1
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change OrdinaryCenterPorts Q L w at hPorts
  change ∀ j, j<L+1 → W j≤9 at hsmall
  have hTAdm : Admissible L T := by
    have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]
    simpa only [hWidth] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    have hWidth : nextWidth T L=L := by simp [nextWidth,hT0]
    simpa only [hWidth] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    have hWidth : nextWidth R L=L := by simp [nextWidth,hR0]
    simpa only [hWidth] using NormalizationBridge.admissible_next R L hRAdm
  obtain ⟨hw,hwN,hHalfQ⟩ := center_room A E L w hAE hEL hHalf
  obtain ⟨hPrev,hQL,hQBP,hQB,hSL,hSB,hZL,hZB⟩ := hPorts
  have hPoint := Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    Q L w hQAdm hw0 hw hQ1 hS0 hZ0 hPrev hQL hQBP hQB hSL hSB hZL hZB
    (hsmall w hwN)
  rcases center_width_cases A E L w hAE hEL hHalf hGap with
    ⟨_hAEven,hLEven⟩ | ⟨_hAOdd,hEOdd,hLOdd⟩
  · have hIndex := even_width_index L w hLEven
    have hUEqual : carry u (L-(w+1))=carry u (w+1) := by rw [hIndex]
    have hTEqual : carry T (L-(w+1))=carry T (w+1) := by rw [hIndex]
    have hREqual : carry R (L-(w+1))=carry R (w+1) := by rw [hIndex]
    have hCases : Q w=1 ∨ Q w=4 ∨ Q w=9 := by
      rcases hProfile with ⟨hFour,_hIncoming⟩ | ⟨hSeven,_hIncoming⟩ | ⟨hEight,_hIncoming⟩
      · exact False.elim (even_four_classification u L w hFour hUEqual hTEqual hREqual)
      · rcases even_seven_classification u L w hSeven hUEqual hTEqual hREqual with hOne | hNine
        · exact Or.inl hOne
        · exact Or.inr (Or.inr hNine)
      · exact Or.inr (Or.inl (even_eight_classification u L w hEight hUEqual hTEqual hREqual))
    rcases hCases with hOne | hFour | hNine
    · have hExit : Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 := Or.inr (Or.inl hOne)
      have hResult := Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction
        Q L w hQAdm hw0 hw hQ1 hS0 hZ0 hPrev hQL hQB hSL hSB hZL hZB hsmall hExit hHalfQ
      rcases hResult with hZero | hMargin
      · exact False.elim ((by decide : ¬ (1=0)) (hOne.symm.trans hZero))
      · exact False.elim (no_even_margin L w hLEven hMargin)
    · have hExit : Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 := Or.inr (Or.inr (Or.inr hFour))
      have hResult := Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction
        Q L w hQAdm hw0 hw hQ1 hS0 hZ0 hPrev hQL hQB hSL hSB hZL hZB hsmall hExit hHalfQ
      rcases hResult with hZero | hMargin
      · exact False.elim ((by decide : ¬ (4=0)) (hFour.symm.trans hZero))
      · exact False.elim (no_even_margin L w hLEven hMargin)
    · obtain ⟨hBack,_hSBack,_hZBack,_hSValue,_hZValue,_hWValue,hLow,_hSLow,_hZLow⟩ :=
        hPoint.2.2.2 hNine
      rw [hIndex,hLow] at hBack
      exact False.elim ((by decide : ¬ (1=0)) hBack)
  · have hEq := derive_odd_center_equations e u E L w he hEOdd hEL heg heu hU0 hT0 hR0
    have hCases : OddCResidual e u E L w ∨ (Q w=2 ∧ Q (w+1)=6) := by
      rcases hProfile with ⟨hFour,hIncoming⟩ | ⟨hSeven,hIncoming⟩ | ⟨hEight,hIncoming⟩
      · exact Or.inr (odd_four_classification e u E L w hFour hIncoming hEq)
      · exact Or.inr (odd_seven_classification e u E L w hSeven hIncoming hEq)
      · exact Or.inl (odd_eight_classification e u E L w hEight hIncoming hEq)
    rcases hCases with hC | ⟨hTwo,hSix⟩
    · obtain ⟨hE6,hELow,hEBack,hU9,hT9,hR9,hQ0,hULow,hUBack,
        hTLow,hTBack,hRLow,hRBack⟩ := hC
      have hCore : ElevenSixFourteenAfterFourPhaseFiveCCenterCore.PhaseFiveCCenterProfile e u E L w :=
        ⟨hE6,hELow,hEBack,hU9,hT9,hR9,hQ0,hULow,hUBack,hTLow,hTBack,hRLow,hRBack,
          hPrev,hQL,hQBP,hQB,hSL,hSB,hZL,hZB⟩
      exact ElevenSixFourteenAfterFourPhaseFiveCCenterCore.exact_phase_five_c_profile_forces_second_center_gap
        e u A E L w he hu hAE hEL hw0 hHalf heg heu hU0 hT0 hR0 hQ1 hS0 hZ0 hCore hsmall
    · have hGamma : carry Z (L+1-(w+1))=0 := (hPoint.2.1 hTwo).2
      exact False.elim (odd_q_two_center_six_impossible Q L w hQAdm hw0 hLOdd hQ1 hS0
        ⟨hPrev,hQL,hQBP,hQB,hSL,hSB,hZL,hZB⟩ hTwo hSix hGamma)


#print axioms exact_continuation_profiles_force_second_center_gap

end P196.Direct196Nongrowth.ElevenSixFourteenAfterFourUniversalSecondCenterCore
