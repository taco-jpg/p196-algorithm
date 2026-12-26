import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing
import P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter

/-! Preserve the same repeated-zero successor and append its Q-column filter and correlated cuts. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem following_q_le_twelve
    (x t r q eta theta phi : Nat)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (hRows : ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows x t r q eta theta phi) :
    q≤12 := by
  unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows
  rcases hRows with h | h | h | h | h <;> omega

private theorem following_filtered_cuts
    (x t r q eta theta phi : Nat)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (hRows : ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows x t r q eta theta phi)
    (hCover : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=5 ∨
      q=6 ∨ q=7 ∨ q=9 ∨ q=10 ∨ q=11) :
    (x=17 ∧ t=15 → theta≤phi) ∧ (x=18 → theta+phi≤1) := by
  unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows
  constructor
  · intro hMode
    rcases hRows with h | h | h | h | h <;> omega
  · intro hMode
    rcases hRows with h | h | h | h | h <;> omega

theorem same_rows_five_four_five_repeat_zero_filtered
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
(
(
    (

     (
   (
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
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 →
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ElevenFiveFourFiveNextScalar.NineRows (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=1 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1 ∧
    e p=8 ∧ carry e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0 ∧
    a p=3+9*carry a (A-p) ∧ carry a (p+1)=carry a (A-p) ∧
    carry a (A-p)≤1 ∧ carry a p=carry a (A-k) ∧
    (a k=5 ∨ a k=14) ∧ carry a (A-k)≤1
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    carry Q (L-k)=0 ∧ carry Q (L-p)=0 ∧ carry Q p=0 ∧
    S k=10 ∧ S p=5 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧
    carry S p=1 ∧ carry S (L+1-p)=0 ∧
    Z k=1 ∧ carry Z k=0 ∧ carry Z p=0 ∧
    Z p=11+carry S (L+1-(p+1)) ∧ carry Z (L+1-p)=1 ∧
    W k=3 ∧
    W p=2+2*carry S (L+1-(p+1))+carry Z (L+1-(p+1)) ∧
    carry S (L+1-(p+1))≤1 ∧ carry Z (L+1-(p+1))≤1
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 → k+1<A/2
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
let r := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (carry u (L-(r+1))≤1 ∧ carry T (L-(r+1))≤1 ∧ carry R (L-(r+1))≤1 ∧
      ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows (u r) (T r) (R r) (Q r)
        (carry u (L-(r+1))) (carry T (L-(r+1))) (carry R (L-(r+1)))) ∧
    2≤e r ∧ e r≤13 ∧
    carry a (r+1)=carry a (A-r) ∧ carry a (A-r)≤1 ∧
    ((u r=9 ∧ e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
        a r=7+9*carry a (A-r)) ∨
     (u r=14 ∧ e r=6 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
        a r=3+9*carry a (A-r)) ∨
     (u r=17 ∧ e r=9 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
        carry e (E-(r+1))=0 ∧ a r=6+9*carry a (A-r)) ∨
     (u r=18 ∧ e r=9 ∧ carry e (E-r)=1 ∧ carry e (r+1)=0 ∧
        carry e (E-(r+1))=1 ∧ a r=6+9*carry a (A-r)))
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let r := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let theta := carry T (L-(r+1))
    let phi := carry R (L-(r+1))
    (Q r=0 ∨ Q r=1 ∨ Q r=2 ∨ Q r=4 ∨ Q r=5 ∨
      Q r=6 ∨ Q r=7 ∨ Q r=9 ∨ Q r=10 ∨ Q r=11) ∧
    (u r=17 ∧ T r=15 → theta≤phi) ∧
    (u r=18 → theta+phi≤1)
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing.same_rows_five_four_five_repeat_zero_following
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
  let k := m+1
  let p := k+1
  let r := p+1
  change Q j=4 → Q m=5 → Q k=5 → _
  intro hQFour hQFive hQRepeat
  have hCenter := hParent.1.2 hQFour hQFive hQRepeat
  change p<A/2 at hCenter
  have hr0 : 0<r := Nat.zero_lt_succ p
  have hrL : r<L := by dsimp [r]; omega
  have hPrevious : r-1=p := Nat.add_sub_cancel p 1
  have hRepeated := hParent.1.1.1.2 hQFour hQFive hQRepeat
  have hQPrevious : Q p=0 := hRepeated.2.2.2.1
  have hOutputs := hParent.1.1.2 hQFour hQFive hQRepeat
  obtain ⟨_hQBackK,hQBackP,hQLowP,_hSK,hSP,_hSLowK,_hSBackK,
    hSLowP,_hSBackP,_hZK,_hZLowK,hZLowP,hZP,_hZBackP,
    _hWK,_hWP,hSInner,_hZInner⟩ := hOutputs
  change carry Q (L-p)=0 at hQBackP
  change carry Q p=0 at hQLowP
  change S p=5 at hSP
  change carry S p=1 at hSLowP
  change carry Z p=0 at hZLowP
  change Z p=11+carry S (L+1-(p+1)) at hZP
  change carry S (L+1-(p+1))≤1 at hSInner
  have hQLowR : carry Q r=0 := by
    change (Q p+carry Q p)/10=0
    rw [hQPrevious,hQLowP]
  have hSLowR : carry S r=0 := by
    change (S p+carry S p)/10=0
    rw [hSP,hSLowP]
  have hZLowR : carry Z r=1 := by
    change (Z p+carry Z p)/10=1
    rw [hZP,hZLowP,Nat.add_zero]
    omega
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hTZero : carry T L=0 := hT0
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTZero] using NormalizationBridge.admissible_next T L hTAdm
  have hRZero : carry R L=0 := hR0
  have hQAdm : Admissible L Q := by
    simpa [nextWidth,hRZero] using NormalizationBridge.admissible_next R L hRAdm
  have hIncoming := hParent.2 hQFour hQFive hQRepeat
  obtain ⟨hEta,hTheta,hPhi,hRows⟩ := hIncoming.1
  have hQBound := following_q_le_twelve
    (u r) (T r) (R r) (Q r)
    (carry u (L-(r+1))) (carry T (L-(r+1))) (carry R (L-(r+1)))
    hEta hTheta hPhi hRows
  have hWSmall : W r≤9 := hSmall r (by omega)
  have hCover := ElevenFiveFourZeroPreviousQColumnFilter.physical_zero_previous_q_column_filter
    Q L r hQAdm hr0 hrL hQg hS0 hZ0
    (by simpa only [hPrevious] using hQPrevious) hQLowR
    (by simpa only [hPrevious] using hQBackP)
    hSLowR hZLowR hQBound hWSmall
  have hCuts := following_filtered_cuts
    (u r) (T r) (R r) (Q r)
    (carry u (L-(r+1))) (carry T (L-(r+1))) (carry R (L-(r+1)))
    hEta hTheta hPhi hRows hCover
  exact ⟨hCover,hCuts⟩

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.same_rows_five_four_five_repeat_zero_filtered
