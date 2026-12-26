import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows
import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero

/-! Preserve the whole nine-row parent and attach the exact repeated-five successor.
No new public premise, index, room assumption or orbit occurrence is introduced. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem successor_room (A k : Nat) (h : k<A/2) : k+1<A := by
  omega

private theorem selected_five_row
    (x t r q eta theta phi : Nat)
    (h : ElevenFiveFourFiveNextScalar.NineRows x t r q eta theta phi)
    (hFive : q=5) :
    x=2 ∧ t=5 ∧ r=12 ∧ q=5 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  rcases h with h | h | h | h | h | h | h | h | h
  · have hQ : q=9 := h.2.2.2.1
    omega
  · have hQ : q=4 := h.2.2.2.1
    omega
  · exact h
  · have hQ : q=6 := h.2.2.2.1
    omega
  · have hQ : q=9 := h.2.2.2.1
    omega
  · have hQ : q=13 := h.2.2.2.1
    omega
  · have hQ : q=14 := h.2.2.2.1
    omega
  · have hQ : q=15 := h.2.2.2.1
    omega
  · have hQ : q=9 := h.2.2.2.1
    omega

theorem same_rows_five_four_five_repeat_zero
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
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveNineRows.same_rows_five_four_five_next_nine_rows
      a e u A E L i ha he hu hAE hEL hag heg hae heu
      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile
  refine ⟨hParent,?_⟩
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let j := (i+1)+1
  let m := j+1
  let k := m+1
  change Q j=4 → Q m=5 → Q k=5 → _
  intro hQFour hQFive hQRepeat
  have hSelected := hParent.1.2 hQFour hQFive
  obtain ⟨_hRows,hCuts,hRLow,_hQK,hIncoming,hKBefore⟩ := hSelected
  change carry u k=0 ∧ carry u (L-k)=0 ∧
    carry T k=1 ∧ carry T (L-k)=0 ∧
    carry R (L-k)=1 ∧ carry Q (L-m)=0 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0 at hCuts
  change carry R k=0 at hRLow
  change k<A/2 at hKBefore
  have hULow : carry u k=0 := hCuts.1
  have hTLow : carry T k=1 := hCuts.2.2.1
  have hNine := hParent.2 hQFour hQFive
  change ElevenFiveFourFiveNextScalar.NineRows (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) at hNine
  have hPick := selected_five_row (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
    hNine hQRepeat
  obtain ⟨hUTwo,hTFive,hRTwelve,_hRepeat,hUBack,hTBack,hRBack⟩ := hPick
  have hULowNext : carry u (k+1)=0 := by
    change (u k+carry u k)/10=0
    rw [hUTwo,hULow]
  have hTLowNext : carry T (k+1)=0 := by
    change (T k+carry T k)/10=0
    rw [hTFive,hTLow]
  have hRLowNext : carry R (k+1)=1 := by
    change (R k+carry R k)/10=1
    rw [hRTwelve,hRLow]
  obtain ⟨_hUCases,hEAt,hEBack,hELowNext,hAAt,hALowNext,
    _hABounded,_hALow,_hELow,_hPreviousA,_hPreviousBack⟩ := hIncoming
  have hETen : e k=10 := by
    change e k=u k+8 at hEAt
    rw [hUTwo] at hEAt
    exact hEAt
  have hAPrevious : a k=5+9*carry a (A-k) := by
    change a k=u k+3+9*carry a (A-k) at hAAt
    rw [hUTwo] at hAAt
    exact hAAt
  have hRoom : k+1<A := successor_room A k hKBefore
  exact ElevenFiveFourFiveRepeatZero.physical_five_repeat_zero_following
    a e u A E L k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom
    hETen hEBack hELowNext hAPrevious hALowNext
    hULowNext hUBack hTLowNext hTBack hRLowNext hRBack

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.same_rows_five_four_five_repeat_zero
