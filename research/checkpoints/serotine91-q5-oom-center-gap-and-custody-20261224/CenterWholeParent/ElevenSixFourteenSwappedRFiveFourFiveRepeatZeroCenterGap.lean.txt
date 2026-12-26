import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs
import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap

/-! Preserve the complete repeated-five S/Z/W parent and append its finite next-center gap. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem same_rows_five_four_five_repeat_zero_center_gap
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
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.same_rows_five_four_five_repeat_zero_outputs
      a e u A E L i ha he hu hAE hEL hag heg hae heu
      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile
  refine ⟨hParent,?_⟩
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  let k := m+1
  let p := k+1
  change Q j=4 → Q m=5 → Q k=5 → p<A/2
  intro hQFour hQFive hQRepeat
  have hPrior := hParent.1
  have hSelected := hPrior.1.1.2 hQFour hQFive
  obtain ⟨_hRows,_hCuts,_hRLow,_hQLow,_hIncoming,hBeforeK⟩ := hSelected
  change k<A/2 at hBeforeK
  have hRepeated := hPrior.2 hQFour hQFive hQRepeat
  change u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=1 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1 ∧
    e p=8 ∧ carry e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0 ∧
    a p=3+9*carry a (A-p) ∧ carry a (p+1)=carry a (A-p) ∧
    carry a (A-p)≤1 ∧ carry a p=carry a (A-k) ∧
    (a k=5 ∨ a k=14) ∧ carry a (A-k)≤1 at hRepeated
  obtain ⟨_hUP,_hTP,_hRP,_hQP,_hUBackR,_hTBackR,hRBackR,
    hULowR,hTLowR,hRLowR,hEP,_hELowP,hEBackP,hELowR,
    hAP,_hALowR,_hABit,_hALowP,hAK,_hAKBit⟩ := hRepeated
  exact ElevenFiveFourFiveRepeatZeroCenterGap.physical_repeat_zero_center_gap
    a e u A E L k ha he hu hAE hEL heg heu hU0 hT0 hBeforeK
    hAK hAP hEP hELowR hEBackP hULowR hTLowR hRLowR hRBackR

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.same_rows_five_four_five_repeat_zero_center_gap
