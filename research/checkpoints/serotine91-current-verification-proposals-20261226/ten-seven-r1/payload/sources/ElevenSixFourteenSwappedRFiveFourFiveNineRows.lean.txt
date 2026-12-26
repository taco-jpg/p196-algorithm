import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap
import P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical

/-!
Preserve the entire selected-row Q5 center parent and attach the nine-row
classification at the SAME next index. Every physical premise is projected
or derived from that parent; no new room or predecessor hypothesis is added.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem half_room (A E L k : Nat)
    (_hAE : E=A+1) (_hEL : L=E+1) (_hk : k<A/2) :
    k<L ∧ k<L+1 := by
  constructor <;> omega

private theorem successor_index (m : Nat) :
    0<m+1 ∧ (m+1)-1=m := by
  constructor <;> omega

theorem same_rows_five_four_five_next_nine_rows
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
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveCenterGap.same_rows_five_four_five_next_center_gap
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
  change Q j=4 → Q m=5 → _
  intro hQFour hQFive
  have hSelected := hParent.2 hQFour hQFive
  obtain ⟨_hRows,hCuts,hRK,hQK,hIncoming,hKBefore⟩ := hSelected
  change carry u k=0 ∧ carry u (L-k)=0 ∧
    carry T k=1 ∧ carry T (L-k)=0 ∧
    carry R (L-k)=1 ∧ carry Q (L-m)=0 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0 at hCuts
  change carry R k=0 at hRK
  change carry Q k=0 at hQK
  change k<A/2 at hKBefore
  obtain ⟨hUK,hUB,hTK,hTB,hRB,hQB,hSK,hSB,hZK⟩ := hCuts
  have hUCases : u k=2 ∨ u k=3 ∨ u k=4 := hIncoming.1
  obtain ⟨hkL,hkLarge⟩ := half_room A E L k hAE hEL hKBefore
  have hk0 : 0<k := (successor_index m).1
  have hKM : k-1=m := (successor_index m).2
  have hPrevious : Q (k-1)=5 ∧ carry Q (L-(k-1))=0 := by
    rw [hKM]
    exact ⟨hQFive,hQB⟩
  change (∀ p, p<L+1 → W p≤9) at hSmall
  have hWK : W k≤9 := hSmall k hkLarge
  exact ElevenFiveFourFiveNextPhysical.physical_five_tail_nine_rows
    u L k hu hk0 hkL hU0 hT0 hR0 hQg hS0 hZ0 hUCases
    hPrevious ⟨hUK,hUB,hTK,hTB,hRK,hRB,hQK,hSK,hSB,hZK⟩ hWK

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows.same_rows_five_four_five_next_nine_rows
