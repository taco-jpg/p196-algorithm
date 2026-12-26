import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered
import P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming

/-! Preserve the whole SAME repeated-zero filtered parent and attach its U=9
successor using the accepted narrow point and both offset-seven A/E alternatives. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem following_u_nine
    (x t r q eta theta phi : Nat)
    (hRows : ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows x t r q eta theta phi)
    (hX : x=9) :
    t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  unfold ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows at hRows
  rcases hRows with h | h | h | h | h <;> omega

theorem same_rows_five_four_five_repeat_zero_ten_seven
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
    u r=9 →
    let b := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (
u b=9 ∧ T b=9 ∧ R b=9 ∧ Q b=0 ∧
    carry u (L-(b+1))=1 ∧ carry T (L-(b+1))=1 ∧ carry R (L-(b+1))=1 ∧
    carry u (b+1)=0 ∧ carry T (b+1)=0 ∧ carry R (b+1)=1
    ) ∧
    (
6≤e b ∧ e b≤17 ∧
    ((e b=8 ∧ carry e (E-b)=0 ∧ carry e (b+1)=0 ∧
        a b=1+9*carry a (A-b) ∧
        carry a (b+1)=carry a (A-b) ∧ carry a (A-b)≤1) ∨
     (e b=17 ∧ carry e (E-b)=1 ∧ carry e (b+1)=1 ∧
        a b=9 ∧ carry a (A-b)=1 ∧ carry a (A-(b+1))=1 ∧
        carry a (b+1)=0 ∧ carry a (A-r)=0 ∧ carry a b=0 ∧ a r=7))
    )
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered.same_rows_five_four_five_repeat_zero_filtered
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
  let r := p+1
  let b := r+1
  change Q j=4 → Q m=5 → Q k=5 → u r=9 → _
  intro hQFour hQFive hQRepeat hURNine
  have hCenter := hParent.1.1.2 hQFour hQFive hQRepeat
  change p<A/2 at hCenter
  have hRepeated := hParent.1.1.1.1.2 hQFour hQFive hQRepeat
  change u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=1 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1 ∧
    e p=8 ∧ carry e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0 ∧
    a p=3+9*carry a (A-p) ∧ carry a (p+1)=carry a (A-p) ∧
    carry a (A-p)≤1 ∧ carry a p=carry a (A-k) ∧
    (a k=5 ∨ a k=14) ∧ carry a (A-k)≤1 at hRepeated
  obtain ⟨_hUP,_hTP,_hRP,_hQP,_hUBackR,_hTBackR,_hRBackR,
    hULowR,hTLowR,hRLowR,_hEP,_hELowP,_hEBackP,_hELowR,
    _hAP,_hALowR,_hABit,_hALowP,_hAK,_hAKBit⟩ := hRepeated
  have hIncoming := hParent.1.2 hQFour hQFive hQRepeat
  clear hParent
  obtain ⟨hRows,_hELower,_hEUpper,hALowB,_hABound,hProfiles⟩ := hIncoming
  have hEProfile : e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
      a r=7+9*carry a (A-r) := by
    rcases hProfiles with h | h | h | h
    · exact h.2
    · have hBad : u r = 14 := h.1
      exact False.elim ((by decide : (9 : Nat) ≠ 14) (hURNine.symm.trans hBad))
    · have hBad : u r = 17 := h.1
      exact False.elim ((by decide : (9 : Nat) ≠ 17) (hURNine.symm.trans hBad))
    · have hBad : u r = 18 := h.1
      exact False.elim ((by decide : (9 : Nat) ≠ 18) (hURNine.symm.trans hBad))
  obtain ⟨hER,hEBackR,hELowB,hAR⟩ := hEProfile
  have hNineRow := following_u_nine
    (u r) (T r) (R r) (Q r)
    (carry u (L-(r+1))) (carry T (L-(r+1))) (carry R (L-(r+1)))
    hRows.2.2.2 hURNine
  obtain ⟨hTR,hRR,_hQR,hUBackB,hTBackB,hRBackB⟩ := hNineRow
  have hULowB : carry u b=0 := by
    change (u r+carry u r)/10=0
    rw [hURNine,hULowR]
  have hTLowB : carry T b=0 := by
    change (T r+carry T r)/10=0
    rw [hTR,hTLowR]
  have hRLowB : carry R b=1 := by
    change (R r+carry R r)/10=1
    rw [hRR,hRLowR]
  have hPPositive : 1≤p := by dsimp [p,k,m,j]; omega
  have hRoom : r+1<A := by dsimp [r]; omega
  have hb0 : 0<b := Nat.zero_lt_succ r
  have hbA : b<A := hRoom
  have hbE : b<E := by omega
  have hbL : b<L := by omega
  have hPrevious : b-1=r := Nat.add_sub_cancel r 1
  have hEAt : nextColumns e E b=u b := heu b hbL
  have hGrowth := growth_identity e E b he heg hb0 hbE
  rw [hPrevious,hEAt,hER,hEBackR] at hGrowth
  have hOutput : output e b≤9 := output_bounded e b
  have hBackBound : carry e (E-b)≤1 :=
    carry_bounded e E he.2.2.1 (E-b) (Nat.sub_le E b)
  have hUpper : u b≤10 := by omega
  have hNarrow :=
    ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following
      u L b hu hbL hU0 hT0 hR0
      hULowB hUBackB hTLowB hTBackB hRLowB hRBackB hUpper
  have hNextNine : nextColumns e E (r+1)=9 := by
    change nextColumns e E b=9
    rw [hEAt]
    exact hNarrow.1
  have hPhysical := ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming
    a e A E r ha he hAE hag heg hae hRoom
    hER hEBackR hELowB hAR hALowB hNextNine
  exact ⟨hNarrow,hPhysical⟩

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.same_rows_five_four_five_repeat_zero_ten_seven
