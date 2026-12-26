import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero

/-! Retain the entire repeated-five parent and append the actual S/Z/W outputs.
All reflected S/Z carries use width L+1 and the SAME k,p=k+1.
This is a conditional source-only extension, with no added public hypothesis. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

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

private theorem nongrowth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hNG : carry q N=0) (hi : i<N) :
    nextColumns q N i =
      (q i+carry q i)%10 + (q i+carry q (N-(i+1)))%10 := by
  have he := folded_emission_no_overflow q N i hi hq.2.2.2.1 hNG
  have hind : N-1-i=N-(i+1) := by omega
  simpa only [hind] using he

private theorem next_room (A E L k : Nat)
    (hAE : E=A+1) (hEL : L=E+1) (hGap : k<A/2) :
    k<L ∧ k+1<L ∧ k<L+1 ∧ k+1<L+1 := by
  omega

private theorem bit_div_zero (b : Nat) (hb : b≤1) : b/10=0 := by
  omega

private theorem five_div_zero (b : Nat) (hb : b≤1) : (5+b)/10=0 := by
  omega

private theorem five_emission (b : Nat) (hb : b≤1) :
    (5+1)%10+(5+b)%10=11+b := by
  omega

private theorem eleven_back_one (s z : Nat) (hs : s≤1) (hz : z≤1) :
    (11+s+z)/10=1 := by
  omega

private theorem eleven_emission (s z : Nat) (hs : s≤1) (hz : z≤1) :
    (11+s+0)%10+(11+s+z)%10=2+2*s+z := by
  omega

theorem same_rows_five_four_five_repeat_zero_outputs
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
    ) := by
  have hParent :=
    ElevenSixFourteenSwappedRFiveFourFiveRepeatZero.same_rows_five_four_five_repeat_zero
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
  change Q j=4 → Q m=5 → Q k=5 → _
  intro hQFour hQFive hQRepeat
  have hSelected := hParent.1.1.2 hQFour hQFive
  obtain ⟨_hRows,hCuts,_hRLow,hQLowK,_hIncoming,hKBefore⟩ := hSelected
  change carry u k=0 ∧ carry u (L-k)=0 ∧
    carry T k=1 ∧ carry T (L-k)=0 ∧
    carry R (L-k)=1 ∧ carry Q (L-m)=0 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0 at hCuts
  change carry Q k=0 at hQLowK
  change k<A/2 at hKBefore
  obtain ⟨_hULow,_hUBack,_hTLow,_hTBack,_hRBack,
    hQBackM,hSLowK,hSBackK,hZLowK⟩ := hCuts
  have hRepeated := hParent.2 hQFour hQFive hQRepeat
  have hQZero : Q p=0 := hRepeated.2.2.2.1
  have hRoom := next_room A E L k hAE hEL hKBefore
  have hkL : k<L := hRoom.1
  have hpL : p<L := hRoom.2.1
  have hkH : k<L+1 := hRoom.2.2.1
  have hpH : p<L+1 := hRoom.2.2.2
  have hkPos : 0<k := Nat.zero_lt_succ m
  have hpPos : 0<p := Nat.zero_lt_succ k
  have hkPrev : k-1=m := Nat.add_sub_cancel m 1
  have hpPrev : p-1=k := Nat.add_sub_cancel k 1
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hQG : carry Q L=1 := hQg
  have hSNG : carry S (L+1)=0 := hS0
  have hZNG : carry Z (L+1)=0 := hZ0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa [nextWidth,hRNG] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    simpa [nextWidth,hQG] using NormalizationBridge.admissible_next Q L hQAdm
  have hZAdm : Admissible (L+1) Z := by
    simpa [nextWidth,hSNG] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hQInnerK : carry Q (L-(k+1))≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hQInnerP : carry Q (L-(p+1))≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-(p+1)) (Nat.sub_le L (p+1))
  have hQBackK : carry Q (L-k)=0 := by
    rw [back_equation Q L k hQAdm hkL,hQRepeat]
    exact five_div_zero _ hQInnerK
  have hQBackP : carry Q (L-p)=0 := by
    rw [back_equation Q L p hQAdm hpL,hQZero,Nat.zero_add]
    exact bit_div_zero _ hQInnerP
  have hQLowP : carry Q p=0 := by
    change (Q k+carry Q k)/10=0
    rw [hQRepeat,hQLowK]
  have hSK : S k=10 := by
    have hBalance := growth_identity Q L k hQAdm hQG hkPos hkL
    change S k+10*carry Q (L-(k-1)) =
      (Q k+carry Q k)%10+Q (k-1)+carry Q (L-k) at hBalance
    simpa only [hkPrev,hQBackM,hQRepeat,hQLowK,hQFive,hQBackK,
      Nat.mul_zero,Nat.add_zero] using hBalance
  have hSP : S p=5 := by
    have hBalance := growth_identity Q L p hQAdm hQG hpPos hpL
    change S p+10*carry Q (L-(p-1)) =
      (Q p+carry Q p)%10+Q (p-1)+carry Q (L-p) at hBalance
    simpa only [hpPrev,hQBackK,hQZero,hQLowP,hQRepeat,hQBackP,
      Nat.mul_zero,Nat.add_zero] using hBalance
  have hSInner : carry S (L+1-(p+1))≤1 :=
    carry_bounded S (L+1) hSAdm.2.2.1
      (L+1-(p+1)) (Nat.sub_le (L+1) (p+1))
  have hZInner : carry Z (L+1-(p+1))≤1 :=
    carry_bounded Z (L+1) hZAdm.2.2.1
      (L+1-(p+1)) (Nat.sub_le (L+1) (p+1))
  have hSBackP : carry S (L+1-p)=0 := by
    rw [back_equation S (L+1) p hSAdm hpH,hSP]
    exact five_div_zero _ hSInner
  have hZK : Z k=1 := by
    have hEmission := nongrowth_identity S (L+1) k hSAdm hSNG hkH
    change Z k=(S k+carry S k)%10+(S k+carry S (L+1-p))%10 at hEmission
    simpa only [hSK,hSLowK,hSBackP] using hEmission
  have hSLowP : carry S p=1 := by
    change (S k+carry S k)/10=1
    rw [hSK,hSLowK]
  have hZLowP : carry Z p=0 := by
    change (Z k+carry Z k)/10=0
    rw [hZK,hZLowK]
  have hZP : Z p=11+carry S (L+1-(p+1)) := by
    have hEmission := nongrowth_identity S (L+1) p hSAdm hSNG hpH
    change Z p=(S p+carry S p)%10+
      (S p+carry S (L+1-(p+1)))%10 at hEmission
    rw [hSP,hSLowP] at hEmission
    exact hEmission.trans (five_emission _ hSInner)
  have hZBackP : carry Z (L+1-p)=1 := by
    rw [back_equation Z (L+1) p hZAdm hpH,hZP]
    exact eleven_back_one _ _ hSInner hZInner
  have hWK : W k=3 := by
    have hEmission := nongrowth_identity Z (L+1) k hZAdm hZNG hkH
    change W k=(Z k+carry Z k)%10+(Z k+carry Z (L+1-p))%10 at hEmission
    simpa only [hZK,hZLowK,hZBackP] using hEmission
  have hWP : W p=2+2*carry S (L+1-(p+1))+carry Z (L+1-(p+1)) := by
    have hEmission := nongrowth_identity Z (L+1) p hZAdm hZNG hpH
    change W p=(Z p+carry Z p)%10+
      (Z p+carry Z (L+1-(p+1)))%10 at hEmission
    rw [hZP,hZLowP] at hEmission
    exact hEmission.trans (eleven_emission _ _ hSInner hZInner)
  exact ⟨hQBackK,hQBackP,hQLowP,hSK,hSP,hSLowK,hSBackK,
    hSLowP,hSBackP,hZK,hZLowK,hZLowP,hZP,hZBackP,hWK,hWP,
    hSInner,hZInner⟩

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs.same_rows_five_four_five_repeat_zero_outputs
