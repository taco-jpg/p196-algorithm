import P196.Foundations.LychrelDigitSums

namespace P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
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

private theorem small_following_input
    (x t r eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 0=(x+eta)/10)
    (hT : t=x%10+(x+eta)%10)
    (hTB : 0=(t+theta)/10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hRB : 1=(r+phi)/10) :
    x=2 ∨ x=3 ∨ x=4 := by
  have hxSmall : x≤9 := by omega
  have hTSmall : t≤9 := by omega
  have hTLinear : t=2*x+eta := by omega
  have hxUpper : x≤4 := by omega
  have hxLower : 2≤x := by
    by_cases hSmall : x≤1
    · have htThree : t≤3 := by omega
      have hRLinear : r=2*t+1+theta := by omega
      omega
    · omega
  omega

private theorem growing_incoming_profile
    (e epsilon x : Nat)
    (heLower : 4≤e) (heUpper : e≤15)
    (hEpsilon : epsilon≤1)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (h : x=(e+1)%10+(e+epsilon)/10) :
    e=x+8 ∧ (e+epsilon)/10=1 ∧ (e+1)/10=1 := by
  have hxLower : 2≤x := by omega
  have hxUpper : x≤4 := by omega
  have heTen : 10≤e := by
    by_cases heEight : e≤8
    · have hQ : (e+epsilon)/10=0 := by omega
      have hM : (e+1)%10=e+1 := by omega
      omega
    · by_cases heNine : e=9
      · have hQ : (e+epsilon)/10≤1 := by omega
        have hM : (e+1)%10=0 := by omega
        omega
      · omega
  have hQ : (e+epsilon)/10=1 := by omega
  have hLow : (e+1)/10=1 := by omega
  exact ⟨by omega,hQ,hLow⟩

private theorem earlier_incoming_profile
    (a delta alpha back low x : Nat)
    (ha : a≤18) (hd : delta≤1) (hAlpha : alpha≤1)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (hBack : back=(a+alpha)/10)
    (hLow : low=(a+delta)/10)
    (hBalance : a+back=x+3+10*low) :
    a=x+3+9*back ∧ low=back ∧ back≤1 := by
  have hxLower : 2≤x := by omega
  have hxUpper : x≤4 := by omega
  by_cases hSmall : a≤8
  · have hB : back=0 := by omega
    have hL : low=0 := by omega
    exact ⟨by omega,by omega,by omega⟩
  · by_cases hNine : a=9
    · have hB : back≤1 := by omega
      have hL : low≤1 := by omega
      omega
    · have hB : back=1 := by omega
      have hL : low=1 := by omega
      exact ⟨by omega,by omega,by omega⟩

theorem physical_five_tail_incoming_profile
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=10)
    (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=5+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0)
    (hUB : carry u (L-(m+1))=0)
    (hTL : carry (nextColumns u L) (m+1)=1)
    (hTB : carry (nextColumns u L) (L-(m+1))=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    (u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1 := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hTNG : carry T L=0 := hT0
  have hTLk : carry T k=1 := hTL
  have hTBk : carry T (L-k)=0 := hTB
  have hRBk : carry R (L-k)=1 := hRB
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1
    (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
    (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBq := back_equation u L k hu hkL
  have hTBq := back_equation T L k hTAdm hkL
  have hRBq := back_equation R L k hRAdm hkL
  rw [hUB] at hUBq
  rw [hTBk] at hTBq
  rw [hRBk] at hRBq
  change 0=(u k+eta)/10 at hUBq
  change 0=(T k+theta)/10 at hTBq
  change 1=(R k+phi)/10 at hRBq
  have hind : L-1-k=L-(k+1) := by omega
  have hTF := folded_emission_no_overflow u L k hkL hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L k hkL hTAdm.2.2.2.1 hTNG
  rw [hind] at hTF hRF
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hTF
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hRF
  rw [hUL,Nat.add_zero] at hTF
  rw [hTLk] at hRF
  have hUCases := small_following_input (u k) (T k) (R k) eta theta phi
    hEta hTheta hPhi hUBq hTF hTBq hRF hRBq
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+carry e (E-k) := by omega
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowAt : carry e k=1 := hELow
  change u k=(e k+carry e k)%10+carry e (E-k) at hUIdentity
  rw [hELowAt,hEBack] at hUIdentity
  have hADelta : carry a (A-m)≤1 :=
    carry_bounded a A ha.2.2.1 (A-m) (Nat.sub_le A m)
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious] at hAGrowth
  have hAIdentity : e k+carry a (A-m)=output a k+5+carry a (A-k) := by omega
  have heLower : 4≤e k := by omega
  have heUpper : e k≤15 := by omega
  have hEProfile := growing_incoming_profile (e k) (carry e (E-(k+1))) (u k)
    heLower heUpper hEInner hUCases hUIdentity
  have hEBackOne : carry e (E-k)=1 := by
    rw [hEBack]
    exact hEProfile.2.1
  have hELowOne : carry e (k+1)=1 := by
    change (e k+carry e k)/10=1
    rw [hELowAt]
    exact hEProfile.2.2
  have hALowAt : carry a k=carry a (A-m) := hALow
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance : a k+carry a (A-k)=u k+3+10*carry a (k+1) := by
    rw [hEProfile.1] at hAIdentity
    omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowRecurrence : carry a (k+1)=(a k+carry a (A-m))/10 := by
    change (a k+carry a k)/10=(a k+carry a (A-m))/10
    rw [hALowAt]
  have hAProfile := earlier_incoming_profile (a k) (carry a (A-m))
    (carry a (A-(k+1))) (carry a (A-k)) (carry a (k+1)) (u k)
    (ha.2.2.1 k hkA) hADelta hAInner hUCases hABack hALowRecurrence hABalance
  have hPreviousCases : a m=5 ∨ a m=14 := by omega
  exact ⟨hUCases,hEProfile.1,hEBackOne,hELowOne,
    hAProfile.1,hAProfile.2.1,hAProfile.2.2,hALowAt,hELowAt,hPreviousCases,hADelta⟩

#print axioms physical_five_tail_incoming_profile
end P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore
