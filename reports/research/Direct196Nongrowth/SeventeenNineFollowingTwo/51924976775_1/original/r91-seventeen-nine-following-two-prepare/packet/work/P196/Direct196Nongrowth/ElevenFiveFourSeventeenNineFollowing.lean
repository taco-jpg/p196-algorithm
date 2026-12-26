import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing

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


private theorem low_one_balanced_input
    (a delta back lowNext c : Nat)
    (ha : a≤18) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10)
    (hLow : lowNext=(a+1)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    exact ⟨by omega,by omega⟩
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowOne : lowNext=1 := by omega
      exact ⟨by omega,by omega⟩
    · have hTen : 10≤a := by omega
      have hBackOne : back=1 := by omega
      have hLowOne : lowNext=1 := by omega
      exact ⟨by omega,by omega⟩

private theorem one_eleven_e_value
    (e delta back : Nat)
    (he : e≤11) (hDelta : delta≤1)
    (hBack : back=(e+delta)/10)
    (hBalance : 9=e%10+1+back) :
    e=8 ∧ back=0 := by
  by_cases hSmall : e≤8
  · have hBackZero : back=0 := by omega
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hBackZero] at hBalance
    exact ⟨by omega,hBackZero⟩
  · by_cases hNine : e=9
    · rw [hNine] at hBalance
      omega
    · have hTen : 10≤e := by omega
      have hBackOne : back=1 := by omega
      have hDiv : e/10=1 := by omega
      have hMod := Nat.mod_add_div e 10
      rw [hDiv] at hMod
      omega

private theorem bounded_low_one_zero_one_scalar
    (x t r q eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hTB : 1=(t+theta)/10)
    (hR : r=t%10+(t+theta)%10)
    (hRB : 1=(r+phi)/10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    r=9 ∧ q=0 ∧ theta=1 ∧ phi=1 ∧
    ((x=14 ∧ t=9 ∧ eta=0) ∨ (x=16 ∧ t=14 ∧ eta=1)) := by
  have hxLower : 9≤x := by omega
  by_cases hNine : x=9
  · have hEtaOne : eta=1 := by omega
    rw [hNine,hEtaOne] at hT
    omega
  · have hxTen : 10≤x := by omega
    have hTLinear : t+20=2*x+1+eta := by omega
    have hTLower : 9≤t := by omega
    have hTUpper : t≤14 := by omega
    by_cases hTNine : t=9
    · have hTheta : theta=1 := by omega
      rw [hTNine,hTheta] at hR
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=14 := by omega
      have hEta : eta=0 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inl ⟨hX,hTNine,hEta⟩⟩
    · have hTTen : 10≤t := by omega
      have hRLinear : r+20=2*t+theta := by omega
      have hRLower : 9≤r := by omega
      have hTFourteen : t=14 := by omega
      have hTheta : theta=1 := by omega
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=16 := by omega
      have hEta : eta=1 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inr ⟨hX,hTFourteen,hEta⟩⟩

private theorem six_sixteen_e_profile
    (e delta u back lowNext : Nat)
    (hLowBound : 6≤e) (hHighBound : e≤16) (hDelta : delta≤1)
    (hBack : back=(e+delta)/10) (hLow : lowNext=e/10)
    (hBalance : u=e%10+6+back)
    (hCases : u=14 ∨ u=16) :
    (u=14 ∧ e=8 ∧ back=0 ∧ lowNext=0) ∨
    (u=16 ∧ e=9 ∧ back=1 ∧ delta=1 ∧ lowNext=0) := by
  by_cases hSmall : e≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hBackZero] at hBalance
    rcases hCases with h | h
    · exact Or.inl ⟨h,by omega,hBackZero,hLowZero⟩
    · omega
  · by_cases hNine : e=9
    · have hBackBound : back≤1 := by omega
      have hBackDelta : back=delta := by omega
      have hLowZero : lowNext=0 := by omega
      rw [hNine] at hBalance
      rcases hCases with h | h
      · omega
      · exact Or.inr ⟨h,hNine,by omega,by omega,hLowZero⟩
    · have hTen : 10≤e := by omega
      have hBackOne : back=1 := by omega
      have hDiv : e/10=1 := by omega
      have hMod := Nat.mod_add_div e 10
      rw [hDiv] at hMod
      rcases hCases with h | h <;> omega

theorem actual_low_one_zero_one_back_one_following
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=0)
    (hTB : carry (nextColumns u L) (L-k)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R k=9 ∧ Q k=0 ∧
    carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=1 ∧ carry R (k+1)=1 ∧
    ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
     (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1))
 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBack := back_equation u L k hu hkL
  have hTBack := back_equation T L k hTAdm hkL
  have hRBack := back_equation R L k hRAdm hkL
  have hTBAt : carry T (L-k)=1 := hTB
  have hRBAt : carry R (L-k)=1 := hRB
  rw [hUB] at hUBack
  rw [hTBAt] at hTBack
  rw [hRBAt] at hRBack
  have hind : L-1-k=L-(k+1) := by omega
  have hT := folded_emission_no_overflow u L k hkL hu.2.2.2.1 hU0
  have hR := folded_emission_no_overflow T L k hkL hTAdm.2.2.2.1 hTNG
  have hQ := folded_emission_no_overflow R L k hkL hRAdm.2.2.2.1 hRNG
  rw [hind] at hT hR hQ
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hT
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hR
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQ
  have hTLAt : carry T k=0 := hTL
  have hRLAt : carry R k=1 := hRL
  rw [hUL] at hT
  rw [hTLAt,Nat.add_zero] at hR
  rw [hRLAt] at hQ
  have hRows := bounded_low_one_zero_one_scalar
    (u k) (T k) (R k) (Q k) eta theta phi
    hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack hQ
  obtain ⟨hRNine,hQZero,hThetaOne,hPhiOne,hCases⟩ := hRows
  have hRNext : carry R (k+1)=1 := by
    change (R k+carry R k)/10=1
    rw [hRNine,hRLAt]
  have hUNext : carry u (k+1)=1 := by
    change (u k+carry u k)/10=1
    rw [hUL]
    rcases hCases with h | h <;> rw [h.1]
  change R k=9 ∧ Q k=0 ∧ _
  refine ⟨hRNine,hQZero,hThetaOne,hPhiOne,hUNext,hRNext,?_⟩
  rcases hCases with ⟨hX,hTValue,hEtaValue⟩ | ⟨hX,hTValue,hEtaValue⟩
  · have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTValue,hTLAt]
    exact Or.inl ⟨hX,hTValue,hEtaValue,hTNext⟩
  · have hTNext : carry T (k+1)=1 := by
      change (T k+carry T k)/10=1
      rw [hTValue,hTLAt]
    exact Or.inr ⟨hX,hTValue,hEtaValue,hTNext⟩


theorem physical_one_eleven_following
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=1) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=11) (hAPreviousBack : carry a (A-m)=1)
    (hALow : carry a (m+1)=1)
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=0 ∧
    carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
    e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    a k=6+9*carry a (A-k) ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1
 := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hALowAt : carry a k=1 := hALow
  have hELowAt : carry e k=0 := hELow
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hEBounded : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le E k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hEOutput : output e k≤9 := output_bounded e k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious,hAPreviousBack] at hAGrowth
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUUpper : u k≤11 := by omega
  have hEUpper : e k≤11 := by omega
  have hFollowing :=
    ElevenFiveFourFiveRepeatZeroIncoming.actual_reflected_one_zero_following_rows
      u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hUNine : u k=9 := by
    have hRows := hFollowing.2.2.2
    rcases hRows with h | h | h | h | h <;> omega
  have hNarrow :=
    ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following
      u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB (by omega)
  obtain ⟨hX,hT,hR,hQ,hUInner,hTInner,hRInner,hUNext,hTNext,hRNext⟩ := hNarrow
  have hUIdentity : 9=e k%10+1+carry e (E-k) := by
    have hIdentity : u k=output e k+1+carry e (E-k) := by omega
    change u k=(e k+carry e k)%10+1+carry e (E-k) at hIdentity
    simpa only [hUNine,hELowAt,Nat.add_zero] using hIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  obtain ⟨hEValue,hEBackZero⟩ :=
    one_eleven_e_value (e k) (carry e (E-(k+1))) (carry e (E-k))
      hEUpper hEInner hEBack hUIdentity
  have hENext : carry e (k+1)=0 := by
    change (e k+carry e k)/10=0
    rw [hEValue,hELowAt]
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance : a k+carry a (A-k)=6+10*carry a (k+1) := by omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowNext : carry a (k+1)=(a k+1)/10 := by
    change (a k+carry a k)/10=(a k+1)/10
    rw [hALowAt]
  obtain ⟨hAValue,hANext⟩ :=
    low_one_balanced_input (a k) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1)) 6
      (ha.2.2.1 k hkA) hAInner hABack hALowNext hABalance
  exact ⟨hX,hT,hR,hQ,hUInner,hTInner,hRInner,hUNext,hTNext,hRNext,
    hEValue,hEBackZero,hENext,hAValue,hANext,hABounded⟩


theorem physical_six_sixteen_following
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=6) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=16) (hAPreviousBack : carry a (A-m)=1)
    (hALow : carry a (m+1)=1)
    (hUL : carry u (m+1)=1) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R k=9 ∧ Q k=0 ∧
    carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=1 ∧ carry R (k+1)=1 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=14 ∧ T k=9 ∧ e k=8 ∧ a k=1+9*carry a (A-k) ∧
        carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
     (u k=16 ∧ T k=14 ∧ e k=9 ∧ a k=2+9*carry a (A-k) ∧
        carry e (E-k)=1 ∧ carry e (E-(k+1))=1 ∧ carry e (k+1)=0 ∧
        carry u (L-(k+1))=1 ∧ carry T (k+1)=1))
 := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hALowAt : carry a k=1 := hALow
  have hELowAt : carry e k=0 := hELow
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hEBounded : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le E k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hEOutput : output e k≤9 := output_bounded e k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious,hAPreviousBack] at hAGrowth
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUUpper : u k≤16 := by omega
  have hELower : 6≤e k := by omega
  have hEUpper : e k≤16 := by omega
  have hRows := actual_low_one_zero_one_back_one_following
    u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUUpper
  obtain ⟨hR,hQ,hTInner,hRInner,hUNext,hRNext,hRowsCases⟩ := hRows
  have hUCases : u k=14 ∨ u k=16 := by
    rcases hRowsCases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hUIdentity : u k=e k%10+6+carry e (E-k) := by
    have hIdentity : u k=output e k+6+carry e (E-k) := by omega
    change u k=(e k+carry e k)%10+6+carry e (E-k) at hIdentity
    simpa only [hELowAt,Nat.add_zero] using hIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowNext : carry e (k+1)=e k/10 := by
    change (e k+carry e k)/10=e k/10
    rw [hELowAt,Nat.add_zero]
  have hECases := six_sixteen_e_profile
    (e k) (carry e (E-(k+1))) (u k) (carry e (E-k)) (carry e (k+1))
    hELower hEUpper hEInner hEBack hELowNext hUIdentity hUCases
  have hEAtLeastSeven : 7≤e k := by
    rcases hECases with h | h <;> omega
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance : a k+carry a (A-k)=(e k-7)+10*carry a (k+1) := by omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowNext : carry a (k+1)=(a k+1)/10 := by
    change (a k+carry a k)/10=(a k+1)/10
    rw [hALowAt]
  obtain ⟨hAValue,hANext⟩ :=
    low_one_balanced_input (a k) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1)) (e k-7)
      (ha.2.2.1 k hkA) hAInner hABack hALowNext hABalance
  change R k=9 ∧ Q k=0 ∧ _
  refine ⟨hR,hQ,hTInner,hRInner,hUNext,hRNext,hANext,hABounded,?_⟩
  rcases hRowsCases with ⟨hU,hT,hUInner,hTNext⟩ | ⟨hU,hT,hUInner,hTNext⟩
  · rcases hECases with h | h
    · have hAOne : a k=1+9*carry a (A-k) := by omega
      exact Or.inl ⟨hU,hT,h.2.1,hAOne,h.2.2.1,h.2.2.2,hUInner,hTNext⟩
    · omega
  · rcases hECases with h | h
    · omega
    · have hATwo : a k=2+9*carry a (A-k) := by omega
      exact Or.inr
        ⟨hU,hT,h.2.1,hATwo,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hUInner,hTNext⟩


end P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing
