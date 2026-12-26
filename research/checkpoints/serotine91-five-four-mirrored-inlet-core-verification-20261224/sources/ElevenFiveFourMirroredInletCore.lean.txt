import P196.Foundations.LychrelDigitSums

/-! Reuse the exact corrected small-inlet proof with public visibility.
The incoming endpoint keeps SAME A/E/U rows and both preceding A aliases.
Actual orbit occurrence and finite-exit selection belong to retained-parent consumers. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore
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

private theorem incoming_e_cases (e epsilon : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1)
    (hNine : 9=(e+1)%10+(e+epsilon)/10) : e=8 ∨ e=17 := by
  by_cases hSmall : e≤8
  · have hDiv : (e+epsilon)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hDiv,hMod] at hNine
    exact Or.inl (by omega)
  · by_cases hWrap : e=9
    · omega
    · have hDiv : (e+epsilon)/10=1 := by
        clear hNine
        omega
      have hPlusDiv : (e+1)/10=1 := by
        clear hNine
        omega
      have hRemainder := Nat.mod_add_div (e+1) 10
      rw [hPlusDiv] at hRemainder
      rw [hDiv] at hNine
      exact Or.inr (by omega)

private theorem incoming_a_profile (a delta alpha back lowNext : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=3+10*lowNext) :
    a=3+9*back ∧ lowNext=back ∧ back≤1 := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    omega
  · by_cases hWrap : a=9
    · omega
    · have hBackOne : back=1 := by omega
      have hLowOne : lowNext=1 := by omega
      omega

theorem actual_reflected_one_small_inlet
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 1)
    (hTBack : carry (nextColumns u L) (L-i) = 0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hUpper : u i ≤ 10) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTL : carry T i = 1 := hTLow
  have hTB : carry T (L-i) = 0 := hTBack
  have hRL : carry R i = 0 := hRLow
  have hRB : carry R (L-i) = 1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta ≤ 1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1 = (u i+eta)/10 at hUB
  change 0 = (T i+theta)/10 at hTBq
  change 1 = (R i+phi)/10 at hRBq
  have hind : L-1-i = L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i = (u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i = (T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i = (R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL,Nat.add_zero] at hQF
  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : u i=10 := by omega
      have hTEta : T i=eta := by
        rw [hTen] at hTF
        omega
      have hTLe : T i≤1 := by omega
      have hRFirst : T i+1<10 := by omega
      have hRSecond : T i+theta<10 := by omega
      rw [Nat.mod_eq_of_lt hRFirst,Nat.mod_eq_of_lt hRSecond] at hRF
      have hRLe : R i≤4 := by omega
      omega
  have hEtaOne : eta=1 := by omega
  have hTNine : T i=9 := by
    rw [hUNine,hEtaOne] at hTF
    omega
  have hThetaZero : theta=0 := by omega
  have hRNine : R i=9 := by
    rw [hTNine,hThetaZero] at hRF
    omega
  have hPhiOne : phi=1 := by omega
  have hQNine : Q i=9 := by
    rw [hRNine,hPhiOne] at hQF
    omega
  have hUNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUNine,hULow]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTNine,hTL]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hRNine,hRL]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaOne,hThetaZero,hPhiOne,hUNext,hTNext,hRNext⟩


theorem physical_five_four_mirrored_inlet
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
    (hEPrevious : e m=10)
    (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=5+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0)
    (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=1)
    (hTB : carry (nextColumns u L) (L-(m+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
    carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0 ∧
    e k=8 ∧ carry e k=1 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    a k=3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1 := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEBounded : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le E k)
  have hEOutput : output e k≤9 := output_bounded e k
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+carry e (E-k) := by omega
  have hUpper : u k≤10 := by omega
  have hInlet := actual_reflected_one_small_inlet u L k hu hkL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ := hInlet
  change T k=9 at hTNine
  change R k=9 at hRNine
  change Q k=9 at hQNine
  change carry T (L-(k+1))=0 at hTBNext
  change carry R (L-(k+1))=1 at hRBNext
  change carry T (k+1)=1 at hTLNext
  change carry R (k+1)=0 at hRLNext
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowAt : carry e k=1 := hELow
  have hENine : 9=(e k+1)%10+(e k+carry e (E-(k+1)))/10 := by
    change u k=(e k+carry e k)%10+carry e (E-k) at hUIdentity
    rw [hUNine,hELowAt,hEBack] at hUIdentity
    exact hUIdentity
  have hECases := incoming_e_cases (e k) (carry e (E-(k+1)))
    (he.2.2.1 k hkE) hEInner hENine
  have hADelta : carry a (A-m)≤1 :=
    carry_bounded a A ha.2.2.1 (A-m) (Nat.sub_le A m)
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious] at hAGrowth
  have hAIdentity : e k+carry a (A-m)=output a k+5+carry a (A-k) := by omega
  have hELowerUpper : e k≤15 := by omega
  have hEEight : e k=8 := by rcases hECases with hEight | hSeventeen <;> omega
  have hEBackZero : carry e (E-k)=0 := by
    rw [hEEight] at hEBack
    omega
  have hELowZero : carry e (k+1)=0 := by
    change (e k+carry e k)/10=0
    rw [hEEight,hELowAt]
  have hALowAt : carry a k=carry a (A-m) := hALow
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance : a k+carry a (A-k)=3+10*carry a (k+1) := by
    rw [hEEight] at hAIdentity
    omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowRecurrence : carry a (k+1)=(a k+carry a (A-m))/10 := by
    change (a k+carry a k)/10=(a k+carry a (A-m))/10
    rw [hALowAt]
  have hARefinement := incoming_a_profile (a k) (carry a (A-m))
    (carry a (A-(k+1))) (carry a (A-k)) (carry a (k+1))
    (ha.2.2.1 k hkA) hADelta hAInner hABack hALowRecurrence hABalance
  have hAPreviousCases : a m=5 ∨ a m=14 := by omega
  exact ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,
    hULNext,hTLNext,hRLNext,hEEight,hELowAt,hEBackZero,hELowZero,
    hARefinement.1,hARefinement.2.1,hARefinement.2.2,hALowAt,hAPreviousCases,hADelta⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore.physical_five_four_mirrored_inlet

end P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore
