import P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen

/-! SAME-row selected-exit obstruction for the p14 continuation. The growing
E row supplies the next upper bound; the original selected exit and nine prefix
exclude the forced zero. No replacement exit or center bound is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion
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

private theorem div_one_of_bounds (v : Nat)
    (hLower : 10≤v) (hUpper : v<20) : v/10=1 := by
  omega

private theorem twelve_scalar (y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hY : y=(12+1)%10+(12+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10) :
    q≤9 ∧ (q=9 → y=6 ∧ z=14 ∧ eta=1 ∧ theta=1 ∧ phi=1) := by
  have hEtaDiv : (12+eta)/10=1 :=
    div_one_of_bounds (12+eta) (by omega) (by omega)
  have hEtaRemainder := Nat.mod_add_div (12+eta) 10
  rw [hEtaDiv] at hEtaRemainder
  change y=3+(12+eta)%10 at hY
  have hYLinear : y=5+eta := by omega
  have hYFirst : y+1<10 := by omega
  have hYSecond : y+theta<10 := by omega
  rw [Nat.mod_eq_of_lt hYFirst,Nat.mod_eq_of_lt hYSecond] at hZ
  have hZLower : 11≤z := by omega
  have hZUpper : z≤14 := by omega
  have hZDiv : z/10=1 := div_one_of_bounds z (by omega) (by omega)
  have hZPhiDiv : (z+phi)/10=1 :=
    div_one_of_bounds (z+phi) (by omega) (by omega)
  have hZLowRemainder := Nat.mod_add_div z 10
  have hZBackRemainder := Nat.mod_add_div (z+phi) 10
  rw [hZDiv] at hZLowRemainder
  rw [hZPhiDiv] at hZBackRemainder
  have hQLinear : q+20=2*z+phi := by omega
  have hQUpper : q≤9 := by omega
  refine ⟨hQUpper,?_⟩
  intro hQNine
  have hZFourteen : z=14 := by omega
  have hPhiOne : phi=1 := by omega
  have hYSix : y=6 := by omega
  have hThetaOne : theta=1 := by omega
  have hEtaOne : eta=1 := by omega
  exact ⟨hYSix,hZFourteen,hEtaOne,hThetaOne,hPhiOne⟩

private theorem incoming_six_upper (e epsilon low back out next u : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1) (hOut : out≤9) (hNext : next≤1)
    (hLow : low=e/10) (hBack : back=(e+epsilon)/10)
    (hBalance : e+back=6+10*low)
    (hGrowth : u+10*back=out+e+next) : u≤16 := by
  have hLowLe : low≤back := by
    by_cases hSmall : e<10
    · have hDiv : e/10=0 := Nat.div_eq_of_lt hSmall
      rw [hDiv] at hLow
      omega
    · have hDiv : e/10=1 := div_one_of_bounds e (by omega) (by omega)
      have hBackDiv : (e+epsilon)/10=1 :=
        div_one_of_bounds (e+epsilon) (by omega) (by omega)
      rw [hDiv] at hLow
      rw [hBackDiv] at hBack
      omega
  omega

private theorem physical_twelve_nine_ports
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u q=1)
    (hTLow : carry (nextColumns u L) q=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) q=0)
    (hUQ : u q=12) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q q≤9 ∧
    (Q q=9 →
      T q=6 ∧ R q=14 ∧
      carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=1 ∧
      carry R (L-(q+1))=1 ∧
      carry u (q+1)=1 ∧ carry T (q+1)=0 ∧ carry R (q+1)=1) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(q+1))
  let theta := carry T (L-(q+1))
  let phi := carry R (L-(q+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTL : carry T q=1 := hTLow
  have hRL : carry R q=0 := hRLow
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(q+1)) (Nat.sub_le L (q+1))
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1
    (L-(q+1)) (Nat.sub_le L (q+1))
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
    (L-(q+1)) (Nat.sub_le L (q+1))
  have hind : L-1-q=L-(q+1) := by omega
  have hTF := folded_emission_no_overflow u L q hq hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L q hq hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L q hq hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T q=(u q+carry u q)%10+(u q+eta)%10 at hTF
  change R q=(T q+carry T q)%10+(T q+theta)%10 at hRF
  change Q q=(R q+carry R q)%10+(R q+phi)%10 at hQF
  rw [hUQ,hULow] at hTF
  rw [hTL] at hRF
  rw [hRL,Nat.add_zero] at hQF
  have hProfile := twelve_scalar (T q) (R q) (Q q)
    eta theta phi hEta hTheta hPhi hTF hRF hQF
  refine ⟨hProfile.1,?_⟩
  intro hQNine
  rcases hProfile.2 hQNine with ⟨hTSix,hRFourteen,hEtaOne,hThetaOne,hPhiOne⟩
  have hULNext : carry u (q+1)=1 := by
    change (u q+carry u q)/10=1
    rw [hUQ,hULow]
  have hTLNext : carry T (q+1)=0 := by
    change (T q+carry T q)/10=0
    rw [hTSix,hTL]
  have hRLNext : carry R (q+1)=1 := by
    change (R q+carry R q)/10=1
    rw [hRFourteen,hRL]
  exact ⟨hTSix,hRFourteen,hEtaOne,hThetaOne,hPhiOne,hULNext,hTLNext,hRLNext⟩

theorem physical_six_incoming_twelve_exit_impossible
    (e u : Nat → Nat) (E L p t : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEP : e p=6) (hEBack : carry e (E-p)=0)
    (hELow : carry e (p+1)=0)
    (hULow : carry u (p+1)=1)
    (hTLow : carry (nextColumns u L) (p+1)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hBefore : p<t)
    (hExit :
      nextColumns (nextColumns (nextColumns u L) L) L t=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L t=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L t=14)
    (hRun : ∀ j, p+1≤j → j<t →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    u (p+1)≠12 := by
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have hqE : q<E := by dsimp [q]; omega
  have hrE : r<E := by dsimp [r,q]; omega
  have hqL : q<L := by omega
  have hrL : r<L := by omega
  have hqPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hrPrevious : r-1=q := Nat.add_sub_cancel q 1
  have hExitAt : Q t=10 ∨ Q t=11 ∨ Q t=14 := hExit
  have hRunAt : ∀ j, q≤j → j<t → Q j=9 := hRun
  intro hUQ
  change u q=12 at hUQ
  have hPoint := physical_twelve_nine_ports u L q hu hqL
    hU0 hT0 hR0 hULow hTLow hRLow hUQ
  have hQBound : Q q≤9 := hPoint.1
  have hqLe : q≤t := by dsimp [q]; omega
  have hqLt : q<t := by
    by_cases hEq : q=t
    · rw [hEq] at hQBound
      rcases hExitAt with h | h | h <;> omega
    · omega
  have hQNine : Q q=9 := hRunAt q (Nat.le_refl q) hqLt
  obtain ⟨_hTSix,_hRFourteen,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ :=
    hPoint.2 hQNine
  have hEQLow : carry e q=0 := hELow
  have hEFirst := growth_identity e E q he heg hq0 hqE
  rw [hqPrevious,heu q hqL,hUQ,hEP,hEBack] at hEFirst
  have hEColumn := column_equation e q
  rw [hEQLow] at hEColumn
  have hEBalance : e q+carry e (E-q)=6+10*carry e (q+1) := by omega
  have hEBackAt := back_equation e E q he hqE
  have hEInner : carry e (E-(q+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(q+1)) (Nat.sub_le E (q+1))
  have hENext : carry e (E-r)≤1 :=
    carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le E r)
  have hELowRecurrence : carry e (q+1)=e q/10 := by
    change (e q+carry e q)/10=e q/10
    rw [hEQLow,Nat.add_zero]
  have hESecond := growth_identity e E r he heg hr0 hrE
  rw [hrPrevious,heu r hrL] at hESecond
  have hUpper := incoming_six_upper (e q) (carry e (E-(q+1)))
    (carry e (q+1)) (carry e (E-q)) (output e r) (carry e (E-r)) (u r)
    (he.2.2.1 q hqE) hEInner (output_bounded e r) hENext
    hELowRecurrence hEBackAt hEBalance hESecond
  have hZero := ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen
    u L r hu hrL hU0 hT0 hR0
    hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hUpper
  have hQZero : Q r=0 := hZero.2.1
  have hrLe : r≤t := by dsimp [r]; omega
  by_cases hEq : r=t
  · rw [hEq] at hQZero
    rcases hExitAt with h | h | h <;> omega
  · have hrLt : r<t := by omega
    have hQRNine : Q r=9 := hRunAt r (by dsimp [r]; omega) hrLt
    omega

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion.physical_six_incoming_twelve_exit_impossible

end P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion
