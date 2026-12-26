import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen

def HistoricalZeroOneOneRows (u : Nat → Nat) (L i : Nat) : Prop :=
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=10 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=5 ∧ Q i=11 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=6 ∧ Q i=14 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)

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

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem one_low_two_backs_lower_fourteen
    (x t eta theta : Nat)
    (hEta : eta≤1) (hTheta : theta≤1)
    (hUB : 1=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hT : t=(x+1)%10+(x+eta)%10) :
    14≤x := by
  by_cases hLarge : 14≤x
  · exact hLarge
  · have hUpper : x≤13 := by omega
    have hLower : 9≤x := by omega
    have hTLower : 9≤t := by omega
    by_cases hNine : x=9
    · have hEtaOne : eta=1 := by omega
      have hTZero : t=0 := by
        simpa only [hNine,hEtaOne] using hT
      omega
    · have hTen : 10≤x := by omega
      have hLowDiv : (x+1)/10=1 := by omega
      have hBackDiv : (x+eta)/10=1 := hUB.symm
      have hLowRemainder := Nat.mod_add_div (x+1) 10
      have hBackRemainder := Nat.mod_add_div (x+eta) 10
      rw [hLowDiv] at hLowRemainder
      rw [hBackDiv] at hBackRemainder
      have hBalance : t+20=2*x+1+eta := by omega
      omega

private theorem growing_two_upper_twelve
    (value digit oldBack nextBack : Nat)
    (hDigit : digit≤9) (hNextBack : nextBack≤1)
    (hGrowth : value+10*oldBack=digit+(2+9*oldBack)+nextBack) :
    value≤12 := by
  omega

private theorem ten_row_next_double_back
    (u : Nat → Nat) (L i : Nat)
    (hRows : HistoricalZeroOneOneRows u L i)
    (hTen : u i=10) :
    carry u (i+1)=1 ∧ carry u (L-(i+1))=1 ∧
    carry (nextColumns u L) (L-(i+1))=1 := by
  rcases hRows with h | h | h | h | h
  · omega
  · exact ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · omega
  · omega

theorem actual_one_low_two_reflected_carries_lower_fourteen
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=1)
    (hTB : carry (nextColumns u L) (L-i)=1) :
    14≤u i := by
  let T := nextColumns u L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L i hu hi
  have hTBack := back_equation T L i hTAdm hi
  change carry u (L-i)=(u i+eta)/10 at hUBack
  change carry T (L-i)=(T i+theta)/10 at hTBack
  have hTBAt : carry T (L-i)=1 := hTB
  rw [hUB] at hUBack
  rw [hTBAt] at hTBack
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  rw [hIndex] at hTF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  rw [hUL] at hTF
  exact one_low_two_backs_lower_fourteen (u i) (T i) eta theta
    hEta hTheta hUBack hTBack hTF

theorem physical_eight_seventeen_zero_one_one_not_ten
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    u i≠10 := by
  intro hTen
  have hiL : i<L := by omega
  have hRoom : i+1<E :=
    ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room
      u E L i hu hEL hiL hU0 hUL hUB hTB hTTwo
  have hNextL : i+1<L := by omega
  have hRows :=
    ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
      u L i hu hiL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
      (by omega) (by omega) hCover
  have hNext := ten_row_next_double_back u L i hRows hTen
  have hLower := actual_one_low_two_reflected_carries_lower_fourteen
    u L (i+1) hu hNextL hU0 hNext.1 hNext.2.1 hNext.2.2
  have hOutput : nextColumns e E i=8+2 := by
    rw [heu i hiL,hTen]
  have hMatched := matched_e_step e E i 8 2 he hi0 hiE heg
    (by decide) (by decide) hPrevious hELow hOutput
  have hPredIndex : (i+1)-1=i := by omega
  have hGrowth := growth_identity e E (i+1) he heg (by omega) hRoom
  rw [hPredIndex,heu (i+1) hNextL,hMatched.1] at hGrowth
  have hDigit : output e (i+1)≤9 := output_bounded e (i+1)
  have hNextBack : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hUpper := growing_two_upper_twelve (u (i+1)) (output e (i+1))
    (carry e (E-i)) (carry e (E-(i+1))) hDigit hNextBack hGrowth
  omega

#print axioms actual_one_low_two_reflected_carries_lower_fourteen
#print axioms physical_eight_seventeen_zero_one_one_not_ten

end P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen
