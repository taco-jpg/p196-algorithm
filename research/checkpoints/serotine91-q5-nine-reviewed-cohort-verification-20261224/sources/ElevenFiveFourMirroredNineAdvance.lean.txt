import P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore

/-! One-column SAME-row advance in the U_p=9 mirrored family. The exact public
small-inlet theorem supplies the four nine coefficients; both incoming E/A
families remain, including the exceptional A9 wrap. No uniform corridor is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance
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

private theorem incoming_a_after_seven
    (a e alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back+7=e+10*lowNext) :
    (e=8 → a=1+9*back ∧ lowNext=back) ∧
    (e=17 → a=9 ∧ back=1 ∧ delta=1 ∧ lowNext=0 ∧ alpha=0) := by
  constructor
  · intro hEight
    by_cases hSmall : a≤8
    · have hb0 : back=0 := by omega
      have hl0 : lowNext=0 := by omega
      omega
    · by_cases hNine : a=9
      · omega
      · have hb1 : back=1 := by omega
        have hl1 : lowNext=1 := by omega
        omega
  · intro hSeventeen
    by_cases hSmall : a≤8
    · have hb0 : back=0 := by omega
      have hl0 : lowNext=0 := by omega
      omega
    · by_cases hNine : a=9
      · omega
      · have hb1 : back=1 := by omega
        have hl1 : lowNext=1 := by omega
        omega

theorem physical_mirrored_nine_advance
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ q, q<E → nextColumns a A q=e q)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+1<A)
    (hEP : e p=10) (hEBP : carry e (E-p)=1)
    (hELQ : carry e (p+1)=1)
    (hAP : a p=7+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=0) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1) :
    let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0 ∧
    carry e q=1 ∧ carry a q=alpha ∧ alpha≤1 ∧ beta≤1 ∧
    (a p=7 ∨ a p=16) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
        a q=1+9*beta ∧ carry a (q+1)=beta) ∨
     (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧
        a q=9 ∧ beta=1 ∧ carry a (A-(q+1))=1 ∧
        carry a (q+1)=0 ∧ alpha=0 ∧ a p=7)) := by
  let q := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry a (A-p)
  let beta := carry a (A-q)
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hqA : q<A := hRoom
  have hqE : q<E := by dsimp [q]; omega
  have hqL : q<L := by dsimp [q]; omega
  have hPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hEBit : carry e (E-q)≤1 :=
    carry_bounded e E he.2.2.1 (E-q) (Nat.sub_le _ _)
  have hEOut := output_bounded e q
  have hEGrowth := growth_identity e E q he heg hq0 hqE
  rw [hPrevious,heu q hqL,hEP,hEBP] at hEGrowth
  have hUIdentity : u q=output e q+carry e (E-q) := by omega
  have hUpper : u q≤10 := by omega
  have hInlet := ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet
    u L q hu hqL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  obtain ⟨hUQ,hTQ,hRQ,hQQ,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ := hInlet
  have hEBack := back_equation e E q he hqE
  have hEInner : carry e (E-(q+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(q+1)) (Nat.sub_le _ _)
  have hELow : carry e q=1 := hELQ
  have hENine : 9=(e q+1)%10+(e q+carry e (E-(q+1)))/10 := by
    change u q=(e q+carry e q)%10+carry e (E-q) at hUIdentity
    rw [hUQ,hELow,hEBack] at hUIdentity
    exact hUIdentity
  have hECases := incoming_e_cases (e q) (carry e (E-(q+1)))
    (he.2.2.1 q hqE) hEInner hENine
  have hAlpha : alpha≤1 := carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le _ _)
  have hBeta : beta≤1 := carry_bounded a A ha.2.2.1 (A-q) (Nat.sub_le _ _)
  have hAGrowth := growth_identity a A q ha hag hq0 hqA
  rw [hPrevious,hae q hqE,hAP] at hAGrowth
  have hAIdentity : e q+alpha=output a q+7+beta := by
    change e q+10*alpha=output a q+(7+9*alpha)+beta at hAGrowth
    omega
  have hALow : carry a q=alpha := hALQ
  have hAColumn := column_equation a q
  rw [hALow] at hAColumn
  change output a q+10*carry a (q+1)=a q+alpha at hAColumn
  have hABalance : a q+beta+7=e q+10*carry a (q+1) := by omega
  have hABack := back_equation a A q ha hqA
  have hAInner : carry a (A-(q+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(q+1)) (Nat.sub_le _ _)
  have hALowRecurrence : carry a (q+1)=(a q+alpha)/10 := by
    change (a q+carry a q)/10=(a q+alpha)/10
    rw [hALow]
  have hAProfile := incoming_a_after_seven (a q) (e q) alpha
    (carry a (A-(q+1))) beta (carry a (q+1))
    (ha.2.2.1 q hqA) hAlpha hAInner hABack hALowRecurrence hABalance
  have hAPAt : a p=7+9*alpha := hAP
  have hOldA : a p=7 ∨ a p=16 := by omega
  refine ⟨hUQ,hTQ,hRQ,hQQ,hUBNext,hTBNext,hRBNext,
    hULNext,hTLNext,hRLNext,hELow,hALow,hAlpha,hBeta,hOldA,?_⟩
  rcases hECases with hEight | hSeventeen
  · have hEB0 : carry e (E-q)=0 := by
      rw [hEight] at hEBack
      omega
    have hEL0 : carry e (q+1)=0 := by
      change (e q+carry e q)/10=0
      rw [hEight,hELow]
    obtain ⟨hAValue,hANext⟩ := hAProfile.1 hEight
    exact Or.inl ⟨hEight,hEB0,hEL0,hAValue,hANext⟩
  · have hEB1 : carry e (E-q)=1 := by
      rw [hSeventeen] at hEBack
      omega
    have hEL1 : carry e (q+1)=1 := by
      change (e q+carry e q)/10=1
      rw [hSeventeen,hELow]
    obtain ⟨hAValue,hBetaOne,hInnerOne,hALZero,hAlphaZero⟩ := hAProfile.2 hSeventeen
    have hOldSeven : a p=7 := by
      rw [hAlphaZero,Nat.mul_zero,Nat.add_zero] at hAPAt
      exact hAPAt
    exact Or.inr ⟨hSeventeen,hEB1,hEL1,hAValue,hBetaOne,hInnerOne,hALZero,hAlphaZero,hOldSeven⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance.physical_mirrored_nine_advance

end P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance
