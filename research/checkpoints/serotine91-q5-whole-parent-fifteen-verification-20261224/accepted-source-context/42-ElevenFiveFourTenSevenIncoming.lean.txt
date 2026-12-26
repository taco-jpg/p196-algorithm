import P196.Foundations.LychrelDigitSums

/-! The actual E=10 and A-offset-seven boundary. Both E=8/A-offset-one
and the E=17/A=9 carry-wrap alternative are retained. No orbit occurrence,
previous U=14 history, or recurrence assumption is introduced. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming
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

private theorem incoming_a_affine (a delta alpha back lowNext c : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1) (hc : c≤8)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back ∧ back≤1 := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    omega
  · by_cases hWrap : a=9
    · omega
    · have hBackOne : back=1 := by omega
      have hLowOne : lowNext=1 := by omega
      omega

private theorem incoming_e_eight_or_seventeen (e eps back lowNext : Nat)
    (hHi : e≤17) (hEps : eps≤1)
    (hBack : back=(e+eps)/10) (hLow : lowNext=(e+1)/10)
    (hBalance : (e+1)%10+back=9) :
    (e=8 ∧ back=0 ∧ lowNext=0) ∨
    (e=17 ∧ back=1 ∧ lowNext=1) := by
  by_cases hSmall : e≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hBackZero] at hBalance
    exact Or.inl ⟨by omega,hBackZero,hLowZero⟩
  by_cases hNine : e=9
  · have hBackBound : back≤1 := by omega
    rw [hNine] at hBalance
    omega
  have hBackOne : back=1 := by omega
  have hLowOne : lowNext=1 := by omega
  have hDiv : (e+1)/10=1 := by omega
  have hMod := Nat.mod_add_div (e+1) 10
  rw [hDiv] at hMod
  exact Or.inr ⟨by omega,hBackOne,hLowOne⟩

private theorem incoming_a_ten_wrap (a delta alpha back lowNext : Nat)
    (ha : a≤18) (hDelta : delta≤1) (hAlpha : alpha≤1)
    (hBack : back=(a+alpha)/10)
    (hLow : lowNext=(a+delta)/10)
    (hBalance : a+back=10+10*lowNext) :
    a=9 ∧ back=1 ∧ alpha=1 ∧ lowNext=0 ∧ delta=0 := by
  by_cases hSmall : a≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    omega
  by_cases hNine : a=9
  · have hBackAlpha : back=alpha := by omega
    have hLowDelta : lowNext=delta := by omega
    exact ⟨hNine,by omega,by omega,by omega,by omega⟩
  have hBackOne : back=1 := by omega
  have hLowOne : lowNext=1 := by omega
  omega

theorem physical_ten_seven_incoming
    (a e : Nat → Nat) (A E m : Nat)
    (ha : Admissible A a) (he : Admissible E e)
    (hAE : E=A+1) (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (hRoom : m+1<A)
    (hEPrevious : e m=10) (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=7+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUNine : nextColumns e E (m+1)=9) :
    let k := m+1
    6≤e k ∧ e k≤17 ∧
    ((e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=1+9*carry a (A-k) ∧
        carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1) ∨
     (e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=9 ∧ carry a (A-k)=1 ∧ carry a (A-(k+1))=1 ∧
        carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7)) := by
  let k := m+1
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEAt : nextColumns e E k=9 := hUNine
  have hADelta : carry a (A-m)≤1 :=
    carry_bounded a A ha.2.2.1 (A-m) (Nat.sub_le A m)
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious] at hAGrowth
  have hAIdentity :
      e k+carry a (A-m)=output a k+7+carry a (A-k) := by omega
  have hELower : 6≤e k := by omega
  have hEUpper : e k≤17 := by omega
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : output e k+carry e (E-k)=9 := by omega
  have hELowAt : carry e k=1 := hELow
  change (e k+carry e k)%10+carry e (E-k)=9 at hUIdentity
  rw [hELowAt] at hUIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowNext : carry e (k+1)=(e k+1)/10 := by
    change (e k+carry e k)/10=(e k+1)/10
    rw [hELowAt]
  have hECases := incoming_e_eight_or_seventeen (e k)
    (carry e (E-(k+1))) (carry e (E-k)) (carry e (k+1))
    hEUpper hEInner hEBack hELowNext hUIdentity
  have hALowAt : carry a k=carry a (A-m) := hALow
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance :
      e k+10*carry a (k+1)=a k+7+carry a (A-k) := by omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowRecurrence :
      carry a (k+1)=(a k+carry a (A-m))/10 := by
    change (a k+carry a k)/10=(a k+carry a (A-m))/10
    rw [hALowAt]
  change 6≤e k ∧ e k≤17 ∧ _
  refine ⟨hELower,hEUpper,?_⟩
  rcases hECases with ⟨hE,hBack,hNext⟩ | ⟨hE,hBack,hNext⟩
  · have hBalance : a k+carry a (A-k)=1+10*carry a (k+1) := by omega
    have hA := incoming_a_affine (a k) (carry a (A-m))
      (carry a (A-(k+1))) (carry a (A-k)) (carry a (k+1)) 1
      (ha.2.2.1 k hkA) hADelta hAInner (by decide)
      hABack hALowRecurrence hBalance
    exact Or.inl ⟨hE,hBack,hNext,hA.1,hA.2.1,hA.2.2⟩
  · have hBalance : a k+carry a (A-k)=10+10*carry a (k+1) := by omega
    have hA := incoming_a_ten_wrap (a k) (carry a (A-m))
      (carry a (A-(k+1))) (carry a (A-k)) (carry a (k+1))
      (ha.2.2.1 k hkA) hADelta hAInner hABack hALowRecurrence hBalance
    obtain ⟨hANine,hABackOne,hAInnerOne,hANextZero,hADeltaZero⟩ := hA
    exact Or.inr ⟨hE,hBack,hNext,hANine,hABackOne,hAInnerOne,
      hANextZero,hADeltaZero,by omega,by omega⟩

end P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming

#print axioms P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming
