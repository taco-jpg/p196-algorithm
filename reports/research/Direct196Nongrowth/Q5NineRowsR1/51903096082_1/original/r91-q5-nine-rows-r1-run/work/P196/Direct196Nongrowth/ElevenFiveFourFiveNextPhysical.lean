import P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar

/-! The nine-row scalar classification applied to the same actual Q5 rows. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical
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

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

theorem physical_five_tail_nine_rows
    (u : Nat → Nat) (L k : Nat)
    (hu : Admissible L u) (hk0 : 0<k) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hUCases : u k=2 ∨ u k=3 ∨ u k=4)
    (hPrevious :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      Q (k-1)=5 ∧ carry Q (L-(k-1))=0)
    (hCuts :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      carry u k=0 ∧ carry u (L-k)=0 ∧
      carry T k=1 ∧ carry T (L-k)=0 ∧
      carry R k=0 ∧ carry R (L-k)=1 ∧ carry Q k=0 ∧
      carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0)
    (hSmall :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      W k≤9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ElevenFiveFourFiveNextScalar.NineRows (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  let xi := carry Q (L-(k+1))
  let beta := carry S (L+1-(k+1))
  let zeta := carry Z (L+1-(k+1))
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change Q (k-1)=5 ∧ carry Q (L-(k-1))=0 at hPrevious
  change carry u k=0 ∧ carry u (L-k)=0 ∧
    carry T k=1 ∧ carry T (L-k)=0 ∧
    carry R k=0 ∧ carry R (L-k)=1 ∧ carry Q k=0 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0 at hCuts
  change W k≤9 at hSmall
  change ElevenFiveFourFiveNextScalar.NineRows (u k) (T k) (R k) (Q k)
    eta theta phi
  obtain ⟨hQPrevious,hQPreviousBack⟩ := hPrevious
  obtain ⟨hUL,hUB,hTL,hTB,hRL,hRB,hQL,hSL,hSB,hZL⟩ := hCuts
  have hkS : k<L+1 := by omega
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hT0] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa [nextWidth,hR0] using NormalizationBridge.admissible_next R L hRAdm
  have hSAdm : Admissible (L+1) S := by
    simpa [nextWidth,hQg] using NormalizationBridge.admissible_next Q L hQAdm
  have hZAdm : Admissible (L+1) Z := by
    simpa [nextWidth,hS0] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hXi : xi≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hBeta : beta≤1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(k+1)) (Nat.sub_le (L+1) (k+1))
  have hZeta : zeta≤1 :=
    carry_bounded Z (L+1) hZAdm.2.2.1 (L+1-(k+1)) (Nat.sub_le (L+1) (k+1))
  have hULowNext : carry u (k+1)=0 := by
    change (u k+carry u k)/10=0
    rw [hUL]
    exact Nat.div_eq_of_lt (by omega)
  have hTBalance := nongrowth_equation u L k hu hkL hU0
  change T k+10*(carry u (k+1)+carry u (L-k))=2*u k+carry u k+eta at hTBalance
  rw [hULowNext,hUB,hUL] at hTBalance
  have hTLinear : T k=2*u k+eta := by omega
  have hTBack := back_equation T L k hTAdm hkL
  change carry T (L-k)=(T k+theta)/10 at hTBack
  rw [hTB] at hTBack
  have hTBackSmall : T k+theta≤9 := by omega
  have hTLowNext : carry T (k+1)=(T k+1)/10 := by
    change (T k+carry T k)/10=(T k+1)/10
    rw [hTL]
  have hRBalance := nongrowth_equation T L k hTAdm hkL hT0
  change R k+10*(carry T (k+1)+carry T (L-k))=2*T k+carry T k+theta at hRBalance
  rw [hTB,hTL,Nat.add_zero] at hRBalance
  have hRBack := back_equation R L k hRAdm hkL
  change carry R (L-k)=(R k+phi)/10 at hRBack
  rw [hRB] at hRBack
  have hRBackLarge : 10≤R k+phi := by omega
  have hRBound : R k≤18 := hRAdm.2.2.1 k hkL
  have hRLowNext : carry R (k+1)=R k/10 := by
    change (R k+carry R k)/10=R k/10
    rw [hRL,Nat.add_zero]
  have hQBalance := nongrowth_equation R L k hRAdm hkL hR0
  change Q k+10*(carry R (k+1)+carry R (L-k))=2*R k+carry R k+phi at hQBalance
  rw [hRB,hRL,Nat.add_zero] at hQBalance
  have hGrowth := growth_identity Q L k hQAdm hQg hk0 hkL
  change S k+10*carry Q (L-(k-1))=output Q k+Q (k-1)+carry Q (L-k) at hGrowth
  rw [hQPrevious,hQPreviousBack] at hGrowth
  have hSFormula : S k=output Q k+5+carry Q (L-k) := by omega
  have hQOutput : output Q k≤9 := output_bounded Q k
  have hQBackBound : carry Q (L-k)≤1 :=
    carry_bounded Q L hQAdm.2.2.1 (L-k) (Nat.sub_le L k)
  have hSUpper : S k≤15 := by omega
  have hQBack := back_equation Q L k hQAdm hkL
  change carry Q (L-k)=(Q k+xi)/10 at hQBack
  have hQOutputEq : output Q k=Q k%10 := by
    simp only [output,hQL,Nat.add_zero]
  have hSExact : S k=Q k%10+5+(Q k+xi)/10 := by
    rw [hQOutputEq,hQBack] at hSFormula
    exact hSFormula
  have hSBack := back_equation S (L+1) k hSAdm hkS
  change carry S (L+1-k)=(S k+beta)/10 at hSBack
  rw [hSB] at hSBack
  have hSLower : 9≤S k := by omega
  have hSLowNext : carry S (k+1)=(S k+1)/10 := by
    change (S k+carry S k)/10=(S k+1)/10
    rw [hSL]
  have hZBalance := nongrowth_equation S (L+1) k hSAdm hkS hS0
  change Z k+10*(carry S (k+1)+carry S (L+1-k))=2*S k+carry S k+beta at hZBalance
  rw [hSB,hSL] at hZBalance
  have hZLowNext : carry Z (k+1)=Z k/10 := by
    change (Z k+carry Z k)/10=Z k/10
    rw [hZL,Nat.add_zero]
  have hZBack := back_equation Z (L+1) k hZAdm hkS
  change carry Z (L+1-k)=(Z k+zeta)/10 at hZBack
  have hWBalance := nongrowth_equation Z (L+1) k hZAdm hkS hZ0
  change W k+10*(carry Z (k+1)+carry Z (L+1-k))=2*Z k+carry Z k+zeta at hWBalance
  rw [hZL,Nat.add_zero] at hWBalance
  exact ElevenFiveFourFiveNextScalar.following_nine_rows
    (u k) (T k) (R k) (Q k) eta theta phi (carry T (k+1)) (carry R (k+1))
    (S k) (Z k) (W k) xi beta zeta (carry S (k+1)) (carry Z (k+1)) (carry Z (L+1-k))
    hUCases hEta hTheta hPhi hTLinear hTBackSmall hTLowNext hRBalance hRBackLarge hRBound
    hRLowNext hQBalance hXi hSExact hSLower hSUpper hBeta hZeta hSLowNext hZBalance
    hZLowNext hZBack hWBalance hSmall

end P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical.physical_five_tail_nine_rows
