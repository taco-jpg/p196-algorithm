import P196.Foundations.LychrelDigitSums

/-! Actual mirrored E17/A9 history. All four profiles remain; selected-Q refinement is conditional in the conclusion. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming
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

private theorem a_growth_output (e out : Nat)
    (h : e+10*1=out+9+1) : e=out := by omega

private theorem e_growth_output (u out back : Nat)
    (h : u+10*1=out+17+back) : u=out+7+back := by omega

private theorem e_profile_from_u_back
    (e eps u eta back low : Nat)
    (he : e≤9) (hEps : eps≤1) (hEta : eta≤1)
    (hBack : back=(e+eps)/10) (hLow : low=(e+1)/10)
    (hU : u=(e+1)%10+7+back) (hUBack : 1=(u+eta)/10) :
    e≤8 ∧ back=0 ∧ low=0 ∧ u=e+8 ∧ u≤16 := by
  by_cases hNine : e=9
  · have hBackBound : back≤1 := by omega
    rw [hNine] at hU
    omega
  have hEight : e≤8 := by omega
  have hBackZero : back=0 := by omega
  have hLowZero : low=0 := by omega
  have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
  rw [hMod,hBackZero] at hU
  exact ⟨hEight,hBackZero,hLowZero,by omega,by omega⟩

private theorem a_profile_from_small_output
    (a e inner : Nat) (ha : a≤18) (he : e≤8) (hi : inner≤1)
    (hBack : 1=(a+inner)/10) (hMod : e=a%10) :
    a=e+10 ∧ a/10=1 := by
  have hLower : 9≤a := by omega
  have hNotNine : a≠9 := by
    intro hNine
    rw [hNine] at hMod
    omega
  have hDiv : a/10=1 := by omega
  have h := Nat.mod_add_div a 10
  rw [hDiv] at h
  exact ⟨by omega,hDiv⟩

private theorem mirrored_upper_sixteen_values
    (x t r eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10) :
    x=9 ∨ x=12 ∨ x=13 ∨ x=14 := by
  have hLower : 9≤x := by omega
  by_cases hNine : x=9
  · exact Or.inl hNine
  have hTen : 10≤x := by omega
  have hXDiv : x/10=1 := by omega
  have hEtaDiv : (x+eta)/10=1 := by omega
  have hXMod := Nat.mod_add_div x 10
  have hEtaMod := Nat.mod_add_div (x+eta) 10
  rw [hXDiv] at hXMod
  rw [hEtaDiv] at hEtaMod
  have hTUpper : t≤9 := by omega
  have hXUpper : x≤14 := by omega
  have hRLower : 9≤r := by omega
  have hModOne : (t+1)%10≤t+1 := Nat.mod_le (t+1) 10
  have hModInner : (t+theta)%10≤t+theta := Nat.mod_le (t+theta) 10
  have hNotSmall : 12≤x := by
    apply Classical.byContradiction
    intro hSmall
    have hTThree : t≤3 := by omega
    omega
  omega

def MirroredSeventeenRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=0) ∨
  (x=12 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0)

private theorem scalar_mirrored_seven_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 1=(x+eta)/10) (htBack : 0=(t+theta)/10)
    (hrBack : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hUL : ul=x/10) (hTL : tl=(t+1)/10) (hRL : rl=r/10)
    (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14)
    (hAllowed : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    MirroredSeventeenRows x t r q eta theta phi ul tl rl := by
  have hQLower : 9≤q := by
    rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
  unfold MirroredSeventeenRows
  rcases hValues with hX | hX | hX | hX
  · have hEtaOne : eta=1 := by omega
    have hTNine : t=9 := by omega
    have hThetaZero : theta=0 := by omega
    have hRNine : r=9 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inl ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩
  · have hTBounds : 4≤t ∧ t≤5 := by omega
    have hRBounds : 9≤r ∧ r≤12 := by omega
    have hRNine : r=9 := by omega
    have hTFour : t=4 := by omega
    have hEtaZero : eta=0 := by omega
    have hThetaZero : theta=0 := by omega
    have hPhiOne : phi=1 := by omega
    exact Or.inr (Or.inl ⟨hX,hTFour,hRNine,by omega,hEtaZero,hThetaZero,
      hPhiOne,by omega,by omega,by omega⟩)
  · by_cases hEtaZero : eta=0
    · have hTSix : t=6 := by omega
      have hRBounds : 13≤r ∧ r≤14 := by omega
      have hRFourteen : r=14 := by omega
      have hThetaOne : theta=1 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX,hTSix,hRFourteen,by omega,
        hEtaZero,hThetaOne,hPhiOne,by omega,by omega,by omega⟩))
    · have hEtaOne : eta=1 := by omega
      have hTSeven : t=7 := by omega
      have hRValue : r=15+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRFifteen : r=15 := by omega
      have hPhiCases : phi=0 ∨ phi=1 := by omega
      rcases hPhiCases with hPhiZero | hPhiOne
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiZero,by omega,by omega,by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX,hTSeven,hRFifteen,by omega,hEtaOne,hThetaZero,
            hPhiOne,by omega,by omega,by omega⟩))))
  · by_cases hEtaZero : eta=0
    · have hTEight : t=8 := by omega
      have hRValue : r=17+theta := by omega
      have hThetaZero : theta=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      have hRSeventeen : r=17 := by omega
      have hPhiZero : phi=0 := by
        rcases hAllowed with h9 | h10 | h11 | h14 <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hX,hTEight,hRSeventeen,by omega,hEtaZero,hThetaZero,
          hPhiZero,by omega,by omega,by omega⟩)))))
    · have hEtaOne : eta=1 := by omega
      have hTNine : t=9 := by omega
      have hThetaZero : theta=0 := by omega
      have hRNine : r=9 := by omega
      have hPhiOne : phi=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hX,hTNine,hRNine,by omega,hEtaOne,hThetaZero,
          hPhiOne,by omega,by omega,by omega⟩)))))

private theorem values_to_incoming_profiles (x e a ul : Nat)
    (hU : x=e+8) (hA : a=e+10) (hLow : ul=x/10)
    (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14) :
    (x=9 ∧ e=1 ∧ a=11 ∧ ul=0) ∨
    (x=12 ∧ e=4 ∧ a=14 ∧ ul=1) ∨
    (x=13 ∧ e=5 ∧ a=15 ∧ ul=1) ∨
    (x=14 ∧ e=6 ∧ a=16 ∧ ul=1) := by
  rcases hValues with h | h | h | h
  · exact Or.inl ⟨h,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨h,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,by omega,by omega,by omega⟩))

private theorem actual_mirrored_bounded
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hk : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u k=9 ∨ u k=12 ∨ u k=13 ∨ u k=14) ∧
    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
      MirroredSeventeenRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T k=1 := hTL
  have hTBack : carry T (L-k)=0 := hTB
  have hRLow : carry R k=0 := hRL
  have hRBack : carry R (L-k)=1 := hRB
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
  have hUBEq := back_equation u L k hu hk
  have hTBEq := back_equation T L k hTAdm hk
  have hRBEq := back_equation R L k hRAdm hk
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  change 1=(u k+eta)/10 at hUBEq
  change 0=(T k+theta)/10 at hTBEq
  change 1=(R k+phi)/10 at hRBEq
  have hind : L-1-k=L-(k+1) := by omega
  have hTF := folded_emission_no_overflow u L k hk hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L k hk hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L k hk hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hTF
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hRF
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQF
  rw [hUL,Nat.add_zero] at hTF
  rw [hTLow] at hRF
  rw [hRLow,Nat.add_zero] at hQF
  have hUNext : carry u (k+1)=u k/10 := by
    change (u k+carry u k)/10=u k/10
    rw [hUL,Nat.add_zero]
  have hTNext : carry T (k+1)=(T k+1)/10 := by
    change (T k+carry T k)/10=(T k+1)/10
    rw [hTLow]
  have hRNext : carry R (k+1)=R k/10 := by
    change (R k+carry R k)/10=R k/10
    rw [hRLow,Nat.add_zero]
  have hValues := mirrored_upper_sixteen_values (u k) (T k) (R k) eta theta phi
    hUpper hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF
  refine ⟨hValues,?_⟩
  intro hAllowed
  exact scalar_mirrored_seven_rows (u k) (T k) (R k) (Q k) eta theta phi
    (carry u (k+1)) (carry T (k+1)) (carry R (k+1))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF
    hUNext hTNext hRNext hValues hAllowed

theorem physical_mirrored_seventeen_nine_incoming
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
    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)
    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=1)
    (hTB : carry (nextColumns u L) (L-(m+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    e k≤8 ∧ u k=e k+8 ∧ a k=e k+10 ∧
    carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    carry a (A-k)=1 ∧ carry a (k+1)=1 ∧
    ((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨
     (u k=12 ∧ e k=4 ∧ a k=14 ∧ carry u (k+1)=1) ∨
     (u k=13 ∧ e k=5 ∧ a k=15 ∧ carry u (k+1)=1) ∨
     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1)) ∧
    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
      MirroredSeventeenRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))) := by
  let k := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by
    rw [hAE]
    exact Nat.lt_trans hkA (Nat.lt_succ_self A)
  have hkL : k<L := by
    rw [hEL]
    exact Nat.lt_trans hkE (Nat.lt_succ_self E)
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hABackAt : carry a (A-k)=1 := hABack
  have hALowAt : carry a k=0 := hALow
  have hELowAt : carry e k=1 := hELow
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious,hAPreviousBack,hABackAt] at hAGrowth
  have hAIdentity : e k=output a k :=
    a_growth_output (e k) (output a k) hAGrowth
  have hEUpper : e k≤9 := by
    rw [hAIdentity]
    exact output_bounded a k
  have hAMod : e k=a k%10 := by
    change e k=(a k+carry a k)%10 at hAIdentity
    simpa only [hALowAt,Nat.add_zero] using hAIdentity
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+7+carry e (E-k) :=
    e_growth_output (u k) (output e k) (carry e (E-k)) hEGrowth
  change u k=(e k+carry e k)%10+7+carry e (E-k) at hUIdentity
  rw [hELowAt] at hUIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hUInner : carry u (L-(k+1))≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBack := back_equation u L k hu hkL
  rw [hUB] at hUBack
  have hELowNext : carry e (k+1)=(e k+1)/10 := by
    change (e k+carry e k)/10=(e k+1)/10
    rw [hELowAt]
  have hEProfile := e_profile_from_u_back (e k) (carry e (E-(k+1)))
    (u k) (carry u (L-(k+1))) (carry e (E-k)) (carry e (k+1))
    hEUpper hEInner hUInner hEBack hELowNext hUIdentity hUBack
  have hABackEquation := back_equation a A k ha hkA
  rw [hABackAt] at hABackEquation
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hAProfile := a_profile_from_small_output (a k) (e k)
    (carry a (A-(k+1))) (ha.2.2.1 k hkA)
    hEProfile.1 hAInner hABackEquation hAMod
  have hANext : carry a (k+1)=1 := by
    change (a k+carry a k)/10=1
    simpa only [hALowAt,Nat.add_zero] using hAProfile.2
  have hRow := actual_mirrored_bounded u L k hu hkL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hEProfile.2.2.2.2
  have hULowAt : carry u k=0 := hUL
  have hUNext : carry u (k+1)=u k/10 := by
    change (u k+carry u k)/10=u k/10
    rw [hULowAt,Nat.add_zero]
  have hProfiles := values_to_incoming_profiles (u k) (e k) (a k)
    (carry u (k+1)) hEProfile.2.2.2.1 hAProfile.1 hUNext hRow.1
  exact ⟨hEProfile.1,hEProfile.2.2.2.1,hAProfile.1,
    hEProfile.2.1,hEProfile.2.2.1,hABackAt,hANext,hProfiles,hRow.2⟩

end P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming
