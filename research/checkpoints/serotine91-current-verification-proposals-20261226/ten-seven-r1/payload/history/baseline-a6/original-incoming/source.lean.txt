import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero

/-! Continue the SAME repeated-five branch through the column after its forced zero.
The existing public narrow inlet theorem handles U <= 10.  The larger cases retain
all actual U/T/R reflected carries.  The second endpoint also retains the correlated
A/E incoming columns; no orbit occurrence or induction hypothesis is added. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FollowingRows (x t r q eta theta phi : Nat) : Prop :=
  (x=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=0 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=17 ∧ t=14 ∧ r=9 ∧ q=0 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=17 ∧ t=15 ∧ r=10+theta ∧ q=1+2*theta+phi ∧ eta=1) ∨
  (x=18 ∧ t=16+eta ∧ r=12+2*eta+theta ∧ q=5+4*eta+2*theta+phi)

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

private theorem back_one_lower (x b : Nat) (hb : b≤1)
    (hBack : 1=(x+b)/10) : 9≤x := by
  omega

private theorem nine_back_bit (b : Nat) (hb : b≤1)
    (hBack : 1=(9+b)/10) : b=1 := by
  omega

private theorem zero_emission_balance (x b y : Nat)
    (hLo : 10≤x) (hHi : x≤18) (hb : b≤1)
    (hEmission : y=x%10+(x+b)%10) : y+20=2*x+b := by
  have hDiv : x/10=1 := by omega
  have hBackDiv : (x+b)/10=1 := by omega
  have hLowRemainder := Nat.mod_add_div x 10
  have hBackRemainder := Nat.mod_add_div (x+b) 10
  rw [hDiv] at hLowRemainder
  rw [hBackDiv] at hBackRemainder
  omega

private theorem one_emission_balance (x b y : Nat)
    (hLo : 10≤x) (hHi : x≤18) (hb : b≤1)
    (hEmission : y=(x+1)%10+(x+b)%10) : y+20=2*x+1+b := by
  have hDiv : (x+1)/10=1 := by omega
  have hBackDiv : (x+b)/10=1 := by omega
  have hLowRemainder := Nat.mod_add_div (x+1) 10
  have hBackRemainder := Nat.mod_add_div (x+b) 10
  rw [hDiv] at hLowRemainder
  rw [hBackDiv] at hBackRemainder
  omega

private theorem large_zero_profile (x t r q eta theta phi : Nat)
    (hLo : 11≤x) (hHi : x≤18)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hTB : 1=(t+theta)/10) (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    FollowingRows x t r q eta theta phi := by
  have hTBalance := zero_emission_balance x eta t (by omega) hHi hEta hT
  have hTLo := back_one_lower t theta hTheta hTB
  have hTHi : t≤17 := by
    clear hT hR hQ hTB hRB
    omega
  by_cases hTNine : t=9
  · have hThetaOne : theta=1 :=
      nine_back_bit theta hTheta (by simpa only [hTNine] using hTB)
    have hRNine : r=9 := by simpa only [hTNine,hThetaOne] using hR
    have hPhiOne : phi=1 :=
      nine_back_bit phi hPhi (by simpa only [hRNine] using hRB)
    have hQZero : q=0 := by simpa only [hRNine,hPhiOne] using hQ
    have hX : x=14 := by
      clear hT hR hQ hTB hRB
      omega
    have hEtaOne : eta=1 := by
      clear hT hR hQ hTB hRB
      omega
    exact Or.inr (Or.inl ⟨hX,hTNine,hRNine,hQZero,hEtaOne,hThetaOne,hPhiOne⟩)
  have hTTen : 10≤t := by omega
  have hRBalance := zero_emission_balance t theta r hTTen (by omega) hTheta hR
  have hRLo := back_one_lower r phi hPhi hRB
  have hRHi : r≤15 := by
    clear hT hR hQ hTB hRB
    omega
  by_cases hRNine : r=9
  · have hPhiOne : phi=1 :=
      nine_back_bit phi hPhi (by simpa only [hRNine] using hRB)
    have hQZero : q=0 := by simpa only [hRNine,hPhiOne] using hQ
    have hTFourteen : t=14 := by
      clear hT hR hQ hTB hRB
      omega
    have hThetaOne : theta=1 := by
      clear hT hR hQ hTB hRB
      omega
    have hX : x=17 := by
      clear hT hR hQ hTB hRB
      omega
    have hEtaZero : eta=0 := by
      clear hT hR hQ hTB hRB
      omega
    exact Or.inr (Or.inr (Or.inl
      ⟨hX,hTFourteen,hRNine,hQZero,hEtaZero,hThetaOne,hPhiOne⟩))
  have hRTen : 10≤r := by omega
  have hQBalance := one_emission_balance r phi q hRTen (by omega) hPhi hQ
  clear hT hR hQ hTB hRB
  have hXCases : x=17 ∨ x=18 := by omega
  rcases hXCases with hX | hX
  · have hEtaOne : eta=1 := by omega
    have hTFifteen : t=15 := by omega
    have hRValue : r=10+theta := by omega
    have hQValue : q=1+2*theta+phi := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hX,hTFifteen,hRValue,hQValue,hEtaOne⟩)))
  · have hTValue : t=16+eta := by omega
    have hRValue : r=12+2*eta+theta := by omega
    have hQValue : q=5+4*eta+2*theta+phi := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX,hTValue,hRValue,hQValue⟩)))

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

private theorem incoming_e_profiles (e eps u back lowNext : Nat)
    (hLo : 2≤e) (hHi : e≤13) (hEps : eps≤1)
    (hBack : back=(e+eps)/10) (hLow : lowNext=e/10)
    (hU : u=e%10+8+back) (hCases : u=9 ∨ u=14 ∨ u=17 ∨ u=18) :
    (u=9 ∧ e=10 ∧ back=1 ∧ lowNext=1) ∨
    (u=14 ∧ e=6 ∧ back=0 ∧ lowNext=0) ∨
    (u=17 ∧ e=9 ∧ back=0 ∧ lowNext=0 ∧ eps=0) ∨
    (u=18 ∧ e=9 ∧ back=1 ∧ lowNext=0 ∧ eps=1) := by
  by_cases hSmall : e≤8
  · have hBackZero : back=0 := by omega
    have hLowZero : lowNext=0 := by omega
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hMod,hBackZero] at hU
    have hFourteen : u=14 := by rcases hCases with h | h | h | h <;> omega
    have hSix : e=6 := by omega
    exact Or.inr (Or.inl ⟨hFourteen,hSix,hBackZero,hLowZero⟩)
  by_cases hNine : e=9
  · have hLowZero : lowNext=0 := by omega
    have hBackEps : back=eps := by omega
    have hUValue : u=17+eps := by
      rw [hNine,hBackEps] at hU
      omega
    have hEpsCases : eps=0 ∨ eps=1 := by omega
    rcases hEpsCases with hZero | hOne
    · exact Or.inr (Or.inr (Or.inl
        ⟨by omega,hNine,by omega,hLowZero,hZero⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨by omega,hNine,by omega,hLowZero,hOne⟩))
  have hTen : 10≤e := by omega
  have hBackOne : back=1 := by omega
  have hLowOne : lowNext=1 := by omega
  have hDiv : e/10=1 := by omega
  have hMod := Nat.mod_add_div e 10
  rw [hDiv] at hMod
  have hNineU : u=9 := by rcases hCases with h | h | h | h <;> omega
  have hTenE : e=10 := by omega
  exact Or.inl ⟨hNineU,hTenE,hBackOne,hLowOne⟩

theorem actual_reflected_one_zero_following_rows
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=0)
    (hTBack : carry (nextColumns u L) (L-i)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(i+1))≤1 ∧ carry T (L-(i+1))≤1 ∧ carry R (L-(i+1))≤1 ∧
    FollowingRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  change eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    FollowingRows (u i) (T i) (R i) (Q i) eta theta phi
  refine ⟨hEta,hTheta,hPhi,?_⟩
  by_cases hUpper : u i≤10
  · have hNarrow :=
      ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following
        u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper
    obtain ⟨hX,hT,hR,hQ,hEtaOne,hThetaOne,hPhiOne,_hUL,_hTL,_hRL⟩ := hNarrow
    exact Or.inl ⟨hX,hT,hR,hQ,hEtaOne,hThetaOne,hPhiOne⟩
  have hXLo : 11≤u i := by omega
  have hXHi : u i≤18 := hu.2.2.1 i hi
  have hTB := back_equation T L i hTAdm hi
  have hRB := back_equation R L i hRAdm hi
  have hTBAt : carry T (L-i)=1 := hTBack
  have hRBAt : carry R (L-i)=1 := hRBack
  rw [hTBAt] at hTB
  rw [hRBAt] at hRB
  change 1=(T i+theta)/10 at hTB
  change 1=(R i+phi)/10 at hRB
  have hind : L-1-i=L-(i+1) := by omega
  have hT := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hR := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQ := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hT hR hQ
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hT
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hR
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQ
  have hTLAt : carry T i=0 := hTLow
  have hRLAt : carry R i=1 := hRLow
  rw [hULow,Nat.add_zero] at hT
  rw [hTLAt,Nat.add_zero] at hR
  rw [hRLAt] at hQ
  exact large_zero_profile (u i) (T i) (R i) (Q i) eta theta phi
    hXLo hXHi hEta hTheta hPhi hTB hRB hT hR hQ

theorem physical_eight_incoming_following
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
    (hEPrevious : e m=8) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=3+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
      FollowingRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))) ∧
    2≤e k ∧ e k≤13 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=9 ∧ e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=7+9*carry a (A-k)) ∨
     (u k=14 ∧ e k=6 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=3+9*carry a (A-k)) ∨
     (u k=17 ∧ e k=9 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=0 ∧ a k=6+9*carry a (A-k)) ∨
     (u k=18 ∧ e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=1 ∧ a k=6+9*carry a (A-k))) := by
  let k := m+1
  have hk0 : 0<k := Nat.zero_lt_succ m
  have hkA : k<A := hRoom
  have hkE : k<E := by dsimp [k]; omega
  have hkL : k<L := by dsimp [k]; omega
  have hPrevious : k-1=m := Nat.add_sub_cancel m 1
  have hEAt : nextColumns e E k=u k := heu k hkL
  have hAAt : nextColumns a A k=e k := hae k hkE
  have hFollowing := actual_reflected_one_zero_following_rows
    u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hUCases : u k=9 ∨ u k=14 ∨ u k=17 ∨ u k=18 := by
    have hRows := hFollowing.2.2.2
    rcases hRows with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have hADelta : carry a (A-m)≤1 :=
    carry_bounded a A ha.2.2.1 (A-m) (Nat.sub_le A m)
  have hABounded : carry a (A-k)≤1 :=
    carry_bounded a A ha.2.2.1 (A-k) (Nat.sub_le A k)
  have hAOutput : output a k≤9 := output_bounded a k
  have hAGrowth := growth_identity a A k ha hag hk0 hkA
  rw [hPrevious,hAAt,hAPrevious] at hAGrowth
  have hAIdentity :
      e k+carry a (A-m)=output a k+3+carry a (A-k) := by omega
  have hELower : 2≤e k := by omega
  have hEUpper : e k≤13 := by omega
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth
  have hUIdentity : u k=output e k+8+carry e (E-k) := by omega
  have hELowAt : carry e k=0 := hELow
  change u k=(e k+carry e k)%10+8+carry e (E-k) at hUIdentity
  rw [hELowAt,Nat.add_zero] at hUIdentity
  have hEBack := back_equation e E k he hkE
  have hEInner : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hELowNext : carry e (k+1)=e k/10 := by
    change (e k+carry e k)/10=e k/10
    rw [hELowAt,Nat.add_zero]
  have hECases := incoming_e_profiles (e k) (carry e (E-(k+1))) (u k)
    (carry e (E-k)) (carry e (k+1))
    hELower hEUpper hEInner hEBack hELowNext hUIdentity hUCases
  have hALowAt : carry a k=carry a (A-m) := hALow
  have hAColumn := column_equation a k
  rw [hALowAt] at hAColumn
  have hABalance :
      e k+10*carry a (k+1)=a k+3+carry a (A-k) := by omega
  have hABack := back_equation a A k ha hkA
  have hAInner : carry a (A-(k+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
  have hALowRecurrence :
      carry a (k+1)=(a k+carry a (A-m))/10 := by
    change (a k+carry a k)/10=(a k+carry a (A-m))/10
    rw [hALowAt]
  have hAProfile : ∀ c : Nat, c≤8 → e k=c+3 →
      a k=c+9*carry a (A-k) ∧
      carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 := by
    intro c hc hE
    have hBalance : a k+carry a (A-k)=c+10*carry a (k+1) := by omega
    exact incoming_a_affine (a k) (carry a (A-m)) (carry a (A-(k+1)))
      (carry a (A-k)) (carry a (k+1)) c
      (ha.2.2.1 k hkA) hADelta hAInner hc hABack hALowRecurrence hBalance
  refine ⟨hFollowing,hELower,hEUpper,?_⟩
  rcases hECases with
    ⟨hU,hE,hBack,hNext⟩ | ⟨hU,hE,hBack,hNext⟩ |
    ⟨hU,hE,hBack,hNext,hInner⟩ | ⟨hU,hE,hBack,hNext,hInner⟩
  · have hA := hAProfile 7 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,Or.inl ⟨hU,hE,hBack,hNext,hA.1⟩⟩
  · have hA := hAProfile 3 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,Or.inr (Or.inl ⟨hU,hE,hBack,hNext,hA.1⟩)⟩
  · have hA := hAProfile 6 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,
      Or.inr (Or.inr (Or.inl ⟨hU,hE,hBack,hNext,hInner,hA.1⟩))⟩
  · have hA := hAProfile 6 (by decide) (by omega)
    exact ⟨hA.2.1,hA.2.2,
      Or.inr (Or.inr (Or.inr ⟨hU,hE,hBack,hNext,hInner,hA.1⟩))⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.actual_reflected_one_zero_following_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.physical_eight_incoming_following

end P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
