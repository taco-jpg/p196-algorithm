import P196.Foundations.LychrelDigitSums

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing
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

private theorem bounded_bit_cases (n : Nat) (hn : n≤1) :
    n=0 ∨ n=1 := by
  omega

private theorem mirrored_six_row_scalar
    (x t r q eta theta phi : Nat)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hT : t=x%10+(x+eta)%10)
    (_hTB : 0=(t+theta)/10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (_hRB : 1=(r+phi)/10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    (x=2 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (x=3 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=3 ∧ t=7 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
    (x=3 ∧ t=7 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (x=4 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
    (x=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) := by
  have heCases : eta=0 ∨ eta=1 := bounded_bit_cases eta he
  have htCases : theta=0 ∨ theta=1 := bounded_bit_cases theta ht
  have hpCases : phi=0 ∨ phi=1 := bounded_bit_cases phi hp
  rcases hx with rfl | rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    rcases htCases with rfl | rfl <;>
    rcases hpCases with rfl | rfl
  · change t=4 at hT
    subst t
    change r=9 at hR
    subst r
    change q=18 at hQ
    subst q
    exact False.elim ((by decide : ¬((18 : Nat)=9 ∨ 18=10 ∨ 18=11 ∨ 18=14)) hCover)
  · change t=4 at hT
    subst t
    change r=9 at hR
    subst r
    change q=9 at hQ
    subst q
    decide
  · change t=4 at hT
    subst t
    change r=10 at hR
    subst r
    change q=0 at hQ
    subst q
    exact False.elim ((by decide : ¬((0 : Nat)=9 ∨ 0=10 ∨ 0=11 ∨ 0=14)) hCover)
  · change t=4 at hT
    subst t
    change r=10 at hR
    subst r
    change q=1 at hQ
    subst q
    exact False.elim ((by decide : ¬((1 : Nat)=9 ∨ 1=10 ∨ 1=11 ∨ 1=14)) hCover)
  · change t=5 at hT
    subst t
    change r=11 at hR
    subst r
    change q=2 at hQ
    subst q
    exact False.elim ((by decide : ¬((2 : Nat)=9 ∨ 2=10 ∨ 2=11 ∨ 2=14)) hCover)
  · change t=5 at hT
    subst t
    change r=11 at hR
    subst r
    change q=3 at hQ
    subst q
    exact False.elim ((by decide : ¬((3 : Nat)=9 ∨ 3=10 ∨ 3=11 ∨ 3=14)) hCover)
  · change t=5 at hT
    subst t
    change r=12 at hR
    subst r
    change q=4 at hQ
    subst q
    exact False.elim ((by decide : ¬((4 : Nat)=9 ∨ 4=10 ∨ 4=11 ∨ 4=14)) hCover)
  · change t=5 at hT
    subst t
    change r=12 at hR
    subst r
    change q=5 at hQ
    subst q
    exact False.elim ((by decide : ¬((5 : Nat)=9 ∨ 5=10 ∨ 5=11 ∨ 5=14)) hCover)
  · change t=6 at hT
    subst t
    change r=13 at hR
    subst r
    change q=6 at hQ
    subst q
    exact False.elim ((by decide : ¬((6 : Nat)=9 ∨ 6=10 ∨ 6=11 ∨ 6=14)) hCover)
  · change t=6 at hT
    subst t
    change r=13 at hR
    subst r
    change q=7 at hQ
    subst q
    exact False.elim ((by decide : ¬((7 : Nat)=9 ∨ 7=10 ∨ 7=11 ∨ 7=14)) hCover)
  · change t=6 at hT
    subst t
    change r=14 at hR
    subst r
    change q=8 at hQ
    subst q
    exact False.elim ((by decide : ¬((8 : Nat)=9 ∨ 8=10 ∨ 8=11 ∨ 8=14)) hCover)
  · change t=6 at hT
    subst t
    change r=14 at hR
    subst r
    change q=9 at hQ
    subst q
    decide
  · change t=7 at hT
    subst t
    change r=15 at hR
    subst r
    change q=10 at hQ
    subst q
    decide
  · change t=7 at hT
    subst t
    change r=15 at hR
    subst r
    change q=11 at hQ
    subst q
    decide
  · change t=7 at hT
    subst t
    change r=16 at hR
    subst r
    change q=12 at hQ
    subst q
    exact False.elim ((by decide : ¬((12 : Nat)=9 ∨ 12=10 ∨ 12=11 ∨ 12=14)) hCover)
  · change t=7 at hT
    subst t
    change r=16 at hR
    subst r
    change q=13 at hQ
    subst q
    exact False.elim ((by decide : ¬((13 : Nat)=9 ∨ 13=10 ∨ 13=11 ∨ 13=14)) hCover)
  · change t=8 at hT
    subst t
    change r=17 at hR
    subst r
    change q=14 at hQ
    subst q
    decide
  · change t=8 at hT
    subst t
    change r=17 at hR
    subst r
    change q=15 at hQ
    subst q
    exact False.elim ((by decide : ¬((15 : Nat)=9 ∨ 15=10 ∨ 15=11 ∨ 15=14)) hCover)
  · change t=8 at hT
    subst t
    change r=18 at hR
    subst r
    change q=16 at hQ
    subst q
    exact False.elim ((by decide : ¬((16 : Nat)=9 ∨ 16=10 ∨ 16=11 ∨ 16=14)) hCover)
  · change t=8 at hT
    subst t
    change r=18 at hR
    subst r
    change q=17 at hQ
    subst q
    exact False.elim ((by decide : ¬((17 : Nat)=9 ∨ 17=10 ∨ 17=11 ∨ 17=14)) hCover)
  · change t=9 at hT
    subst t
    change r=9 at hR
    subst r
    change q=18 at hQ
    subst q
    exact False.elim ((by decide : ¬((18 : Nat)=9 ∨ 18=10 ∨ 18=11 ∨ 18=14)) hCover)
  · change t=9 at hT
    subst t
    change r=9 at hR
    subst r
    change q=9 at hQ
    subst q
    decide
  · change t=9 at hT
    subst t
    change r=0 at hR
    subst r
    change q=0 at hQ
    subst q
    exact False.elim ((by decide : ¬((0 : Nat)=9 ∨ 0=10 ∨ 0=11 ∨ 0=14)) hCover)
  · change t=9 at hT
    subst t
    change r=0 at hR
    subst r
    change q=1 at hQ
    subst q
    exact False.elim ((by decide : ¬((1 : Nat)=9 ∨ 1=10 ∨ 1=11 ∨ 1=14)) hCover)

private theorem two_incoming_e_profile
    (e epsilon nu ell delta : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1) (hDelta : delta≤1)
    (hBack : nu=(e+delta)/10)
    (hLow : ell=(e+epsilon)/10)
    (hBalance : e+nu+1=10*ell) :
    e=9 ∧ nu=0 ∧ ell=1 ∧ epsilon=1 ∧ delta=0 := by
  by_cases hSmall : e≤8
  · have hB : nu=0 := by
      have hDiv : (e+delta)/10=0 := by omega
      exact hBack.trans hDiv
    have hL : ell=0 := by
      have hDiv : (e+epsilon)/10=0 := by omega
      exact hLow.trans hDiv
    omega
  · by_cases hNine : e=9
    · have hBDiv : (e+delta)/10=delta := by omega
      have hLDiv : (e+epsilon)/10=epsilon := by omega
      have hB : nu=delta := hBack.trans hBDiv
      have hL : ell=epsilon := hLow.trans hLDiv
      exact ⟨hNine,by omega,by omega,by omega,by omega⟩
    · have hTen : 10≤e := by omega
      have hB : nu=1 := by
        have hDiv : (e+delta)/10=1 := by omega
        exact hBack.trans hDiv
      have hL : ell=1 := by
        have hDiv : (e+epsilon)/10=1 := by omega
        exact hLow.trans hDiv
      omega

private theorem remaining_incoming_e_profile
    (e x epsilon nu ell delta : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1) (hDelta : delta≤1)
    (hx : x=3 ∨ x=4)
    (hBack : nu=(e+delta)/10)
    (hLow : ell=(e+epsilon)/10)
    (hBalance : e+nu+3=x+10*ell) :
    (x=3 ∧ ((e=0 ∧ nu=0 ∧ ell=0) ∨
      (e=9 ∧ nu=1 ∧ delta=1 ∧ ell=1 ∧ epsilon=1))) ∨
    (x=4 ∧ ((e=1 ∧ nu=0 ∧ ell=0) ∨
      (e=10 ∧ nu=1 ∧ ell=1))) := by
  by_cases hSmall : e≤8
  · have hB : nu=0 := by
      have hDiv : (e+delta)/10=0 := by omega
      exact hBack.trans hDiv
    have hL : ell=0 := by
      have hDiv : (e+epsilon)/10=0 := by omega
      exact hLow.trans hDiv
    rcases hx with hThree | hFour
    · exact Or.inl ⟨hThree,Or.inl ⟨by omega,hB,hL⟩⟩
    · exact Or.inr ⟨hFour,Or.inl ⟨by omega,hB,hL⟩⟩
  · by_cases hNine : e=9
    · have hBDiv : (e+delta)/10=delta := by omega
      have hLDiv : (e+epsilon)/10=epsilon := by omega
      have hB : nu=delta := hBack.trans hBDiv
      have hL : ell=epsilon := hLow.trans hLDiv
      rcases hx with hThree | hFour
      · exact Or.inl ⟨hThree,Or.inr ⟨hNine,by omega,by omega,by omega,by omega⟩⟩
      · omega
    · have hTen : 10≤e := by omega
      have hB : nu=1 := by
        have hDiv : (e+delta)/10=1 := by omega
        exact hBack.trans hDiv
      have hL : ell=1 := by
        have hDiv : (e+epsilon)/10=1 := by omega
        exact hLow.trans hDiv
      rcases hx with hThree | hFour
      · omega
      · exact Or.inr ⟨hFour,Or.inr ⟨by omega,hB,hL⟩⟩

private theorem incoming_rooms (E L k : Nat)
    (hLE : L=E+1) (hRoom : k+1<E) :
    k<E ∧ k<L ∧ k+1<L := by
  omega

private theorem incoming_balance_scalar (a out epsilon nu ell x : Nat)
    (hGrowth : x+10*epsilon=out+(3+9*epsilon)+nu)
    (hColumn : out+10*ell=a+epsilon) :
    a+nu+3=x+10*ell := by
  omega

private theorem incoming_two_balance_scalar (a nu ell x : Nat)
    (hBalance : a+nu+3=x+10*ell) (hTwo : x=2) :
    a+nu+1=10*ell := by
  omega

private theorem next_growth_lower_scalar (x out nu : Nat)
    (hGrowth : x+10*0=out+9+nu) :
    9≤x := by
  omega

private theorem zero_back_lower_nine_scalar (x eta : Nat)
    (hBack : 0=(x+eta)/10) (hLower : 9≤x) :
    x=9 ∧ eta=0 := by
  omega

private theorem next_reflected_index (L k : Nat) :
    L-1-(k+1)=L-((k+1)+1) := by
  omega

private theorem zero_back_eighteen_impossible (theta : Nat)
    (hBack : 0=(18+theta)/10) : False := by
  omega

theorem physical_low_zero_one_back_zero_zero_one
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1) :
    u k=2 ∨ u k=3 ∨ u k=4 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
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
  exact hUCases

theorem physical_mirrored_low_zero_one_rows
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L k=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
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
  have hTBq := back_equation T L k hTAdm hkL
  have hRBq := back_equation R L k hRAdm hkL
  rw [hTBk] at hTBq
  rw [hRBk] at hRBq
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
  have hUCases := physical_low_zero_one_back_zero_zero_one
    u L k hu hkL hU0 hT0 hUL hUB hTL hTB hRB
  have hRNG : carry R L=0 := hR0
  have hRLk : carry R k=0 := hRL
  have hQF := folded_emission_no_overflow R L k hkL hRAdm.2.2.2.1 hRNG
  rw [hind] at hQF
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQF
  rw [hRLk,Nat.add_zero] at hQF
  have hQCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := hCover
  have hCases := mirrored_six_row_scalar (u k) (T k) (R k) (Q k)
    eta theta phi hUCases hEta hTheta hPhi hTF hTBq hRF hRBq hQF hQCover
  refine ⟨hEta,hTheta,hPhi,?_⟩
  rcases hCases with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h1
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=0 := by
      change (R k+carry R k)/10=0
      rw [hRV,hRLk]
    exact Or.inl ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h2
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=1 := by
      change (R k+carry R k)/10=1
      rw [hRV,hRLk]
    exact Or.inr (Or.inl ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩)
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h3
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=1 := by
      change (R k+carry R k)/10=1
      rw [hRV,hRLk]
    exact Or.inr (Or.inr (Or.inl ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩))
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h4
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=1 := by
      change (R k+carry R k)/10=1
      rw [hRV,hRLk]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩)))
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h5
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=1 := by
      change (R k+carry R k)/10=1
      rw [hRV,hRLk]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩))))
  · obtain ⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV⟩ := h6
    have hUNext : carry u (k+1)=0 := by
      change (u k+carry u k)/10=0
      rw [hUV,hUL]
    have hTNext : carry T (k+1)=1 := by
      change (T k+carry T k)/10=1
      rw [hTV,hTLk]
    have hRNext : carry R (k+1)=0 := by
      change (R k+carry R k)/10=0
      rw [hRV,hRLk]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hUV,hTV,hRV,hQV,hEtaV,hThetaV,hPhiV,hUNext,hTNext,hRNext⟩)))))

theorem physical_mirrored_four_incoming_rows
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hk0 : 0<k) (hRoom : k+1<E)
    (hEPrevious : e (k-1)=3+9*carry e (E-(k-1)))
    (hELow : carry e k=carry e (E-(k-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L k=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0))) ∧
    carry e (E-(k-1))≤1 ∧ carry e (E-k)≤1 ∧
    carry e (E-(k+1))≤1 ∧ carry e (k+1)≤1 ∧
    e k+carry e (E-k)+3=u k+10*carry e (k+1) ∧
    u k≠2 ∧
    (    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0)) ∧
    (    (u k=3 ∧ ((e k=0 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=9 ∧ carry e (E-k)=1 ∧ carry e (E-(k+1))=1 ∧
        carry e (k+1)=1 ∧ carry e (E-(k-1))=1))) ∨
    (u k=4 ∧ ((e k=1 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hRooms := incoming_rooms E L k hLE hRoom
  have hkE : k<E := hRooms.1
  have hkL : k<L := hRooms.2.1
  have hNextL : k+1<L := hRooms.2.2
  have hNext0 : 0<k+1 := Nat.zero_lt_succ k
  have hNextPrevious : k+1-1=k := Nat.add_sub_cancel k 1
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hPoint := physical_mirrored_low_zero_one_rows
    u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hRows := hPoint.2.2.2
  have hEpsilon : carry e (E-(k-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k-1)) (Nat.sub_le E (k-1))
  have hNu : carry e (E-k)≤1 :=
    carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le E k)
  have hDelta : carry e (E-(k+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le E (k+1))
  have hEll : carry e (k+1)≤1 :=
    carry_bounded e E he.2.2.1 (k+1) (Nat.le_of_lt hRoom)
  have hEGrowth := growth_identity e E k he heg hk0 hkE
  rw [heu k hkL,hEPrevious] at hEGrowth
  have hEColumn := column_equation e k
  rw [hELow] at hEColumn
  have hBalance : e k+carry e (E-k)+3=u k+10*carry e (k+1) :=
    incoming_balance_scalar (e k) (output e k) (carry e (E-(k-1)))
      (carry e (E-k)) (carry e (k+1)) (u k) hEGrowth hEColumn
  have hEBack := back_equation e E k he hkE
  have hELowRecurrence : carry e (k+1)=(e k+carry e (E-(k-1)))/10 := by
    change (e k+carry e k)/10=(e k+carry e (E-(k-1)))/10
    rw [hELow]
  have hNoTwo : u k≠2 := by
    intro hTwo
    have hTwoBalance : e k+carry e (E-k)+1=10*carry e (k+1) :=
      incoming_two_balance_scalar (e k) (carry e (E-k)) (carry e (k+1))
        (u k) hBalance hTwo
    have hEProfile := two_incoming_e_profile
      (e k) (carry e (E-(k-1))) (carry e (E-k))
      (carry e (k+1)) (carry e (E-(k+1)))
      (he.2.2.1 k hkE) hEpsilon hDelta hEBack hELowRecurrence hTwoBalance
    have hENine : e k=9 := hEProfile.1
    have hNuZero : carry e (E-k)=0 := hEProfile.2.1
    have hTwoPorts : carry u (k+1)=0 ∧ carry u (L-(k+1))=0 ∧
        carry T (L-(k+1))=0 := by
      rcases hRows with h1 | h2 | h3 | h4 | h5 | h6
      · obtain ⟨_hU,_hT,_hR,_hQ,hUBNext,hTBNext,_hRBNext,hULNext,_hTLNext,_hRLNext⟩ := h1
        exact ⟨hULNext,hUBNext,hTBNext⟩
      · exact False.elim ((by decide : (2 : Nat)≠3) (hTwo.symm.trans h2.1))
      · exact False.elim ((by decide : (2 : Nat)≠3) (hTwo.symm.trans h3.1))
      · exact False.elim ((by decide : (2 : Nat)≠3) (hTwo.symm.trans h4.1))
      · exact False.elim ((by decide : (2 : Nat)≠4) (hTwo.symm.trans h5.1))
      · exact False.elim ((by decide : (2 : Nat)≠4) (hTwo.symm.trans h6.1))
    obtain ⟨hULNext,hUBNext,hTBNext⟩ := hTwoPorts
    have hNextGrowth := growth_identity e E (k+1) he heg hNext0 hRoom
    rw [hNextPrevious,heu (k+1) hNextL,hENine,hNuZero] at hNextGrowth
    have hLower : 9≤u (k+1) :=
      next_growth_lower_scalar (u (k+1)) (output e (k+1))
        (carry e (E-(k+1))) hNextGrowth
    have hNextUBack := back_equation u L (k+1) hu hNextL
    rw [hUBNext] at hNextUBack
    have hNextValues := zero_back_lower_nine_scalar (u (k+1))
      (carry u (L-((k+1)+1))) hNextUBack hLower
    have hUNine : u (k+1)=9 := hNextValues.1
    have hInnerZero : carry u (L-((k+1)+1))=0 := hNextValues.2
    have hNextTF := folded_emission_no_overflow u L (k+1) hNextL hu.2.2.2.1 hU0
    have hind : L-1-(k+1)=L-((k+1)+1) := next_reflected_index L k
    rw [hind] at hNextTF
    change T (k+1)=(u (k+1)+carry u (k+1))%10+
      (u (k+1)+carry u (L-((k+1)+1)))%10 at hNextTF
    rw [hUNine,hULNext,hInnerZero] at hNextTF
    have hTEighteen : T (k+1)=18 := hNextTF
    have hNextTBack := back_equation T L (k+1) hTAdm hNextL
    rw [hTBNext,hTEighteen] at hNextTBack
    exact zero_back_eighteen_impossible (carry T (L-((k+1)+1))) hNextTBack
  have hFiveRows :
        (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
        (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
        (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
        (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
        (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0) := by
    rcases hRows with h1 | h2 | h3 | h4 | h5 | h6
    · exact False.elim (hNoTwo h1.1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h6))))
  have hThreeOrFour : u k=3 ∨ u k=4 := by
    rcases hFiveRows with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1.1
    · exact Or.inl h2.1
    · exact Or.inl h3.1
    · exact Or.inr h4.1
    · exact Or.inr h5.1
  have hEProfile := remaining_incoming_e_profile
    (e k) (u k) (carry e (E-(k-1))) (carry e (E-k))
    (carry e (k+1)) (carry e (E-(k+1)))
    (he.2.2.1 k hkE) hEpsilon hDelta hThreeOrFour
    hEBack hELowRecurrence hBalance
  exact ⟨hPoint,hEpsilon,hNu,hDelta,hEll,hBalance,hNoTwo,hFiveRows,hEProfile⟩

#print axioms physical_low_zero_one_back_zero_zero_one
#print axioms physical_mirrored_low_zero_one_rows
#print axioms physical_mirrored_four_incoming_rows
end P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing
