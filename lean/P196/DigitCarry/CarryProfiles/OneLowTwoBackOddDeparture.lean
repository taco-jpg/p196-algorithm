import P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary

/-! Matched E1/10 departures from low100/back011.
U6 is impossible; U4 has six exact following rows under the SAME Q cover.
Source candidate only: no native process is run by this construction. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


def FourNextRows (x t r q eta theta phi : Nat) : Prop :=
  (x=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=7 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=8 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=9 ∧ t=18 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=0)

def FourNextStrictRows (x t r eta theta phi : Nat) : Prop :=
  (x=4 ∧ t=9 ∧ r=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=7 ∧ t=14 ∧ r=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=8 ∧ t=17 ∧ r=14 ∧ eta=1 ∧ theta=0 ∧ phi=1)

def FourNextExitRows (x t r q eta theta phi : Nat) : Prop :=
  (x=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=9 ∧ t=18 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=0)

def FourFollowing (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let j := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e i=3+9*carry e (E-i) ∧ carry e j=carry e (E-i) ∧
  j<E ∧
  FourNextRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  e j=(u j-3)+9*carry e (E-j) ∧
  carry e (j+1)=carry e (E-j) ∧
  carry u (j+1)=u j/10 ∧
  carry T (j+1)=T j/10 ∧ carry R (j+1)=R j/10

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

private theorem matched_growth_upper
    (value digit oldBack nextBack base : Nat)
    (hDigit : digit≤9) (hNext : nextBack≤1)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+nextBack) :
    value≤base+10 := by
  omega


private theorem next_admissible_nongrowth
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (h0 : carry q N=0) :
    Admissible N (nextColumns q N) := by
  have hw : nextWidth q N=N := by
    unfold nextWidth
    exact if_pos (show carry q N=0 from h0)
  simpa only [hw] using NormalizationBridge.admissible_next q N hq

private theorem next_in_grown_width (E L i : Nat)
    (hEL : L=E+1) (hi : i<E) : i+1<L := by omega

private theorem room_from_grown_width (E L j : Nat)
    (hEL : L=E+1) (h : j+1<L) : j<E := by omega

private theorem successor_pred (i : Nat) : i+1-1=i := by omega

private theorem room_from_zero_low_one_back
    (q : Nat → Nat) (N j : Nat) (hq : Admissible N q) (hj : j<N)
    (hNG : carry q N=0) (hLow : carry q j=0)
    (hBack : carry q (N-j)=1) :
    j+1<N := by
  apply Classical.byContradiction
  intro hn
  have hEnd : j+1=N := by omega
  have hInner : N-(j+1)=0 := by omega
  have hZero : carry q 0=0 := rfl
  have hBackward := back_equation q N j hq hj
  rw [hBack,hInner,hZero,Nat.add_zero] at hBackward
  have hForward : carry q (j+1)=(q j+carry q j)/10 := rfl
  rw [hEnd,hNG,hLow,Nat.add_zero] at hForward
  omega

private theorem matched_balance
    (a value oldBack back lowNext digit base c : Nat)
    (hColumn : digit+10*lowNext=a+oldBack)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+back)
    (hValue : value=base+c) :
    a+back=c+10*lowNext := by omega

private theorem matched_incoming
    (e u : Nat → Nat) (E L i base c : Nat)
    (he : Admissible E e) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=base+c) (hC1 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_balance (e i) (u i) (carry e (E-(i-1)))
    (carry e (E-i)) (carry e (i+1)) (output e i) base c
    hColumn hGrowth hValue
  have hBack := back_equation e E i he hi
  have hForward : carry e (i+1)=(e i+carry e i)/10 := rfl
  rw [hLow] at hForward
  have hAlpha := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  exact incoming_a_base (e i) (carry e (E-(i-1))) (carry e (E-(i+1)))
    (carry e (E-i)) (carry e (i+1)) c (he.2.2.1 i hi)
    hAlpha hDelta hC1 hC8 hBack hForward hBalance

private theorem one_six_fields (x t r q eta theta phi : Nat)
    (h : BoundaryRows x t r q eta theta phi) (hX : x=6) :
    t=14 ∧ r=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  rcases h with h | h | h | h | h | h | h <;> omega

private theorem one_four_fields (x t r q eta theta phi : Nat)
    (h : BoundaryRows x t r q eta theta phi) (hX : x=4) :
    t=9 ∧ r=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 := by
  rcases h with h | h | h | h | h | h | h <;> omega

private theorem three_base_range (v : Nat) (hLower : 4≤v) (hUpper : v≤9) :
    1≤v-3 ∧ v-3≤8 ∧ v=3+(v-3) := by omega

private theorem successor_position (i selected : Nat) (h : i<selected) :
    i+1<selected ∨ i+1=selected := by omega

private theorem seventeen_not_fifteen (v : Nat) (h : 17≤v) (g : v≤15) :
    False := by omega


private theorem zero_one_three_back_lower
    (x t r eta theta phi : Nat)
    (hx : x≤18) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10) :
    17≤x := by
  have hXLower : 9≤x := by omega
  by_cases hXNine : x=9
  · have hEtaOne : eta=1 := by omega
    have hTNine : t=9 := by simpa only [hXNine,hEtaOne] using hT
    have hThetaOne : theta=1 := by omega
    have hRZero : r=0 := by simpa only [hTNine,hThetaOne] using hR
    omega
  · have hXTen : 10≤x := by omega
    have hXLow : x%10=x-10 := by omega
    have hXBack : (x+eta)%10=x+eta-10 := by omega
    have hTLinear : t+20=2*x+eta := by
      rw [hXLow,hXBack] at hT
      omega
    have hTRange : 9≤t ∧ t≤17 := by omega
    by_cases hTNine : t=9
    · have hThetaOne : theta=1 := by omega
      have hRZero : r=0 := by simpa only [hTNine,hThetaOne] using hR
      omega
    · have hTTen : 10≤t := by omega
      have hTLow : (t+1)%10=t+1-10 := by omega
      have hTBack : (t+theta)%10=t+theta-10 := by omega
      have hRLinear : r+20=2*t+1+theta := by
        rw [hTLow,hTBack] at hR
        omega
      have hRLower : 9≤r := by omega
      omega

private theorem actual_zero_one_three_back_lower
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u) (hj : j<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=1)
    (hTL : carry (nextColumns u L) j=1)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=1) :
    17≤u j := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hTAdm : Admissible L T := next_admissible_nongrowth u L hu hU0
  have hRAdm : Admissible L R := next_admissible_nongrowth T L hTAdm hTNG
  have hEta := carry_bounded u L hu.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hUBEq := back_equation u L j hu hj
  have hTBEq := back_equation T L j hTAdm hj
  have hRBEq := back_equation R L j hRAdm hj
  rw [hUB] at hUBEq
  rw [hTB] at hTBEq
  rw [hRB] at hRBEq
  have hIndex : L-1-j=L-(j+1) := by omega
  have hTF := folded_emission_no_overflow u L j hj hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L j hj hTAdm.2.2.2.1 hTNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTL] at hRF
  exact zero_one_three_back_lower (u j) (T j) (R j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    (hu.2.2.1 j hj) hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF


private theorem zero_two_back_rows (x t r q eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 0=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    FourNextRows x t r q eta theta phi := by
  have hXEta : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hTLinear : t=2*x+eta := by rw [hXL,hXR] at hT; omega
  have hTRange : 9≤t ∧ t≤18 := by omega
  by_cases hTNine : t=9
  · have hXFour : x=4 := by omega
    have hEtaOne : eta=1 := by omega
    have hThetaOne : theta=1 := by omega
    have hRNine : r=9 := by simpa only [hTNine,hThetaOne] using hR
    have hPhiOne : phi=1 := by omega
    have hQNine : q=9 := by simpa only [hRNine,hPhiOne] using hQ
    exact Or.inl ⟨hXFour,hTNine,hRNine,hQNine,hEtaOne,hThetaOne,hPhiOne⟩
  · have hTTen : 10≤t := by omega
    have hTL : t%10=t-10 := by omega
    have hTR : (t+theta)%10=t+theta-10 := by omega
    have hRLinear : r+20=2*t+theta := by rw [hTL,hTR] at hR; omega
    have hRRange : 9≤r ∧ r≤17 := by omega
    by_cases hRNine : r=9
    · have hTFourteen : t=14 := by omega
      have hThetaOne : theta=1 := by omega
      have hXSeven : x=7 := by omega
      have hEtaZero : eta=0 := by omega
      have hPhiOne : phi=1 := by omega
      have hQNine : q=9 := by simpa only [hRNine,hPhiOne] using hQ
      exact Or.inr (Or.inl
        ⟨hXSeven,hTFourteen,hRNine,hQNine,hEtaZero,hThetaOne,hPhiOne⟩)
    · have hRTen : 10≤r := by omega
      have hRL : r%10=r-10 := by omega
      have hRR : (r+phi)%10=r+phi-10 := by omega
      have hQLinear : q+20=2*r+phi := by rw [hRL,hRR] at hQ; omega
      rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
      · have hR14 : r=14 := by omega
        have hPhi1 : phi=1 := by omega
        have hT17 : t=17 := by omega
        have hTheta0 : theta=0 := by omega
        have hX8 : x=8 := by omega
        have hEta1 : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hX8,hT17,hR14,hQ9,hEta1,hTheta0,hPhi1⟩))
      · have hR15 : r=15 := by omega
        have hPhi0 : phi=0 := by omega
        have hT17 : t=17 := by omega
        have hTheta1 : theta=1 := by omega
        have hX8 : x=8 := by omega
        have hEta1 : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX8,hT17,hR15,hQ10,hEta1,hTheta1,hPhi0⟩)))
      · have hR15 : r=15 := by omega
        have hPhi1 : phi=1 := by omega
        have hT17 : t=17 := by omega
        have hTheta1 : theta=1 := by omega
        have hX8 : x=8 := by omega
        have hEta1 : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hX8,hT17,hR15,hQ11,hEta1,hTheta1,hPhi1⟩))))
      · have hR17 : r=17 := by omega
        have hPhi0 : phi=0 := by omega
        have hT18 : t=18 := by omega
        have hTheta1 : theta=1 := by omega
        have hX9 : x=9 := by omega
        have hEta0 : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hX9,hT18,hR17,hQ14,hEta0,hTheta1,hPhi0⟩))))

private theorem four_next_bounds (x t r q eta theta phi : Nat)
    (h : FourNextRows x t r q eta theta phi) :
    4≤x ∧ x≤9 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem four_next_strict (x t r q eta theta phi : Nat)
    (h : FourNextRows x t r q eta theta phi) (hQ : q=9) :
    FourNextStrictRows x t r eta theta phi := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · omega
  · omega
  · omega

private theorem four_next_selected (x t r q eta theta phi : Nat)
    (h : FourNextRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) :
    FourNextExitRows x t r q eta theta phi := by
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem actual_zero_two_back_rows
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    FourNextRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
    carry u (i+1)=u i/10 ∧
    carry T (i+1)=T i/10 ∧ carry R (i+1)=R i/10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hUBEq := back_equation u L i hu hi
  have hTBEq := back_equation T L i hTAdm hi
  have hRBEq := back_equation R L i hRAdm hi
  rw [hUB] at hUBEq
  rw [hTB] at hTBEq
  rw [hRB] at hRBEq
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTL,Nat.add_zero] at hRF
  rw [hIndex,hRL,Nat.add_zero] at hQF
  have hRows := zero_two_back_rows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  · change (T i+carry T i)/10=T i/10
    rw [hTL,Nat.add_zero]
  · change (R i+carry R i)/10=R i/10
    rw [hRL,Nat.add_zero]
theorem physical_matched_one_no_six
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9) :
    u i≠6 := by
  intro hSix
  let j := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hjL : j<L := next_in_grown_width E L i hEL hi
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := Or.inl hNine
  obtain ⟨hRows,hOutU,hOutT,_hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hT14,_hR9,hUBJ,hTBJ,hRBJ⟩ := one_six_fields (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) hRows hSix
  have hULJ : carry u j=0 := calc
    carry u j=(u i+1)/10 := hOutU
    _=0 := by rw [hSix]
  have hTLJ : carry T j=1 := calc
    carry T j=T i/10 := hOutT
    _=1 := by rw [hT14]
  have hjE : j<E := room_from_grown_width E L j hEL
    (room_from_zero_low_one_back u L j hu hjL hU0 hULJ hUBJ)
  obtain ⟨hE,_hNextELow⟩ := matched_incoming e u E L i 1 5
    he hEL heg heu hi0 hi hPrevious hELow hSix (by decide) (by decide)
  have hPred : j-1=i := successor_pred i
  have hPreviousJ : e (j-1)=5+9*carry e (E-(j-1)) := by
    simpa only [hPred] using hE
  have hGrowth := growth_identity e E j he heg (Nat.zero_lt_succ i) hjE
  rw [heu j hjL,hPreviousJ] at hGrowth
  have hDigit : output e j≤9 := output_bounded e j
  have hBack : carry e (E-j)≤1 :=
    carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
  have hUpper : u j≤15 := matched_growth_upper (u j) (output e j)
    (carry e (E-(j-1))) (carry e (E-j)) 5 hDigit hBack hGrowth
  have hLower : 17≤u j := actual_zero_one_three_back_lower u L j hu hjL
    hU0 hT0 hULJ hUBJ hTLJ hTBJ hRBJ
  exact seventeen_not_fifteen (u j) hLower hUpper

theorem physical_matched_one_four_following
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hFour : u i=4)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
    FourFollowing e u E L i := by
  let j := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hjL : j<L := next_in_grown_width E L i hEL hi
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := Or.inl hNine
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hT9,hR9,hUBJ,hTBJ,hRBJ⟩ := one_four_fields (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) hRows hFour
  have hULJ : carry u j=0 := calc
    carry u j=(u i+1)/10 := hOutU
    _=0 := by rw [hFour]
  have hTLJ : carry T j=0 := calc
    carry T j=T i/10 := hOutT
    _=0 := by rw [hT9]
  have hRLJ : carry R j=0 := calc
    carry R j=R i/10 := hOutR
    _=0 := by rw [hR9]
  have hTAdm : Admissible L T := next_admissible_nongrowth u L hu hU0
  have hjE : j<E := room_from_grown_width E L j hEL
    (room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ)
  obtain ⟨hE,hMatchedLow⟩ := matched_incoming e u E L i 1 3
    he hEL heg heu hi0 hi hPrevious hELow hFour (by decide) (by decide)
  obtain ⟨hNextRows,hNextU,hNextT,hNextR⟩ := actual_zero_two_back_rows u L j hu hjL
    hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hNextCover
  obtain ⟨hLower,hUpper⟩ := four_next_bounds (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hNextRows
  obtain ⟨hC1,hC8,hSum⟩ := three_base_range (u j) hLower hUpper
  have hPred : j-1=i := successor_pred i
  have hPreviousJ : e (j-1)=3+9*carry e (E-(j-1)) := by
    simpa only [hPred] using hE
  have hLowJ : carry e j=carry e (E-(j-1)) := by
    simpa only [hPred] using hMatchedLow
  obtain ⟨hNextE,hNextELow⟩ := matched_incoming e u E L j 3 (u j-3)
    he hEL heg heu (Nat.zero_lt_succ i) hjE hPreviousJ hLowJ hSum hC1 hC8
  exact ⟨hE,hMatchedLow,hjE,hNextRows,hNextE,hNextELow,hNextU,hNextT,hNextR⟩

theorem selected_matched_one_four_following
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<L)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))))) := by
  let j := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hNine : Q i=9 := hPrefix i (Nat.le_refl i) hBefore
  have hPosition : j<selected ∨ j=selected := successor_position i selected hBefore
  have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := by
    rcases hPosition with hStrict | hEqual
    · exact Or.inl (hPrefix j (Nat.le_succ i) hStrict)
    · exact Or.inr (by simpa only [hEqual] using hExit)
  have hFollowing := physical_matched_one_four_following e u E L i
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hNine hFour hCover
  have hRows : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) :=
    hFollowing.2.2.2.1
  refine ⟨⟨hBefore,hSelectedRoom,hPrefix,hExit⟩,hFollowing,?_⟩
  rcases hPosition with hStrict | hEqual
  · have hQ : Q j=9 := hPrefix j (Nat.le_succ i) hStrict
    exact Or.inl ⟨hStrict,hQ,four_next_strict (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQ⟩
  · have hQ : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      simpa only [hEqual] using hExit
    exact Or.inr ⟨hEqual,four_next_selected (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQ⟩

end P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
