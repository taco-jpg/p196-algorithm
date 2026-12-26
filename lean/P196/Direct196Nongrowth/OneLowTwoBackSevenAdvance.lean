import P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine

/-! SAME strict-U7 successor with complete selected-equality alternatives.
The strict following-U5 arm is excluded using actual E1/10 and Q cover. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SevenNextRows (x y z q eta theta phi : Nat) : Prop :=
  (x=5 ∧ y=11 ∧ z=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=5 ∧ y=11 ∧ z=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=6 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=1)

def SevenExitRows (x y z q eta theta phi : Nat) : Prop :=
  (x=5 ∧ y=11 ∧ z=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=6 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=1)

def SevenAdvanceProfile (e u : Nat → Nat) (E L j : Nat) : Prop :=
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ k<E ∧
  e j=4+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  carry u k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry u (L-k)=0 ∧ carry T (L-k)=1 ∧ carry R (L-k)=0 ∧
  SevenNextRows (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) ∧
  e k=(u k-4)+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  carry u (k+1)=u k/10 ∧ carry T (k+1)=(T k+1)/10 ∧
  carry R (k+1)=(R k+1)/10

def SevenSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  ThreeFourNineSelectedProgress e u E L start i selected ∧
  (i+2<selected → u (i+2)=7 →
    let j := i+2
    let k := j+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    SevenAdvanceProfile e u E L j ∧ k≤selected ∧ selected-k<selected-j ∧
    ((k<selected ∧ u k=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧
        carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧
        carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=1 ∧
        e k=3+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)) ∨
     (k=selected ∧ SevenExitRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))))))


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

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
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

private theorem one_growth_upper
    (value digit alpha beta : Nat) (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(1+9*alpha)+beta) : value≤11 := by omega

private theorem seven_scalar
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    SevenNextRows x y z q eta theta phi := by
  have hXRange : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hYRange : 9≤y ∧ y≤18 := by omega
  by_cases hYNine : y=9
  · have hT1 : theta=1 := by omega
    have hZ0 : z=0 := by simpa only [hYNine,hT1] using hZ
    have hPMod : phi%10=phi := Nat.mod_eq_of_lt (by omega)
    have hQLinear : q=1+phi := by
      simpa only [hZ0,Nat.zero_add,hPMod] using hQ
    have hQSmall : q≤2 := by
      omega
    rcases hCover with h | h | h | h <;> omega
  · have hYTen : 10≤y := by omega
    have hYL : (y+1)%10=y+1-10 := by omega
    have hYR : (y+theta)%10=y+theta-10 := by omega
    have hZLinear : z+20=2*y+1+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ9 : q=9 := by simpa only [hZNine,hP0] using hQ
      have hY14 : y=14 := by omega
      have hT0 : theta=0 := by omega
      have hX7 : x=7 := by omega
      have hE0 : eta=0 := by omega
      exact Or.inr (Or.inl ⟨hX7,hY14,hZNine,hQ9,hE0,hT0,hP0⟩)
    · have hZ8 : z≤8 := by omega
      have hZL : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hZR : (z+phi)%10=z+phi := Nat.mod_eq_of_lt (by omega)
      have hQLinear : q=2*z+1+phi := by rw [hZL,hZR] at hQ; omega
      rcases hCover with h9 | h10 | h11 | h14
      · have hz : z=4 := by omega
        have hp : phi=0 := by omega
        have hy : y=11 := by omega
        have ht : theta=1 := by omega
        have hx : x=5 := by omega
        have he : eta=1 := by omega
        exact Or.inl ⟨hx,hy,hz,h9,he,ht,hp⟩
      · have hz : z=4 := by omega
        have hp : phi=1 := by omega
        have hy : y=11 := by omega
        have ht : theta=1 := by omega
        have hx : x=5 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h10,he,ht,hp⟩))
      · have hz : z=5 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h11,he,ht,hp⟩)))
      · have hz : z=6 := by omega
        have hp : phi=1 := by omega
        have hy : y=12 := by omega
        have ht : theta=1 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hy,hz,h14,he,ht,hp⟩)))

private theorem seven_range (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) : 5≤x ∧ x≤7 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_strict (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hQ : q=9) : x=5 ∨ x=7 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_selected (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : SevenExitRows x y z q eta theta phi := by
  rcases h with h | h | h | h | h
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem seven_five_fields (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hX : x=5) (hQ : q=9) :
    y=11 ∧ z=4 ∧ eta=1 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_seven_fields (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hX : x=7) :
    y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  rcases h with h | h | h | h | h <;> omega

private theorem three_seven_fields (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hX : x=7) :
    y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem seven_offset (x : Nat) (hLower : 5≤x) (hUpper : x≤7) :
    1≤x-4 ∧ x-4≤8 ∧ x=4+(x-4) := by omega

private theorem room_from_first_and_lower
    (u : Nat → Nat) (E L k : Nat) (hu : Admissible L u)
    (hEL : L=E+1) (hk : k≤E) (hkL : k<L)
    (hFirst : u 0=1) (hLower : 5≤u k) : k<E := by
  by_cases hEnd : k=E
  · have hIndex : L-1-k=0 := by omega
    have hReflection := hu.2.2.2.1 k hkL
    rw [hIndex,hFirst] at hReflection
    omega
  · omega

private theorem small_not_cover (q : Nat) (hSmall : q≤1)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : False := by
  rcases hCover with h | h | h | h <;> omega


theorem actual_low_zero_one_one_back_zero_one_zero
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    SevenNextRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
    carry u (i+1)=u i/10 ∧
    carry T (i+1)=(T i+1)/10 ∧ carry R (i+1)=(R i+1)/10 := by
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
  rw [hIndex,hTL] at hRF
  rw [hIndex,hRL] at hQF
  have hRows := seven_scalar (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  · change (T i+carry T i)/10=(T i+1)/10
    rw [hTL]
  · change (R i+carry R i)/10=(R i+1)/10
    rw [hRL]


private theorem upper_eleven_back_one_pair
    (x y eta theta : Nat)
    (hUpper : x≤11) (hEta : eta≤1) (hTheta : theta≤1)
    (hXB : 1=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10) :
    x=9 ∧ y=9 ∧ eta=1 ∧ theta=1 := by
  have hXNine : x=9 := by
    by_cases hNine : x=9
    · exact hNine
    · have hTen : 10≤x := by omega
      have hUpper12 : x+eta≤12 := by omega
      have hLeft : x%10=x-10 := by omega
      have hRight : (x+eta)%10=x+eta-10 := by omega
      have hYLe : y≤3 := by
        rw [hLeft,hRight] at hY
        omega
      omega
  have hEtaOne : eta=1 := by omega
  have hYNine : y=9 := by
    rw [hXNine,hEtaOne] at hY
    omega
  have hThetaOne : theta=1 := by omega
  exact ⟨hXNine,hYNine,hEtaOne,hThetaOne⟩

private theorem upper_eleven_small_scalar
    (x y z q eta theta phi : Nat)
    (hUpper : x≤11) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+0)%10+(z+phi)%10) :
    x=9 ∧ y=9 ∧ z=0 ∧ q≤1 := by
  obtain ⟨hXNine,hYNine,_,hThetaOne⟩ :=
    upper_eleven_back_one_pair x y eta theta hUpper hEta hTheta hXB hYB hY
  have hZZero : z=0 := by
    simpa only [hYNine,hThetaOne] using hZ
  have hPhiMod : phi%10=phi :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hPhi (by decide : (1:Nat)<10))
  have hQEqual : q=phi := by
    simpa only [hZZero,Nat.zero_add,Nat.zero_mod,hPhiMod] using hQ
  have hQSmall : q≤1 := by
    rw [hQEqual]
    exact hPhi
  exact ⟨hXNine,hYNine,hZZero,hQSmall⟩


theorem actual_low_zero_one_zero_back_one_one_small
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 1)
    (hTBack : carry (nextColumns u L) (L-i) = 1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hUpper : u i ≤ 11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=0 ∧ Q i≤1 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTL : carry T i = 1 := hTLow
  have hTB : carry T (L-i) = 1 := hTBack
  have hRL : carry R i = 0 := hRLow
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
  have hEta : eta ≤ 1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  change 1 = (u i+eta)/10 at hUB
  change 1 = (T i+theta)/10 at hTBq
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
  rw [hRL] at hQF
  exact upper_eleven_small_scalar (u i) (T i) (R i) (Q i)
    eta theta phi hUpper hEta hTheta hPhi hUB hTBq hTF hRF hQF


private theorem one_ten_zero_one_zero_q_small
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hNextL : k+1<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hECurrent : e k=1+9*carry e (E-k)) :
    nextColumns (nextColumns (nextColumns u L) L) L (k+1)≤1 := by
  let ell := k+1
  have hRoom := room_from_zero_low_one_back u L ell hu hNextL hU0 hUL hUB
  have hEllE : ell<E := by omega
  have hPred : ell-1=k := Nat.add_sub_cancel k 1
  have hGrowth := growth_identity e E ell he heg (Nat.zero_lt_succ k) hEllE
  rw [heu ell hNextL,hPred,hECurrent] at hGrowth
  have hBeta := carry_bounded e E he.2.2.1 (E-ell) (Nat.sub_le _ _)
  have hUpper := one_growth_upper (u ell) (output e ell)
    (carry e (E-k)) (carry e (E-ell)) (output_bounded e ell) hBeta hGrowth
  have hSmall := actual_low_zero_one_zero_back_one_one_small u L ell hu hNextL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hUpper
  exact hSmall.2.2.2


theorem physical_seven_advance
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hj : j<E) (hFirst : u 0=1)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=0)
    (hTL : carry (nextColumns u L) j=0)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) j=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hECurrent : e j=4+9*carry e (E-j))
    (hEMatched : carry e (j+1)=carry e (E-j))
    (hSeven : u j=7)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14) :
    SevenAdvanceProfile e u E L j := by
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hjL : j<L := by omega
  have hkLe : k≤E := Nat.succ_le_of_lt hj
  have hkL : k<L := by omega
  have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := Or.inl hNine
  obtain ⟨hOldRows,hOutU,hOutT,hOutR⟩ :=
    actual_low_zero_zero_one_back_zero_one_zero u L j hu hjL
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hT14,hR9,_hQ9,hUBK,hTBK,hRBK⟩ :=
    three_seven_fields (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hOldRows hSeven
  have hULK : carry u k=0 := by
    have hAtU : carry u k=u j/10 := hOutU
    simpa only [hSeven] using hAtU
  have hTLK : carry T k=1 := by
    have hAtT : carry T k=T j/10 := hOutT
    simpa only [hT14] using hAtT
  have hRLK : carry R k=1 := by
    have hAtR : carry R k=(R j+1)/10 := hOutR
    simpa only [hR9] using hAtR
  obtain ⟨hRows,hNextU,hNextT,hNextR⟩ :=
    actual_low_zero_one_one_back_zero_one_zero u L k hu hkL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hNextCover
  have hRange := seven_range (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows
  have hkE := room_from_first_and_lower u E L k hu hEL hkLe hkL hFirst hRange.1
  obtain ⟨hC1,hC8,hSum⟩ := seven_offset (u k) hRange.1 hRange.2
  have hPred : k-1=j := Nat.add_sub_cancel j 1
  have hPrevious : e (k-1)=4+9*carry e (E-(k-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e k=carry e (E-(k-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E k=4+(u k-4) := (heu k hkL).trans hSum
  have hNextE := matched_e_step e E k 4 (u k-4) he (Nat.zero_lt_succ j) hkE heg
    hC1 hC8 hPrevious hLow hNext
  exact ⟨hSeven,hT14,hR9,hNine,hkE,hECurrent,hEMatched,hULK,hTLK,hRLK,
    hUBK,hTBK,hRBK,hRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR⟩


theorem selected_eight_three_seven_advance


    (e u : Nat → Nat) (E L start i selected : Nat)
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
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    SevenSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_four_nine e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hjBefore hSeven
  let j := i+2
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSevenAt : u j=7 := hSeven
  have hpBefore : i+1<selected := by omega
  have hAdvance := (hParent.1.2 hpBefore).1
  rcases hAdvance with ⟨_,_,_,_,hjE,_,_,hULJ,hTLJ,hRLJ,hUBJ,hTBJ,hRBJ,_,hEJ,hEMatch,_,_,_⟩
  have hEFour : e j=4+9*carry e (E-j) := by
    have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ
    simpa only [hSevenAt] using hAtE
  have hjStart : start≤j := by omega
  have hkStart : start≤k := Nat.le_trans hjStart (Nat.le_succ j)
  have hkLe : k≤selected := Nat.succ_le_of_lt hjBefore
  have hNineJ : Q j=9 := hPrefix j hjStart hjBefore
  have hCoverK : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
    by_cases hEqual : k=selected
    · exact Or.inr (by simpa only [hEqual] using hExit)
    · exact Or.inl (hPrefix k hkStart (by omega))
  have hSevenStep := physical_seven_advance e u E L j he hu hEL heg heu hjE hFirst
    hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hEFour hEMatch hSevenAt hNineJ hCoverK
  have hFull := hSevenStep
  rcases hSevenStep with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows,hEK,hEKMatched,hOutU,hOutT,hOutR⟩
  have hRank : selected-k<selected-j := by omega
  refine ⟨hFull,hkLe,hRank,?_⟩
  by_cases hEqual : k=selected
  · have hAt : Q k=10 ∨ Q k=11 ∨ Q k=14 := by simpa only [hEqual] using hExit
    exact Or.inr ⟨hEqual,seven_selected (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hAt⟩
  · have hkBefore : k<selected := by omega
    have hAt : Q k=9 := hPrefix k hkStart hkBefore
    have hStrict := seven_strict (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hAt
    rcases hStrict with hFive | hSevenK
    · obtain ⟨hT11,hR4,hUBNext,hTBNext,_hRBNext⟩ :=
        seven_five_fields (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hFive hAt
      have hULNext : carry u (k+1)=0 := by
        have hAtU : carry u (k+1)=u k/10 := hOutU
        simpa only [hFive] using hAtU
      have hTLNext : carry T (k+1)=1 := by
        have hAtT : carry T (k+1)=(T k+1)/10 := hOutT
        simpa only [hT11] using hAtT
      have hRLNext : carry R (k+1)=0 := by
        have hAtR : carry R (k+1)=(R k+1)/10 := hOutR
        simpa only [hR4] using hAtR
      have hEOne : e k=1+9*carry e (E-k) := by
        have hAtE : e k=(u k-4)+9*carry e (E-k) := hEK
        simpa only [hFive] using hAtE
      have hNextLe : k+1≤selected := Nat.succ_le_of_lt hkBefore
      have hNextL : k+1<L := Nat.lt_of_le_of_lt hNextLe hSelectedL
      have hNextStart : start≤k+1 := Nat.le_trans hkStart (Nat.le_succ k)
      have hNextCover : Q (k+1)=9 ∨ Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14 := by
        by_cases hNextEqual : k+1=selected
        · exact Or.inr (by simpa only [hNextEqual] using hExit)
        · exact Or.inl (hPrefix (k+1) hNextStart (by omega))
      have hSmall := one_ten_zero_one_zero_q_small e u E L k he hu hEL heg heu hNextL
        hU0 hT0 hR0 hULNext hUBNext hTLNext hTBNext hRLNext hEOne
      exact False.elim (small_not_cover (Q (k+1)) hSmall hNextCover)
    · obtain ⟨hT14,hR9,hQ9,hUBNext,hTBNext,hRBNext⟩ :=
        seven_seven_fields (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hSevenK
      have hULNext : carry u (k+1)=0 := by
        have hAtU : carry u (k+1)=u k/10 := hOutU
        simpa only [hSevenK] using hAtU
      have hTLNext : carry T (k+1)=1 := by
        have hAtT : carry T (k+1)=(T k+1)/10 := hOutT
        simpa only [hT14] using hAtT
      have hRLNext : carry R (k+1)=1 := by
        have hAtR : carry R (k+1)=(R k+1)/10 := hOutR
        simpa only [hR9] using hAtR
      have hEThree : e k=3+9*carry e (E-k) := by
        have hAtE : e k=(u k-4)+9*carry e (E-k) := hEK
        simpa only [hSevenK] using hAtE
      exact Or.inl ⟨hkBefore,hSevenK,hT14,hR9,hQ9,hUBNext,hTBNext,hRBNext,
        hULNext,hTLNext,hRLNext,hEThree,hEKMatched⟩



end P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
