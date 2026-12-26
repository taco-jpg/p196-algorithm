import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen

def OneOneOneValues (x t r q eta theta phi : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=10 ∧ t=1 ∧ r=4 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=10 ∧ t=2 ∧ r=6 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=11 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0)

def OneOneOneRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=10 ∧ t=1 ∧ r=4 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=10 ∧ t=2 ∧ r=6 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=11 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1)

def OneOneOneStrictRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=11 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=1 ∧ rl=1)

def OneOneOneExitRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=10 ∧ t=2 ∧ r=6 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0)

def OneOneOneIncomingCases (e u : Nat → Nat) (E i : Nat) : Prop :=
  let beta := carry e (E-i)
  let ell := carry e (i+1)
  (u i=10 ∧ e i=4+9*beta ∧ ell=beta ∧
    ((e i=4 ∧ beta=0 ∧ ell=0) ∨ (e i=13 ∧ beta=1 ∧ ell=1))) ∨
  (u i=11 ∧ e i=5+9*beta ∧ ell=beta ∧
    ((e i=5 ∧ beta=0 ∧ ell=0) ∨ (e i=14 ∧ beta=1 ∧ ell=1))) ∨
  (u i=14 ∧ e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0) ∨ (e i=17 ∧ beta=1 ∧ ell=1)))

def OneOneOneIncomingProfile (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OneOneOneRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) ∧
  OneOneOneIncomingCases e u E i

def OneOneOneNineReturn (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<E ∧ u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
  carry u i=1 ∧ carry u (L-i)=0 ∧
  carry T i=1 ∧ carry T (L-i)=0 ∧
  carry R i=1 ∧ carry R (L-i)=0 ∧
  carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧
  carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1 ∧
  e i=1+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
  ((e i=1 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
    (e i=10 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1))

def EightSeventeenFourteenSeed (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  i+1<E ∧ i+2<E ∧ u i=14 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
  carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧
  carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1 ∧
  e i=6+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
  ((e i=6 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
    (e i=15 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1))

def EightSeventeenFourteenFollowingProfile (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  EightSeventeenFourteenSeed e u E L i ∧
  ((Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) →
    OneOneOneIncomingProfile e u E L (i+1) ∧
    (u (i+1)=14 → OneOneOneNineReturn e u E L (i+2)))

def OneOneOneSelectedPosition (u : Nat → Nat) (L i selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<selected ∧
  ((i+1<selected ∧
    OneOneOneStrictRows (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
      (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
      (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1))) ∨
   (i+1=selected ∧
    OneOneOneExitRows (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
      (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
      (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1)))) ∧
  (u (i+1)=14 → i+2<selected)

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

private theorem matched_aliases (x back low base : Nat)
    (hBack : back≤1) (hValue : x=base+9*back) (hLow : low=back) :
    (x=base ∧ back=0 ∧ low=0) ∨
    (x=base+9 ∧ back=1 ∧ low=1) := by
  by_cases hZero : back=0
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · have hOne : back=1 := by omega
    exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem growth_lower_seven (x out previous oldBack nextBack : Nat)
    (hPair : (previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1))
    (hGrowth : x+10*oldBack=out+previous+nextBack) : 7≤x := by
  rcases hPair with ⟨hPrevious,hOldBack⟩ | ⟨hPrevious,hOldBack⟩ <;> omega

private theorem lower_eight_from_seven (x y eta theta : Nat)
    (hLower : 7≤x) (hEta : eta≤1) (hTheta : theta≤1)
    (hBack : 0=(y+theta)/10)
    (hT : y=(x+1)%10+(x+eta)%10) : 8≤x := by
  by_cases hEight : 8≤x
  · exact hEight
  · have hSeven : x=7 := by omega
    have hMod : (7+eta)%10=7+eta := Nat.mod_eq_of_lt (by omega)
    rw [hSeven] at hT
    change y=8+(7+eta)%10 at hT
    rw [hMod] at hT
    have hDiv : (y+theta)/10=1 := by omega
    exact False.elim ((by decide : (0 : Nat)≠1) (hBack.trans hDiv))

private theorem actual_three_equations
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    carry u (L-i)=(u i+eta)/10 ∧
    carry T (L-i)=(T i+theta)/10 ∧
    carry R (L-i)=(R i+phi)/10 ∧
    T i=(u i+carry u i)%10+(u i+eta)%10 ∧
    R i=(T i+carry T i)%10+(T i+theta)%10 ∧
    Q i=(R i+carry R i)%10+(R i+phi)%10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTB := back_equation T L i hTAdm hi
  have hRB := back_equation R L i hRAdm hi
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex] at hTF hRF hQF
  exact ⟨hEta,hTheta,hPhi,hUB,hTB,hRB,hTF,hRF,hQF⟩

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

private theorem lower_eight_first_three (x y z eta theta : Nat)
    (hLower : 8≤x) (hEta : eta≤1)
    (hXBack : 0=(x+eta)/10) (hYBack : 0=(y+theta)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10) :
    x=9 ∧ y=9 ∧ z=9 ∧ eta=0 ∧ theta=0 := by
  have hXUpper := zero_cut_upper x eta hXBack
  have hYUpper := zero_cut_upper y theta hYBack
  have hXNine : x=9 := by
    by_cases hNine : x=9
    · exact hNine
    · have hEight : x=8 := by omega
      have hYEquation := hY
      rw [hEight] at hYEquation
      change y=9+(8+eta)%10 at hYEquation
      have hMod : (8+eta)%10=8+eta := Nat.mod_eq_of_lt (by omega)
      rw [hMod] at hYEquation
      omega
  have hXCut := hXBack
  rw [hXNine] at hXCut
  have hEtaZero := zero_cut_nine_bit eta hXCut
  have hYNine : y=9 := by
    rw [hXNine,hEtaZero] at hY
    exact hY
  have hYCut := hYBack
  rw [hYNine] at hYCut
  have hThetaZero := zero_cut_nine_bit theta hYCut
  have hZNine : z=9 := by
    rw [hYNine,hThetaZero] at hZ
    exact hZ
  exact ⟨hXNine,hYNine,hZNine,hEtaZero,hThetaZero⟩

private theorem one_low_zero_back_tail
    (r q phi : Nat) (hPhi : phi≤1)
    (hBack : 0=(r+phi)/10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    (r=4 ∧ q=9 ∧ phi=0) ∨
    (r=4 ∧ q=10 ∧ phi=1) ∨
    (r=5 ∧ q=11 ∧ phi=0) ∨
    (r=6 ∧ q=14 ∧ phi=1) ∨
    (r=9 ∧ q=9 ∧ phi=0) := by
  have hRUpper : r≤9 := zero_cut_upper r phi hBack
  by_cases hNine : r=9
  · have hPhiZero : phi=0 :=
      zero_cut_nine_bit phi (by simpa only [hNine] using hBack)
    have hQNine : q=9 := by
      simpa only [hNine,hPhiZero] using hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hNine,hQNine,hPhiZero⟩)))
  · have hEight : r≤8 := by omega
    have hLowMod : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
    have hBackMod : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
    rw [hLowMod,hBackMod] at hQ
    rcases hCover with hNine | hTen | hEleven | hFourteen
    · exact Or.inl ⟨by omega,hNine,by omega⟩
    · exact Or.inr (Or.inl ⟨by omega,hTen,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,hEleven,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hFourteen,by omega⟩)))

private theorem one_one_one_values
    (x t r q eta theta phi : Nat)
    (hX : x≤18) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OneOneOneValues x t r q eta theta phi := by
  have hTail := one_low_zero_back_tail r q phi hPhi hRB hQ hCover
  have hRLower : 4≤r := by
    rcases hTail with h | h | h | h | h <;> omega
  have hTUpper : t≤9 := zero_cut_upper t theta hTB
  have hTPositive : 1≤t := by
    by_cases hZero : t=0
    · have hThetaMod : theta%10=theta := Nat.mod_eq_of_lt (by omega)
      have hSmallR : r=1+theta := by
        simpa only [hZero,Nat.zero_add,hThetaMod] using hR
      omega
    · omega
  have hXTen : 10≤x := by
    by_cases hNine : x=9
    · have hEtaOne : eta=1 := by omega
      rw [hNine,hEtaOne] at hT
      change t=0 at hT
      omega
    · omega
  have hLowDiv : (x+1)/10=1 := by omega
  have hBackDiv : (x+eta)/10=1 := hUB.symm
  have hLowRemainder := Nat.mod_add_div (x+1) 10
  have hBackRemainder := Nat.mod_add_div (x+eta) 10
  rw [hLowDiv] at hLowRemainder
  rw [hBackDiv] at hBackRemainder
  have hTBalance : t+20=2*x+1+eta := by omega
  by_cases hTNine : t=9
  · have hThetaZero : theta=0 :=
      zero_cut_nine_bit theta (by simpa only [hTNine] using hTB)
    have hRNine : r=9 := by
      simpa only [hTNine,hThetaZero] using hR
    have hPhiZero : phi=0 :=
      zero_cut_nine_bit phi (by simpa only [hRNine] using hRB)
    have hQNine : q=9 := by
      simpa only [hRNine,hPhiZero] using hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega,hTNine,hRNine,hQNine,by omega,hThetaZero,hPhiZero⟩))))
  · have hTEight : t≤8 := by omega
    have hLowMod : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    have hBackMod : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
    rw [hLowMod,hBackMod] at hR
    rcases hTail with hNine | hTen | hEleven | hFourteen | hRNine
    · exact Or.inl ⟨by omega,by omega,hNine.1,hNine.2.1,
        by omega,by omega,hNine.2.2⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hTen.1,hTen.2.1,
        by omega,by omega,hTen.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hEleven.1,hEleven.2.1,
        by omega,by omega,hEleven.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega,by omega,hFourteen.1,hFourteen.2.1,
        by omega,by omega,hFourteen.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega,by omega,hRNine.1,hRNine.2.1,
        by omega,by omega,hRNine.2.2⟩))))

private theorem complete_one_one_one_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hValues : OneOneOneValues x t r q eta theta phi)
    (hUL : ul=(x+1)/10) (hTL : tl=(t+1)/10) (hRL : rl=(r+1)/10) :
    OneOneOneRows x t r q eta theta phi ul tl rl := by
  rcases hValues with hNine | hTen | hEleven | hFourteen | hMiddleNine | hLargeNine
  · rcases hNine with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩
  · rcases hTen with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩)
  · rcases hEleven with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩))
  · rcases hFourteen with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩)))
  · rcases hMiddleNine with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩))))
  · rcases hLargeNine with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩)))))

private theorem zero_one_one_fourteen_seed
    (t r q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1)
    (hTB : 0=(t+theta)/10) (hRB : 0=(r+phi)/10)
    (hT : t=14%10+(14+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0 := by
  have hDiv : (14+eta)/10=1 := by omega
  have hRemainder := Nat.mod_add_div (14+eta) 10
  rw [hDiv] at hRemainder
  change t=4+(14+eta)%10 at hT
  have hTValue : t=8+eta := by omega
  have hTNine : t=9 := by
    by_cases hOne : eta=1
    · omega
    · have hEtaZero : eta=0 := by omega
      have hTEight : t=8 := by omega
      have hMod : (8+theta)%10=8+theta := Nat.mod_eq_of_lt (by omega)
      have hRValue : r=9+(8+theta) := by
        simpa only [hTEight,hMod] using hR
      have hRUpper : r≤9 := zero_cut_upper r phi hRB
      omega
  have hEtaOne : eta=1 := by omega
  have hThetaZero : theta=0 :=
    zero_cut_nine_bit theta (by simpa only [hTNine] using hTB)
  have hRNine : r=9 := by
    simpa only [hTNine,hThetaZero] using hR
  have hPhiZero : phi=0 :=
    zero_cut_nine_bit phi (by simpa only [hRNine] using hRB)
  have hQNine : q=9 := by
    simpa only [hRNine,hPhiZero] using hQ
  exact ⟨hTNine,hRNine,hQNine,hEtaOne,hThetaZero,hPhiZero⟩

private theorem next_room_from_t_zero
    (T : Nat → Nat) (E L j : Nat)
    (hEL : L=E+1) (hj : j<E)
    (hTB : carry T (L-j)=0) (hTTwo : carry T 2=1) :
    j+1<E := by
  by_cases hRoom : j+1<E
  · exact hRoom
  · have hBoundary : L-j=2 := by omega
    rw [hBoundary,hTTwo] at hTB
    exact False.elim ((by decide : (1 : Nat)≠0) hTB)

private theorem one_one_one_fourteen_projection
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : OneOneOneRows x t r q eta theta phi ul tl rl)
    (hFourteen : x=14) :
    t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧
    ul=1 ∧ tl=1 ∧ rl=1 := by
  rcases hRows with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h.2

private theorem one_one_one_u_cases
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : OneOneOneRows x t r q eta theta phi ul tl rl) :
    x=10 ∨ x=11 ∨ x=14 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem one_one_one_fourteen_incoming
    (e u : Nat → Nat) (E i : Nat)
    (hIncoming : OneOneOneIncomingCases e u E i)
    (hFourteen : u i=14) :
    e i=8+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    ((e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1)) := by
  rcases hIncoming with h | h | h
  · omega
  · omega
  · exact h.2

private theorem actual_one_one_one_zero_backs_lower_eight
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hLower : 8≤u i) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧
    carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  obtain ⟨hEta,_hTheta,_hPhi,hUBEq,hTBEq,hRBEq,hTF,hRF,hQF⟩ :=
    actual_three_equations u L i hu hi hU0 hT0 hR0
  change carry u (L-i)=(u i+eta)/10 at hUBEq
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=0 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL] at hTF
  rw [hTLow] at hRF
  rw [hRLow] at hQF
  obtain ⟨hUNine,hTNine,hRNine,hEtaZero,hThetaZero⟩ :=
    lower_eight_first_three (u i) (T i) (R i) eta theta
      hLower hEta hUBEq hTBEq hTF hRF
  have hPhiZero : phi=0 :=
    zero_cut_nine_bit phi (by simpa only [hRNine] using hRBEq)
  have hQNine : Q i=9 := by
    simpa only [hRNine,hPhiZero] using hQF
  have hUNext : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hUNine,hUL]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTNine,hTLow]
  have hRNext : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hRNine,hRLow]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaZero,hThetaZero,hPhiZero,
    hUNext,hTNext,hRNext⟩

private theorem physical_eight_seventeen_one_one_one_nine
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
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0) :
    OneOneOneNineReturn e u E L i := by
  let T := nextColumns u L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  have hiL : i<L := by omega
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hPreviousPair :
      (e (i-1)=8 ∧ carry e (E-(i-1))=0) ∨
      (e (i-1)=17 ∧ carry e (E-(i-1))=1) := by
    by_cases hZero : carry e (E-(i-1))=0
    · exact Or.inl ⟨by omega,hZero⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have hGrowth := growth_identity e E i he heg hi0 hiE
  rw [heu i hiL] at hGrowth
  have hSeven : 7≤u i :=
    growth_lower_seven (u i) (output e i) (e (i-1))
      (carry e (E-(i-1))) (carry e (E-i)) hPreviousPair hGrowth
  obtain ⟨hEta,hTheta,_hPhi,_hUBEq,hTBEq,_hRBEq,hTF,_hRF,_hQF⟩ :=
    actual_three_equations u L i hu hiL hU0 hT0 hR0
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  have hTBack : carry T (L-i)=0 := hTB
  rw [hTBack] at hTBEq
  rw [hUL] at hTF
  have hEight : 8≤u i :=
    lower_eight_from_seven (u i) (T i) eta theta
      hSeven hEta hTheta hTBEq hTF
  have hAll := actual_one_one_one_zero_backs_lower_eight
    u L i hu hiL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hEight
  have hOutput : nextColumns e E i=8+1 := by
    rw [heu i hiL,hAll.1]
  have hE := matched_e_step e E i 8 1 he hi0 hiE heg
    (by decide) (by decide) hPrevious hELow hOutput
  have hBeta : carry e (E-i)≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hAliases := matched_aliases (e i) (carry e (E-i)) (carry e (i+1))
    1 hBeta hE.1 hE.2
  exact ⟨hiE,hAll.1,hAll.2.1,hAll.2.2.1,hAll.2.2.2.1,
    hUL,hUB,hTL,hTB,hRL,hRB,
    hAll.2.2.2.2.1,hAll.2.2.2.2.2.1,hAll.2.2.2.2.2.2.1,
    hAll.2.2.2.2.2.2.2.1,hAll.2.2.2.2.2.2.2.2.1,hAll.2.2.2.2.2.2.2.2.2,
    hE.1,hE.2,hAliases⟩

private theorem one_one_one_strict_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : OneOneOneRows x t r q eta theta phi ul tl rl)
    (hNine : q=9) :
    OneOneOneStrictRows x t r q eta theta phi ul tl rl := by
  rcases hRows with h | h | h | h | h | h
  · exact Or.inl h
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem one_one_one_exit_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : OneOneOneRows x t r q eta theta phi ul tl rl)
    (hNotNine : q≠9) :
    OneOneOneExitRows x t r q eta theta phi ul tl rl := by
  rcases hRows with h | h | h | h | h | h
  · exact False.elim (hNotNine h.2.2.2.1)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hNotNine h.2.2.2.1)
  · exact False.elim (hNotNine h.2.2.2.1)

private theorem selected_after_nine
    (q : Nat → Nat) (i selected : Nat)
    (hOrder : i≤selected) (hNine : q i=9)
    (hExit : q selected=10 ∨ q selected=11 ∨ q selected=14) :
    i<selected := by
  by_cases hEqual : i=selected
  · rw [hEqual] at hNine
    rcases hExit with h | h | h <;> omega
  · omega

theorem actual_one_one_one_back_one_zero_zero_rows
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    OneOneOneRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  obtain ⟨hEta,hTheta,hPhi,hUBEq,hTBEq,hRBEq,hTF,hRF,hQF⟩ :=
    actual_three_equations u L i hu hi hU0 hT0 hR0
  change carry u (L-i)=(u i+eta)/10 at hUBEq
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=0 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL] at hTF
  rw [hTLow] at hRF
  rw [hRLow] at hQF
  have hValues := one_one_one_values (u i) (T i) (R i) (Q i)
    eta theta phi (hu.2.2.1 i hi) hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  have hUNext : carry u (i+1)=(u i+1)/10 := by
    change (u i+carry u i)/10=(u i+1)/10
    rw [hUL]
  have hTNext : carry T (i+1)=(T i+1)/10 := by
    change (T i+carry T i)/10=(T i+1)/10
    rw [hTLow]
  have hRNext : carry R (i+1)=(R i+1)/10 := by
    change (R i+carry R i)/10=(R i+1)/10
    rw [hRLow]
  exact complete_one_one_one_rows (u i) (T i) (R i) (Q i)
    eta theta phi (carry u (i+1)) (carry T (i+1)) (carry R (i+1))
    hValues hUNext hTNext hRNext

theorem physical_eight_seventeen_fourteen_following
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
    (hFourteen : u i=14)
    (hTTwo : carry (nextColumns u L) 2=1) :
    EightSeventeenFourteenFollowingProfile e u E L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hiL : i<L := by omega
  obtain ⟨hEta,hTheta,_hPhi,_hUBEq,hTBEq,hRBEq,hTF,hRF,hQF⟩ :=
    actual_three_equations u L i hu hiL hU0 hT0 hR0
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=0 := hRB
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL,Nat.add_zero,hFourteen] at hTF
  rw [hTLow] at hRF
  rw [hRLow] at hQF
  have hSeedValues := zero_one_one_fourteen_seed (T i) (R i) (Q i)
    eta theta phi hEta hTheta hTBEq hRBEq hTF hRF hQF
  have hUNextLow : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hFourteen,hUL]
  have hTNextLow : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hSeedValues.1,hTLow]
  have hRNextLow : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hSeedValues.2.1,hRLow]
  have hUNextBack : carry u (L-(i+1))=1 := hSeedValues.2.2.2.1
  have hTNextBack : carry T (L-(i+1))=0 := hSeedValues.2.2.2.2.1
  have hRNextBack : carry R (L-(i+1))=0 := hSeedValues.2.2.2.2.2
  have hRoomOne : i+1<E :=
    ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room
      u E L i hu hEL hiL hU0 hUL hUB hTB hTTwo
  have hKIndex : (i+1)+1=i+2 := by omega
  have hRoomTwo : i+2<E := by
    have hRoom := next_room_from_t_zero T E L (i+1) hEL hRoomOne hTNextBack hTTwo
    simpa only [hKIndex] using hRoom
  have hOutput : nextColumns e E i=8+6 := by
    rw [heu i hiL,hFourteen]
  have hESeed := matched_e_step e E i 8 6 he hi0 hiE heg
    (by decide) (by decide) hPrevious hELow hOutput
  have hBeta : carry e (E-i)≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hSeedAliases := matched_aliases (e i) (carry e (E-i)) (carry e (i+1))
    6 hBeta hESeed.1 hESeed.2
  have hSeedProfile : EightSeventeenFourteenSeed e u E L i :=
    ⟨hRoomOne,hRoomTwo,hFourteen,hSeedValues.1,hSeedValues.2.1,hSeedValues.2.2.1,
      hUNextBack,hTNextBack,hRNextBack,hUNextLow,hTNextLow,hRNextLow,
      hESeed.1,hESeed.2,hSeedAliases⟩
  refine ⟨hSeedProfile,?_⟩
  intro hCover
  have hNextL : i+1<L := by omega
  have hRows := actual_one_one_one_back_one_zero_zero_rows
    u L (i+1) hu hNextL hU0 hT0 hR0
    hUNextLow hUNextBack hTNextLow hTNextBack hRNextLow hRNextBack hCover
  have hUCases := one_one_one_u_cases
    (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
    (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
    (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1)) hRows
  have hPredIndex : (i+1)-1=i := by omega
  have hNextPrevious :
      e ((i+1)-1)=6+9*carry e (E-((i+1)-1)) := by
    simpa only [hPredIndex] using hESeed.1
  have hNextELow : carry e (i+1)=carry e (E-((i+1)-1)) := by
    simpa only [hPredIndex] using hESeed.2
  have hNextBeta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hIncoming : OneOneOneIncomingCases e u E (i+1) := by
    rcases hUCases with hTen | hEleven | hFourteenNext
    · have hCurrentOutput : nextColumns e E (i+1)=6+4 := by
        rw [heu (i+1) hNextL,hTen]
      have hE := matched_e_step e E (i+1) 6 4 he (by omega) hRoomOne heg
        (by decide) (by decide) hNextPrevious hNextELow hCurrentOutput
      have hAliases := matched_aliases (e (i+1)) (carry e (E-(i+1))) (carry e ((i+1)+1))
        4 hNextBeta hE.1 hE.2
      exact Or.inl ⟨hTen,hE.1,hE.2,hAliases⟩
    · have hCurrentOutput : nextColumns e E (i+1)=6+5 := by
        rw [heu (i+1) hNextL,hEleven]
      have hE := matched_e_step e E (i+1) 6 5 he (by omega) hRoomOne heg
        (by decide) (by decide) hNextPrevious hNextELow hCurrentOutput
      have hAliases := matched_aliases (e (i+1)) (carry e (E-(i+1))) (carry e ((i+1)+1))
        5 hNextBeta hE.1 hE.2
      exact Or.inr (Or.inl ⟨hEleven,hE.1,hE.2,hAliases⟩)
    · have hCurrentOutput : nextColumns e E (i+1)=6+8 := by
        rw [heu (i+1) hNextL,hFourteenNext]
      have hE := matched_e_step e E (i+1) 6 8 he (by omega) hRoomOne heg
        (by decide) (by decide) hNextPrevious hNextELow hCurrentOutput
      have hAliases := matched_aliases (e (i+1)) (carry e (E-(i+1))) (carry e ((i+1)+1))
        8 hNextBeta hE.1 hE.2
      exact Or.inr (Or.inr ⟨hFourteenNext,hE.1,hE.2,hAliases⟩)
  refine ⟨⟨hRows,hIncoming⟩,?_⟩
  intro hNextFourteen
  obtain ⟨_hTNine,_hRNine,_hQNine,hUInner,hTInner,hRInner,hUNext,hTNext,hRNext⟩ :=
    one_one_one_fourteen_projection
      (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
      (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
      (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1))
      hRows hNextFourteen
  have hLargeIncoming := one_one_one_fourteen_incoming e u E (i+1) hIncoming hNextFourteen
  have hKPred : (i+2)-1=i+1 := by omega
  have hReturnPrevious :
      e ((i+2)-1)=8+9*carry e (E-((i+2)-1)) := by
    simpa only [hKPred] using hLargeIncoming.1
  have hReturnELow : carry e (i+2)=carry e (E-((i+2)-1)) := by
    simpa only [hKIndex,hKPred] using hLargeIncoming.2.1
  have hReturnUL : carry u (i+2)=1 := by simpa only [hKIndex] using hUNext
  have hReturnUB : carry u (L-(i+2))=0 := by simpa only [hKIndex] using hUInner
  have hReturnTL : carry T (i+2)=1 := by simpa only [hKIndex] using hTNext
  have hReturnTB : carry T (L-(i+2))=0 := by simpa only [hKIndex] using hTInner
  have hReturnRL : carry R (i+2)=1 := by simpa only [hKIndex] using hRNext
  have hReturnRB : carry R (L-(i+2))=0 := by simpa only [hKIndex] using hRInner
  exact physical_eight_seventeen_one_one_one_nine e u E L (i+2)
    he hu hEL heg heu (by omega) hRoomTwo hReturnPrevious hReturnELow
    hU0 hT0 hR0 hReturnUL hReturnUB hReturnTL hReturnTB hReturnRL hReturnRB

theorem physical_eight_seventeen_fourteen_selected
    (e u : Nat → Nat) (E L i selected : Nat)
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
    (hFourteen : u i=14)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hOrder : i≤selected) (hSelectedRoom : selected<L)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    EightSeventeenFourteenFollowingProfile e u E L i ∧
    selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
    (∀ j, i≤j → j<selected → Q j=9) ∧
    OneOneOneSelectedPosition u L i selected := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSelectedAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hSelected
  have hPrefixAt : ∀ j, i≤j → j<selected → Q j=9 := hPrefix
  have hProfile := physical_eight_seventeen_fourteen_following
    e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hFourteen hTTwo
  have hCurrentNine : Q i=9 := hProfile.1.2.2.2.2.2.1
  have hCurrentStrict : i<selected :=
    selected_after_nine Q i selected hOrder hCurrentNine hSelectedAt
  have hNextOrder : i+1≤selected := by omega
  have hCover : Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14 := by
    by_cases hEqual : i+1=selected
    · exact Or.inr (by simpa only [hEqual] using hSelectedAt)
    · exact Or.inl (hPrefixAt (i+1) (by omega) (by omega))
  have hNextProfile := hProfile.2 hCover
  have hRows := hNextProfile.1.1
  have hPosition : OneOneOneSelectedPosition u L i selected := by
    refine ⟨hCurrentStrict,?_,?_⟩
    · by_cases hEqual : i+1=selected
      · have hNotNine : Q (i+1)≠9 := by
          intro hNine
          rw [hEqual] at hNine
          rcases hSelectedAt with h | h | h <;> omega
        have hExit := one_one_one_exit_rows
          (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
          (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
          (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1))
          hRows hNotNine
        exact Or.inr ⟨hEqual,hExit⟩
      · have hStrict : i+1<selected := by omega
        have hNine : Q (i+1)=9 := hPrefixAt (i+1) (by omega) hStrict
        have hStrictRows := one_one_one_strict_rows
          (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
          (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
          (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1))
          hRows hNine
        exact Or.inl ⟨hStrict,hStrictRows⟩
    · intro hNextFourteen
      have hLarge := one_one_one_fourteen_projection
        (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
        (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1)))
        (carry u ((i+1)+1)) (carry T ((i+1)+1)) (carry R ((i+1)+1))
        hRows hNextFourteen
      have hNextStrict : i+1<selected :=
        selected_after_nine Q (i+1) selected hNextOrder hLarge.2.2.1 hSelectedAt
      have hReturn := hNextProfile.2 hNextFourteen
      have hReturnOrder : i+2≤selected := by omega
      exact selected_after_nine Q (i+2) selected hReturnOrder hReturn.2.2.2.2.1 hSelectedAt
  exact ⟨hProfile,hSelectedRoom,hSelectedAt,hPrefixAt,hPosition⟩

#print axioms actual_one_one_one_back_one_zero_zero_rows
#print axioms physical_eight_seventeen_fourteen_following
#print axioms physical_eight_seventeen_fourteen_selected

end P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
