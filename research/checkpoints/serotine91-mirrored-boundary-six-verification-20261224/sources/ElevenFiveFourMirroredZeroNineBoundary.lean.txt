import P196.Foundations.LychrelDigitSums
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary

def ZeroLowOneOneValues (x t r q eta theta phi : Nat) : Prop :=
  (x=8 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=8 ∧ t=17 ∧ r=14 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=9 ∧ t=18 ∧ r=16 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=1)

def ZeroLowOneOneRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=8 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
  (x=8 ∧ t=17 ∧ r=14 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
  (x=9 ∧ t=18 ∧ r=16 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1)

def ZeroNineIncomingProfile (e u : Nat → Nat) (E i : Nat) : Prop :=
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  (u i=8 ∧ e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ e (i-1)=0) ∨
      (e i=17 ∧ beta=1 ∧ ell=1))) ∨
  (u i=9 ∧ e i=9+9*beta ∧ ell=beta ∧
    ((e i=9 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ delta=0 ∧ e (i-1)=0) ∨
      (e i=18 ∧ beta=1 ∧ ell=1)))

def ZeroNineBoundaryProfile (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  e (i-1)=9*alpha ∧ carry e i=alpha ∧
  alpha≤1 ∧ beta≤1 ∧ delta≤1 ∧ ell≤1 ∧
  ((e (i-1)=0 ∧ alpha=0 ∧ carry e i=0) ∨
    (e (i-1)=9 ∧ alpha=1 ∧ carry e i=1)) ∧
  u i+10*alpha=output e i+9*alpha+beta ∧
  output e i+10*ell=e i+alpha ∧
  e i+beta=u i+10*ell ∧
  ZeroLowOneOneRows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) ∧
  ZeroNineIncomingProfile e u E i ∧
  (e (i-1)=9 → beta=1)

def ZeroLowOneOneStrictRow (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=8 ∧ t=17 ∧ r=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1)

def ZeroLowOneOneExitRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=8 ∧ t=17 ∧ r=14 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1) ∨
  (x=9 ∧ t=18 ∧ r=16 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=0 ∧ tl=1 ∧ rl=1)

def ZeroNineSelectedPosition (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let ell := carry e (i+1)
  (i<selected ∧
    ZeroLowOneOneStrictRow (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) ∧
    e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ e (i-1)=0) ∨
      (e i=17 ∧ beta=1 ∧ ell=1))) ∨
  (i=selected ∧
    ZeroLowOneOneExitRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      (carry u (i+1)) (carry T (i+1)) (carry R (i+1)))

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

private theorem matched_aliases (x back low base : Nat)
    (hBack : back≤1) (hValue : x=base+9*back) (hLow : low=back) :
    (x=base ∧ back=0 ∧ low=0) ∨
    (x=base+9 ∧ back=1 ∧ low=1) := by
  by_cases hZero : back=0
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · have hOne : back=1 := by omega
    exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem one_cut_nine_bit (b : Nat)
    (hb : b≤1) (hCut : 1=(9+b)/10) : b=1 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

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

private theorem zero_low_one_one_values
    (x t r q eta theta phi : Nat)
    (_hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hUB : 0=(x+eta)/10)
    (hTB : 1=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    ZeroLowOneOneValues x t r q eta theta phi := by
  have hXNine : x≤9 := zero_cut_upper x eta hUB
  have hXEta : x+eta<10 := by omega
  have hXMod : x%10=x := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hXNine)
  have hXEtaMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt hXEta
  rw [hXMod,hXEtaMod] at hT
  have hTUpper : t≤18 := by omega
  have hTLower : 9≤t := by omega
  have hTNotNine : t≠9 := by
    intro hNine
    have hThetaOne : theta=1 :=
      one_cut_nine_bit theta hTheta (by simpa only [hNine] using hTB)
    have hRNine : r=9 := by
      simpa only [hNine,hThetaOne] using hR
    have hPhiOne : phi=1 :=
      one_cut_nine_bit phi hPhi (by simpa only [hRNine] using hRB)
    have hQZero : q=0 := by
      simpa only [hRNine,hPhiOne] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hTTen : 10≤t := by omega
  have hTDiv : t/10=1 := by omega
  have hTThetaDiv : (t+theta)/10=1 := hTB.symm
  have hTModColumn := Nat.mod_add_div t 10
  have hTThetaColumn := Nat.mod_add_div (t+theta) 10
  rw [hTDiv] at hTModColumn
  rw [hTThetaDiv] at hTThetaColumn
  have hRLinear : r+20=2*t+theta := by omega
  have hRUpper : r≤17 := by omega
  have hRLower : 9≤r := by omega
  have hRNotNine : r≠9 := by
    intro hNine
    have hPhiOne : phi=1 :=
      one_cut_nine_bit phi hPhi (by simpa only [hNine] using hRB)
    have hQZero : q=0 := by
      simpa only [hNine,hPhiOne] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hRTen : 10≤r := by omega
  have hRLowDiv : (r+1)/10=1 := by omega
  have hRPhiDiv : (r+phi)/10=1 := hRB.symm
  have hRLowColumn := Nat.mod_add_div (r+1) 10
  have hRPhiColumn := Nat.mod_add_div (r+phi) 10
  rw [hRLowDiv] at hRLowColumn
  rw [hRPhiDiv] at hRPhiColumn
  have hQLinear : q+20=2*r+1+phi := by omega
  unfold ZeroLowOneOneValues
  rcases hCover with hNine | hTen | hEleven | hFourteen
  · have hRValue : r=14 := by omega
    have hPhiValue : phi=0 := by omega
    have hTValue : t=17 := by omega
    have hThetaValue : theta=0 := by omega
    have hXValue : x=8 := by omega
    have hEtaValue : eta=1 := by omega
    exact Or.inl ⟨hXValue,hTValue,hRValue,hNine,hEtaValue,hThetaValue,hPhiValue⟩
  · have hRValue : r=14 := by omega
    have hPhiValue : phi=1 := by omega
    have hTValue : t=17 := by omega
    have hThetaValue : theta=0 := by omega
    have hXValue : x=8 := by omega
    have hEtaValue : eta=1 := by omega
    exact Or.inr (Or.inl ⟨hXValue,hTValue,hRValue,hTen,hEtaValue,hThetaValue,hPhiValue⟩)
  · have hRValue : r=15 := by omega
    have hPhiValue : phi=0 := by omega
    have hTValue : t=17 := by omega
    have hThetaValue : theta=1 := by omega
    have hXValue : x=8 := by omega
    have hEtaValue : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inl
      ⟨hXValue,hTValue,hRValue,hEleven,hEtaValue,hThetaValue,hPhiValue⟩))
  · have hRValue : r=16 := by omega
    have hPhiValue : phi=1 := by omega
    have hTValue : t=18 := by omega
    have hThetaValue : theta=0 := by omega
    have hXValue : x=9 := by omega
    have hEtaValue : eta=0 := by omega
    exact Or.inr (Or.inr (Or.inr
      ⟨hXValue,hTValue,hRValue,hFourteen,hEtaValue,hThetaValue,hPhiValue⟩))

private theorem complete_zero_low_one_one_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hValues : ZeroLowOneOneValues x t r q eta theta phi)
    (hUL : ul=x/10) (hTL : tl=t/10) (hRL : rl=(r+1)/10) :
    ZeroLowOneOneRows x t r q eta theta phi ul tl rl := by
  rcases hValues with hNine | hTen | hEleven | hFourteen
  · rcases hNine with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩
  · rcases hTen with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩)
  · rcases hEleven with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩))
  · rcases hFourteen with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hUL,hTL,hRL⟩))

private theorem incoming_base_nine_limit (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC9 : c≤9)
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

private theorem zero_low_u_cases
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : ZeroLowOneOneRows x t r q eta theta phi ul tl rl) :
    x=8 ∨ x=9 := by
  rcases hRows with hNine | hTen | hEleven | hFourteen
  · exact Or.inl hNine.1
  · exact Or.inl hTen.1
  · exact Or.inl hEleven.1
  · exact Or.inr hFourteen.1

private theorem zero_previous_from_zero_back
    (alpha beta : Nat) (_hAlpha : alpha≤1)
    (hRec : alpha=(9*alpha+beta)/10) (hBeta : beta=0) :
    alpha=0 := by
  omega

private theorem zero_low_strict_row
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : ZeroLowOneOneRows x t r q eta theta phi ul tl rl)
    (hQ : q=9) :
    ZeroLowOneOneStrictRow x t r q eta theta phi ul tl rl := by
  rcases hRows with hNine | hTen | hEleven | hFourteen
  · exact hNine
  · exact False.elim ((by decide : (9:Nat)≠10) (hQ.symm.trans hTen.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠11) (hQ.symm.trans hEleven.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hQ.symm.trans hFourteen.2.2.2.1))

private theorem zero_low_exit_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : ZeroLowOneOneRows x t r q eta theta phi ul tl rl)
    (hQ : q≠9) :
    ZeroLowOneOneExitRows x t r q eta theta phi ul tl rl := by
  rcases hRows with hNine | hTen | hEleven | hFourteen
  · exact False.elim (hQ hNine.2.2.2.1)
  · exact Or.inl hTen
  · exact Or.inr (Or.inl hEleven)
  · exact Or.inr (Or.inr hFourteen)

private theorem zero_nine_eight_incoming
    (e u : Nat → Nat) (E i : Nat)
    (hIncoming : ZeroNineIncomingProfile e u E i) (hU : u i=8) :
    e i=8+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    ((e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0 ∧
      carry e (E-(i-1))=0 ∧ e (i-1)=0) ∨
    (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1)) := by
  rcases hIncoming with hEight | hNine
  · exact hEight.2
  · exact False.elim ((by decide : (8:Nat)≠9) (hU.symm.trans hNine.1))

theorem actual_zero_low_one_one_rows
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ZeroLowOneOneRows (u i) (T i) (R i) (Q i)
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
  have hTLow : carry T i=0 := hTL
  have hTBack : carry T (L-i)=1 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=1 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL,Nat.add_zero] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  rw [hRLow] at hQF
  have hValues := zero_low_one_one_values (u i) (T i) (R i) (Q i)
    eta theta phi hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  have hUNext : carry u (i+1)=u i/10 := by
    change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  have hTNext : carry T (i+1)=T i/10 := by
    change (T i+carry T i)/10=T i/10
    rw [hTLow,Nat.add_zero]
  have hRNext : carry R (i+1)=(R i+1)/10 := by
    change (R i+carry R i)/10=(R i+1)/10
    rw [hRLow]
  exact complete_zero_low_one_one_rows (u i) (T i) (R i) (Q i)
    eta theta phi (carry u (i+1)) (carry T (i+1)) (carry R (i+1))
    hValues hUNext hTNext hRNext

theorem physical_zero_nine_incoming_rows
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    ZeroNineBoundaryProfile e u E L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  have hPreviousAt : e (i-1)=9*alpha := hPrevious
  have hELowAt : carry e i=alpha := hELow
  have hiL : i<L := by omega
  have hRows := actual_zero_low_one_one_rows
    u L i hu hiL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hAlpha : alpha≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hBeta : beta≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hDelta : delta≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hEll : ell≤1 :=
    carry_bounded e E he.2.2.1 (i+1) (by omega)
  have hGrowth := growth_identity e E i he heg hi0 hiE
  rw [heu i hiL,hPrevious] at hGrowth
  change u i+10*alpha=output e i+9*alpha+beta at hGrowth
  have hColumn := column_equation e i
  rw [hELow] at hColumn
  change output e i+10*ell=e i+alpha at hColumn
  have hBalance := matched_frame_balance (e i) (u i) 0 (u i)
    alpha beta (output e i) ell
    (by omega) (by simpa only [Nat.zero_add] using hGrowth) hColumn
  have hBack := back_equation e E i he hiE
  change beta=(e i+delta)/10 at hBack
  have hLow : ell=(e i+alpha)/10 := by
    change (e i+carry e i)/10=(e i+alpha)/10
    rw [hELow]
  have hPredIndex : (i-1)+1=i := by omega
  have hPreviousBack := back_equation e E (i-1) he (by omega)
  rw [hPredIndex,hPrevious] at hPreviousBack
  change alpha=(9*alpha+beta)/10 at hPreviousBack
  have hPreviousAliases :
      (e (i-1)=0 ∧ alpha=0 ∧ carry e i=0) ∨
      (e (i-1)=9 ∧ alpha=1 ∧ carry e i=1) := by
    have hMatched := matched_aliases (e (i-1)) alpha (carry e i) 0
      hAlpha (by simpa only [Nat.zero_add] using hPreviousAt) hELowAt
    simpa only [Nat.zero_add] using hMatched
  have hUCases := zero_low_u_cases (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) hRows
  have hIncoming : ZeroNineIncomingProfile e u E i := by
    rcases hUCases with hUEight | hUNine
    · have hMatched := incoming_a_base (e i) alpha delta beta ell 8
        (he.2.2.1 i hiE) hAlpha hDelta (by decide) (by decide)
        hBack hLow (by simpa only [hUEight] using hBalance)
      have hAliases := matched_aliases (e i) beta ell 8 hBeta hMatched.1 hMatched.2
      refine Or.inl ⟨hUEight,hMatched.1,hMatched.2,?_⟩
      rcases hAliases with hEight | hSeventeen
      · have hAlphaZero := zero_previous_from_zero_back alpha beta
          hAlpha hPreviousBack hEight.2.1
        have hPreviousZero : e (i-1)=0 := by
          simpa only [hAlphaZero,Nat.mul_zero] using hPreviousAt
        exact Or.inl ⟨hEight.1,hEight.2.1,hEight.2.2,hAlphaZero,hPreviousZero⟩
      · exact Or.inr hSeventeen
    · have hMatched := incoming_base_nine_limit (e i) alpha delta beta ell 9
        (he.2.2.1 i hiE) hAlpha hDelta (by decide) (by decide)
        hBack hLow (by simpa only [hUNine] using hBalance)
      have hAliases := matched_aliases (e i) beta ell 9 hBeta hMatched.1 hMatched.2
      refine Or.inr ⟨hUNine,hMatched.1,hMatched.2,?_⟩
      rcases hAliases with hNine | hEighteen
      · have hAlphaZero : alpha=0 := zero_cut_nine_bit alpha
          (by simpa only [hNine.1,hNine.2.2] using hLow)
        have hDeltaZero : delta=0 := zero_cut_nine_bit delta
          (by simpa only [hNine.1,hNine.2.1] using hBack)
        have hPreviousZero : e (i-1)=0 := by
          simpa only [hAlphaZero,Nat.mul_zero] using hPreviousAt
        exact Or.inl ⟨hNine.1,hNine.2.1,hNine.2.2,hAlphaZero,hDeltaZero,hPreviousZero⟩
      · exact Or.inr hEighteen
  have hPreviousNine : e (i-1)=9 → beta=1 := by
    intro hNine
    have hAlphaOne : alpha=1 := by omega
    exact one_cut_nine_bit beta hBeta
      (by simpa only [hAlphaOne] using hPreviousBack)
  exact ⟨hPrevious,hELow,hAlpha,hBeta,hDelta,hEll,hPreviousAliases,
    hGrowth,hColumn,hBalance,hRows,hIncoming,hPreviousNine⟩

theorem physical_zero_nine_selected_rows
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hOrder : i≤selected)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    ZeroNineBoundaryProfile e u E L i ∧
    i≤selected ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
    (∀ j, i≤j → j<selected → Q j=9) ∧
    ZeroNineSelectedPosition e u E L i selected := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSelectedAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hSelected
  have hPrefixAt : ∀ j, i≤j → j<selected → Q j=9 := hPrefix
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := by
    by_cases hEqual : i=selected
    · exact Or.inr (by simpa only [hEqual] using hSelectedAt)
    · exact Or.inl (hPrefixAt i (Nat.le_refl i) (by omega))
  have hProfile := physical_zero_nine_incoming_rows
    e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hRows := hProfile.2.2.2.2.2.2.2.2.2.2.1
  have hIncoming := hProfile.2.2.2.2.2.2.2.2.2.2.2.1
  have hPosition : ZeroNineSelectedPosition e u E L i selected := by
    by_cases hEqual : i=selected
    · have hNotNine : Q i≠9 := by
        intro hNine
        have hAt : Q i=10 ∨ Q i=11 ∨ Q i=14 := by
          simpa only [hEqual] using hSelectedAt
        rcases hAt with hTen | hEleven | hFourteen <;> omega
      have hExit := zero_low_exit_rows (u i) (T i) (R i) (Q i)
        (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
        (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) hRows hNotNine
      exact Or.inr ⟨hEqual,hExit⟩
    · have hStrict : i<selected := by omega
      have hNine : Q i=9 := hPrefixAt i (Nat.le_refl i) hStrict
      have hRow := zero_low_strict_row (u i) (T i) (R i) (Q i)
        (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
        (carry u (i+1)) (carry T (i+1)) (carry R (i+1)) hRows hNine
      have hE := zero_nine_eight_incoming e u E i hIncoming hRow.1
      exact Or.inl ⟨hStrict,hRow,hE⟩
  exact ⟨hProfile,hOrder,hSelectedAt,hPrefixAt,hPosition⟩

#print axioms actual_zero_low_one_one_rows
#print axioms physical_zero_nine_incoming_rows
#print axioms physical_zero_nine_selected_rows

end P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary
