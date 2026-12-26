import P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete

/-! SAME U7 return: retain the original32 caller and attach existing point tables.
The two original-prefix carry facts are distinct; both are supplied explicitly.
No historical OneTenZeroNextRows context or unconditional loop is inferred. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SevenFourNextRows (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
  (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
  (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=10 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
  (u i=11 ∧ T i=2 ∧ R i=5 ∧ Q i=11 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
  (u i=11 ∧ T i=2 ∧ R i=6 ∧ Q i=14 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)

def SevenFourNinePoint (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1)

def SevenFourStrictTenPoint (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)

def SevenKnownNineContinuation (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  CompleteZeroOneOneBoundary e u E L i ∧
  selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
  (∀ j, i≤j → j<selected → Q j=9) ∧
  ((i<selected ∧ (u i=9 ∨ u i=14)) ∨
    (i=selected ∧ u i=11 ∧ (Q i=11 ∨ Q i=14)))


def SevenFourNextPosition (u : Nat → Nat) (L m selected : Nat) : Prop :=
  let Q := MirroredThirdRow u L
  (m<selected ∧ (u m=9 ∨ u m=10)) ∨
  (m=selected ∧
    ((u m=10 ∧ Q m=10) ∨ (u m=11 ∧ Q m=11) ∨ (u m=11 ∧ Q m=14)))

def SevenStrictFifteenProfile (e u : Nat → Nat) (E L s selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  s<E ∧ u s=15 ∧ T s=12 ∧ R s=4 ∧ Q s=9 ∧
  carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=1 ∧
  carry u (s+1)=1 ∧ carry T (s+1)=1 ∧ carry R (s+1)=0 ∧
  e s=6+9*carry e (E-s) ∧ carry e (s+1)=carry e (E-s) ∧
  ((e s=6 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0) ∨
    (e s=15 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1)) ∧
  s+1≤selected ∧
  ((s+1=E ∧ carry u 2=1) ∨ s+1<E) ∧
  s+1<E ∧
  (carry T 2=1 → s+2<E) ∧
  (u 1=7 → carry u 2=0 ∧ carry T 2=1 ∧ s+2<E)

def SevenNineBranch (e u : Nat → Nat) (E L m selected : Nat) : Prop :=
  let s := m+1
  let T := nextColumns u L
  SevenFourNinePoint u L m ∧ m<selected ∧
  e m=8+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  ((e m=8 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0) ∨
    (e m=17 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1)) ∧
  s<E ∧ s≤selected ∧ selected-s<selected-m ∧
  (carry T 2=1 → SevenKnownNineContinuation e u E L s selected) ∧
  (u 1=7 → SevenKnownNineContinuation e u E L s selected)

def SevenTenBranch (e u : Nat → Nat) (E L m selected : Nat) : Prop :=
  let s := m+1
  let Q := MirroredThirdRow u L
  e m=9+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  ((e m=9 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0) ∨
    (e m=18 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1)) ∧
  ((m=selected ∧ Q m=10) ∨
    (m<selected ∧ SevenFourStrictTenPoint u L m ∧ s<E ∧ s≤selected ∧
      selected-s<selected-m ∧
      ((s=selected ∧ (Q s=10 ∨ Q s=11 ∨ Q s=14)) ∨
        (s<selected ∧ SevenStrictFifteenProfile e u E L s selected))))

def SevenNineTenLinks (e u : Nat → Nat) (E L k selected : Nat) : Prop :=
  let ell := k+1
  let m := ell+1
  let T := nextColumns u L
  m<E ∧ m≤selected ∧ selected-m<selected-ell ∧
  9≤u m ∧ u m≤11 ∧ SevenFourNextRows u L m ∧
  SevenFourNextPosition u L m selected ∧
  (u 1=7 → carry u 2=0 ∧ carry T 2=1) ∧
  (u m=9 → SevenNineBranch e u E L m selected) ∧
  (u m=10 → SevenTenBranch e u E L m selected)

def SevenNineTenSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenFourReturnSelectedProgress e u E L start i selected ∧
  (i+3<selected → u (i+2)=7 →
    SevenFourReturnProfile e u E L (i+3) ∧
    SevenNineTenLinks e u E L (i+3) selected)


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

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

private theorem matched_aliases (x back low base : Nat)
    (hBack : back≤1) (hValue : x=base+9*back) (hLow : low=back) :
    (x=base ∧ back=0 ∧ low=0) ∨
    (x=base+9 ∧ back=1 ∧ low=1) := by
  by_cases hZero : back=0
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · have hOne : back=1 := by omega
    exact Or.inr ⟨by omega,hOne,by omega⟩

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

private theorem matched_e_step_nine_limit
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc9 : c≤9)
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
  exact incoming_base_nine_limit (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc9 hBack hLowEquation hBalance

private theorem strict_one_zero_zero_fifteen
    (x t r eta theta phi : Nat)
    (hLower : 14≤x) (hUpper : x≤18)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 1=(t+theta)/10) (hRB : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : 9=r%10+(r+phi)%10) :
    x=15 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=1 := by
  have hRUpper : r≤9 := zero_cut_upper r phi hRB
  have hRNotNine : r≠9 := by
    intro hNine
    have hPhiZero : phi=0 := zero_cut_nine_bit phi (by simpa only [hNine] using hRB)
    have hBad : (9 : Nat)=18 := by simpa only [hNine,hPhiZero] using hQ
    exact False.elim ((by decide : (9 : Nat)≠18) hBad)
  have hREight : r≤8 := by omega
  have hRMod : r%10=r := Nat.mod_eq_of_lt (by omega)
  have hRBackMod : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
  rw [hRMod,hRBackMod] at hQ
  have hRFour : r=4 := by omega
  have hPhiOne : phi=1 := by omega
  have hTLower : 9≤t := by omega
  have hTNotNine : t≠9 := by
    intro hNine
    have hThetaOne : theta=1 := by omega
    have hRNine : r=9 := by simpa only [hNine,hThetaOne] using hR
    omega
  have hTDiv : t/10=1 := by omega
  have hTBackDiv : (t+theta)/10=1 := hTB.symm
  have hTLowRemainder := Nat.mod_add_div t 10
  have hTBackRemainder := Nat.mod_add_div (t+theta) 10
  rw [hTDiv] at hTLowRemainder
  rw [hTBackDiv] at hTBackRemainder
  have hTwelve : t=12 := by omega
  have hThetaZero : theta=0 := by omega
  have hUDiv : (x+1)/10=1 := by omega
  have hUBackDiv : (x+eta)/10=1 := hUB.symm
  have hULowRemainder := Nat.mod_add_div (x+1) 10
  have hUBackRemainder := Nat.mod_add_div (x+eta) 10
  rw [hUDiv] at hULowRemainder
  rw [hUBackDiv] at hUBackRemainder
  have hFifteen : x=15 := by omega
  have hEtaOne : eta=1 := by omega
  exact ⟨hFifteen,hTwelve,hRFour,hEtaOne,hThetaZero,hPhiOne⟩

private theorem one_back_boundary_or_room
    (u : Nat → Nat) (E L s : Nat)
    (hEL : L=E+1) (hs : s<E) (hUB : carry u (L-s)=1) :
    (s+1=E ∧ carry u 2=1) ∨ s+1<E := by
  by_cases hBoundary : s+1=E
  · have hIndex : L-s=2 := by omega
    exact Or.inl ⟨hBoundary,by simpa only [hIndex] using hUB⟩
  · exact Or.inr (by omega)

private theorem zero_two_removes_boundary
    (u : Nat → Nat) (E s : Nat) (P : Prop)
    (h : (s+1=E ∧ carry u 2=1) ∨ P)
    (hZero : carry u 2=0) : P := by
  rcases h with hBoundary | hP
  · have hBad : (0 : Nat)=1 := hZero.symm.trans hBoundary.2
    exact False.elim (Nat.zero_ne_one hBad)
  · exact hP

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

private theorem room_after_non_ten_e
    (e : Nat → Nat) (E k : Nat) (he : Admissible E e)
    (hk : k<E) (hFirstTen : e 0=10) (hNotTen : e k≠10) : k+1<E := by
  by_cases hEnd : k+1=E
  · have hIndex : E-1-k=0 := by omega
    have hReflection := he.2.2.2.1 k hk
    rw [hIndex,hFirstTen] at hReflection
    exact False.elim (hNotTen hReflection)
  · omega

private theorem initial_low_two_zero
    (u : Nat → Nat) (hFirst : u 0=1) (hSecond : u 1=7) :
    carry u 2=0 := by
  have hOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  change (u 1+carry u 1)/10=0
  rw [hSecond,hOne]

private theorem initial_successor_low_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 6≤L) (hU0 : carry u L=0)
    (hFirst : u 0=1) (hSecond : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hi : 1<L := by omega
  have hLowOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  have hLowTwo : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hSecond,hLowOne]
  have hInner : carry u (L-2)≤1 :=
    carry_bounded u L hu.2.2.1 (L-2) (Nat.sub_le _ _)
  have hBackEq := back_equation u L 1 hu hi
  change carry u (L-1)=(u 1+carry u (L-2))/10 at hBackEq
  rw [hSecond] at hBackEq
  have hDiv : (7+carry u (L-2))/10=0 := by omega
  have hBack : carry u (L-1)=0 := hBackEq.trans hDiv
  have hColumn := next_column_no_overflow u L 1 hi hu.2.2.2.1 hU0
  have hIndex : L-1-1=L-2 := by omega
  rw [hIndex] at hColumn
  change T 1+10*(carry u 2+carry u (L-1))=
    2*u 1+carry u 1+carry u (L-2) at hColumn
  rw [hLowTwo,hBack,hSecond,hLowOne] at hColumn
  have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [hWidth] using NormalizationBridge.admissible_next u L hu
  have hTLow : carry T 1≤1 :=
    carry_bounded T L hT.2.2.1 1 (Nat.le_of_lt hi)
  change (T 1+carry T 1)/10=1
  omega

theorem original_prefix_two_carry_guards
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 6≤L) (hU0 : carry u L=0)
    (hFirst : u 0=1) (hSecond : u 1=7) :
    carry u 2=0 ∧ carry (nextColumns u L) 2=1 := by
  exact ⟨initial_low_two_zero u hFirst hSecond,
    initial_successor_low_two u L hu hL hU0 hFirst hSecond⟩


private theorem one_back_room_from_first
    (u : Nat → Nat) (E L s : Nat)
    (hEL : L=E+1) (hsL : s<L)
    (hFirst : u 0=1) (hUB : carry u (L-s)=1) : s<E := by
  have hOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  by_cases hEnd : s=E
  · have hIndex : L-s=1 := by omega
    have hBad : (0:Nat)=1 := by simpa only [hIndex,hOne] using hUB
    exact False.elim (Nat.zero_ne_one hBad)
  · omega

private theorem previous_successor (p : Nat) : (p+1)-1=p := by omega

private theorem inside_e_from_next (E L j : Nat)
    (hEL : L=E+1) (hNext : j+1<L) : j<E := by omega

private theorem start_two (start k : Nat) (hStart : start≤k) :
    start≤(k+1)+1 := by omega

private theorem start_three (start k : Nat) (hStart : start≤k) :
    start≤((k+1)+1)+1 := by omega

private theorem one_back_lower (x eta : Nat) (hEta : eta≤1)
    (hBack : 1=(x+eta)/10) : 9≤x := by omega

private theorem six_width_from_selected (k L selected : Nat)
    (hk : 3≤k) (hBefore : k+1<selected) (hSelected : selected<L) : 6≤L := by omega

private theorem strict_of_le_not_equal (x y : Nat)
    (hLe : x≤y) (hNe : x≠y) : x<y := by omega

private theorem ten_q_from_cover (q : Nat)
    (hCases : q=9 ∨ q=10) (hExit : q=10 ∨ q=11 ∨ q=14) : q=10 := by omega

private theorem six_alias_not_ten (v beta : Nat)
    (hValue : v=6+9*beta) : v≠10 := by omega

private theorem two_successors (s : Nat) : (s+1)+1=s+2 := by omega

private theorem three_below_offset (i : Nat) : 3≤i+3 := by omega

private theorem start_three_flat (start i : Nat) (hStart : start≤i) :
    start≤i+3 := by omega

private theorem next_at_most_selected (p selected : Nat)
    (h : p<selected) : p+1≤selected := by omega

private theorem rank_after_successor (p selected : Nat)
    (h : p<selected) : selected-(p+1)<selected-p := by omega

private theorem same_selected_cover (Q : Nat → Nat) (start m selected : Nat)
    (hStart : start≤m) (hOrder : m≤selected)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → Q j=9) :
    Q m=9 ∨ Q m=10 ∨ Q m=11 ∨ Q m=14 := by
  by_cases hEqual : m=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix m hStart (by omega))

private theorem same_nine_strict (Q : Nat → Nat) (m selected : Nat)
    (hOrder : m≤selected) (hNine : Q m=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : m<selected := by
  by_cases hEqual : m=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    omega
  · omega

private theorem nine_fields (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hNine : u m=9) :
    SevenFourNinePoint u L m := by
  rcases hRows with h | h | h | h | h
  · exact h
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (9:Nat)=11 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠11) hBad)
  · have hBad : (9:Nat)=11 := hNine.symm.trans h.1
    exact False.elim ((by decide : (9:Nat)≠11) hBad)

private theorem ten_q_cases (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hTen : u m=10) :
    MirroredThirdRow u L m=9 ∨ MirroredThirdRow u L m=10 := by
  rcases hRows with h | h | h | h | h
  · have hBad : (10:Nat)=9 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠9) hBad)
  · exact Or.inl h.2.2.2.1
  · exact Or.inr h.2.2.2.1
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)

private theorem strict_ten_fields (u : Nat → Nat) (L m : Nat)
    (hRows : SevenFourNextRows u L m) (hTen : u m=10)
    (hNine : MirroredThirdRow u L m=9) : SevenFourStrictTenPoint u L m := by
  rcases hRows with h | h | h | h | h
  · have hBad : (10:Nat)=9 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠9) hBad)
  · exact h
  · have hBad : (9:Nat)=10 := hNine.symm.trans h.2.2.2.1
    exact False.elim ((by decide : (9:Nat)≠10) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)
  · have hBad : (10:Nat)=11 := hTen.symm.trans h.1
    exact False.elim ((by decide : (10:Nat)≠11) hBad)

private theorem strict_rows_position (u : Nat → Nat) (L m selected : Nat)
    (hRows : SevenFourNextRows u L m)
    (hOrder : m≤selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hStrictNine : m<selected → MirroredThirdRow u L m=9) :
    SevenFourNextPosition u L m selected := by
  let Q := MirroredThirdRow u L
  by_cases hEqual : m=selected
  · have hAt : Q m=10 ∨ Q m=11 ∨ Q m=14 := by
      simpa only [hEqual] using hExit
    refine Or.inr ⟨hEqual,?_⟩
    rcases hRows with h | h | h | h | h
    · have hQ : Q m=9 := h.2.2.2.1
      omega
    · have hQ : Q m=9 := h.2.2.2.1
      omega
    · exact Or.inl ⟨h.1,h.2.2.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)
  · have hLess : m<selected := by omega
    have hQ : Q m=9 := hStrictNine hLess
    refine Or.inl ⟨hLess,?_⟩
    rcases hRows with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · have hBad : (9:Nat)=10 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠10) hBad)
    · have hBad : (9:Nat)=11 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠11) hBad)
    · have hBad : (9:Nat)=14 := hQ.symm.trans h.2.2.2.1
      exact False.elim ((by decide : (9:Nat)≠14) hBad)


theorem actual_strict_one_zero_zero_fifteen
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hNine : MirroredThirdRow u L i=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    u i=15 ∧ T i=12 ∧ R i=4 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hLower := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
    u L i hu hi hU0 hUL hUB hTB
  obtain ⟨hEta,hTheta,hPhi,hUBE,hTBE,hRBE,hTF,hRF,hQF⟩ :=
    actual_three_equations u L i hu hi hU0 hT0 hR0
  have hTLow : carry T i=0 := hTL
  have hTBack : carry T (L-i)=1 := hTB
  have hRLow : carry R i=0 := hRL
  have hRBack : carry R (L-i)=0 := hRB
  have hQNine : Q i=9 := hNine
  change carry u (L-i)=(u i+carry u (L-(i+1)))/10 at hUBE
  change carry T (L-i)=(T i+carry T (L-(i+1)))/10 at hTBE
  change carry R (L-i)=(R i+carry R (L-(i+1)))/10 at hRBE
  change T i=(u i+carry u i)%10+(u i+carry u (L-(i+1)))%10 at hTF
  change R i=(T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hQF
  rw [hUB] at hUBE
  rw [hTBack] at hTBE
  rw [hRBack] at hRBE
  rw [hUL] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  rw [hQNine,hRLow,Nat.add_zero] at hQF
  obtain ⟨hFifteen,hTwelve,hFour,hEtaOne,hThetaZero,hPhiOne⟩ :=
    strict_one_zero_zero_fifteen (u i) (T i) (R i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      hLower (hu.2.2.1 i hi) hEta hTheta hPhi hUBE hTBE hRBE hTF hRF hQF
  have hUNext : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hFifteen,hUL]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTwelve,hTLow]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hFour,hRLow]
  exact ⟨hFifteen,hTwelve,hFour,hEtaOne,hThetaZero,hPhiOne,hUNext,hTNext,hRNext⟩


theorem physical_seven_four_nine_ten_links
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFirst : u 0=1) (hkThree : 3≤k)
    (hStart : start≤k)
    (hReturn : SevenFourReturnProfile e u E L k)
    (hBefore : k+1<selected) (hSelectedL : selected<L)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9) :
    SevenFourReturnProfile e u E L k ∧ SevenNineTenLinks e u E L k selected := by
  let ell := k+1
  let m := ell+1
  let s := m+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hReturnCopy := hReturn
  obtain ⟨hEZero,_hEllE,_hOldLower,_hFour,_hTNine,_hRNine,_hOldQNine,
    rawUB,rawTB,rawRB,rawUL,rawTL,rawRL,_hEThree,_hOldEMatch,rawEPrevious,rawELow⟩ := hReturnCopy
  have hUB : carry u (L-m)=1 := rawUB
  have hTB : carry T (L-m)=0 := rawTB
  have hRB : carry R (L-m)=0 := rawRB
  have hUL : carry u m=0 := rawUL
  have hTL : carry T m=1 := rawTL
  have hRL : carry R m=1 := rawRL
  have hEPrevious : e ell=1+9*carry e (E-ell) := rawEPrevious
  have hELow : carry e m=carry e (E-ell) := rawELow
  have hMLe : m≤selected := next_at_most_selected ell selected hBefore
  have hML : m<L := Nat.lt_of_le_of_lt hMLe hSelectedL
  have hMNextL := room_from_zero_low_one_back u L m hu hML hU0 hUL hUB
  have hME : m<E := inside_e_from_next E L m hEL hMNextL
  have hM0 : 0<m := Nat.zero_lt_succ ell
  have hMStart : start≤m := start_two start k hStart
  have hSStart : start≤s := start_three start k hStart
  have hPredM : m-1=ell := previous_successor ell
  have hPredS : s-1=m := previous_successor m
  have hInner : carry u (L-(m+1))≤1 :=
    carry_bounded u L hu.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have hBack := back_equation u L m hu hML
  rw [hUB] at hBack
  have hLower : 9≤u m := one_back_lower (u m) (carry u (L-(m+1))) hInner hBack
  have hBeta : carry e (E-m)≤1 :=
    carry_bounded e E he.2.2.1 (E-m) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E m he heg hM0 hME
  rw [heu m hML,hPredM,hEPrevious] at hGrowth
  have hDigitLt : output e m<10 := Nat.mod_lt _ (by decide)
  have hUpper := one_growth_upper (u m) (output e m)
    (carry e (E-ell)) (carry e (E-m)) (Nat.le_of_lt_succ hDigitLt) hBeta hGrowth
  have hCover := same_selected_cover Q start m selected hMStart hMLe hExit hPrefix
  have hRows : SevenFourNextRows u L m :=
    ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
      u L m hu hML hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower hUpper hCover
  have hPosition := strict_rows_position u L m selected hRows hMLe hExit
    (fun hStrict => hPrefix m hMStart hStrict)
  have hRank := rank_after_successor ell selected hBefore
  have hSix : 6≤L := six_width_from_selected k L selected hkThree hBefore hSelectedL
  have hGuards : u 1=7 → carry u 2=0 ∧ carry T 2=1 := by
    intro hSecond
    exact original_prefix_two_carry_guards u L hu hSix hU0 hFirst hSecond
  have hPreviousM : e (m-1)=1+9*carry e (E-(m-1)) := by
    rw [hPredM]
    exact hEPrevious
  have hLowM : carry e m=carry e (E-(m-1)) := by
    rw [hPredM]
    exact hELow
  refine ⟨hReturn,hME,hMLe,hRank,hLower,hUpper,hRows,hPosition,hGuards,?_,?_⟩
  · intro hNine
    have hFields := nine_fields u L m hRows hNine
    have hFieldsCopy := hFields
    obtain ⟨_hU9,_hT9,_hR9,hQ9,hUBS,hTBS,hRBS,hULS,hTLS,hRLS⟩ := hFieldsCopy
    have hStrict := same_nine_strict Q m selected hMLe hQ9 hExit
    have hOutput : nextColumns e E m=1+8 := (heu m hML).trans hNine
    have hE := matched_e_step e E m 1 8 he hM0 hME heg
      (by decide) (by decide) hPreviousM hLowM hOutput
    have hAliases := matched_aliases (e m) (carry e (E-m)) (carry e (m+1))
      8 hBeta hE.1 hE.2
    have hSLe : s≤selected := next_at_most_selected m selected hStrict
    have hSL : s<L := Nat.lt_of_le_of_lt hSLe hSelectedL
    have hSNextL := room_from_zero_low_one_back u L s hu hSL hU0 hULS hUBS
    have hSE : s<E := inside_e_from_next E L s hEL hSNextL
    have hS0 : 0<s := Nat.zero_lt_succ m
    have hSPrevious : e (s-1)=8+9*carry e (E-(s-1)) := by
      rw [hPredS]
      exact hE.1
    have hSLow : carry e s=carry e (E-(s-1)) := by
      rw [hPredS]
      exact hE.2
    have hShiftedPrefix : ∀ j, s≤j → j<selected → Q j=9 := by
      intro j hsj hjs
      exact hPrefix j (Nat.le_trans hSStart hsj) hjs
    have hKnown : carry T 2=1 → SevenKnownNineContinuation e u E L s selected := by
      intro hTTwo
      exact ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected
        e u E L s selected he hu hEL heg heu hS0 hSE hSPrevious hSLow
        hU0 hT0 hR0 hULS hUBS hTLS hTBS hRLS hRBS hTTwo
        hSLe hSelectedL hExit hShiftedPrefix
    have hOriginal : u 1=7 → SevenKnownNineContinuation e u E L s selected := by
      intro hSecond
      exact hKnown (hGuards hSecond).2
    exact ⟨hFields,hStrict,hE.1,hE.2,hAliases,hSE,hSLe,
      rank_after_successor m selected hStrict,hKnown,hOriginal⟩
  · intro hTen
    have hOutput : nextColumns e E m=1+9 := (heu m hML).trans hTen
    have hE := matched_e_step_nine_limit e E m 1 9 he hM0 hME heg
      (by decide) (by decide) hPreviousM hLowM hOutput
    have hAliases := matched_aliases (e m) (carry e (E-m)) (carry e (m+1))
      9 hBeta hE.1 hE.2
    have hQCases : Q m=9 ∨ Q m=10 := ten_q_cases u L m hRows hTen
    refine ⟨hE.1,hE.2,hAliases,?_⟩
    by_cases hEqual : m=selected
    · have hExitAt : Q m=10 ∨ Q m=11 ∨ Q m=14 := by
        simpa only [hEqual] using hExit
      have hQTen : Q m=10 := ten_q_from_cover (Q m) hQCases hExitAt
      exact Or.inl ⟨hEqual,hQTen⟩
    · have hStrict : m<selected := strict_of_le_not_equal m selected hMLe hEqual
      have hQ9 : Q m=9 := hPrefix m hMStart hStrict
      have hFields := strict_ten_fields u L m hRows hTen hQ9
      have hFieldsCopy := hFields
      obtain ⟨_hU10,_hT1,_hR4,_hCurrentQ9,hUBS,hTBS,hRBS,hULS,hTLS,hRLS⟩ := hFieldsCopy
      have hSLe : s≤selected := next_at_most_selected m selected hStrict
      have hSL : s<L := Nat.lt_of_le_of_lt hSLe hSelectedL
      have hSE := one_back_room_from_first u E L s hEL hSL hFirst hUBS
      refine Or.inr ⟨hStrict,hFields,hSE,hSLe,rank_after_successor m selected hStrict,?_⟩
      by_cases hSEqual : s=selected
      · have hExitAtS : Q s=10 ∨ Q s=11 ∨ Q s=14 := by
          rw [hSEqual]
          exact hExit
        exact Or.inl ⟨hSEqual,hExitAtS⟩
      · have hSStrict : s<selected := strict_of_le_not_equal s selected hSLe hSEqual
        have hQS : Q s=9 := hPrefix s hSStart hSStrict
        have hPoint := actual_strict_one_zero_zero_fifteen u L s hu hSL hU0 hT0 hR0
          hULS hUBS hTLS hTBS hRLS hRBS hQS
        obtain ⟨hU15,hT12,hR4,hEta,hTheta,hPhi,hULNext,hTLNext,hRLNext⟩ := hPoint
        have hSPrevious : e (s-1)=9+9*carry e (E-(s-1)) := by
          rw [hPredS]
          exact hE.1
        have hSLow : carry e s=carry e (E-(s-1)) := by
          rw [hPredS]
          exact hE.2
        have hSOutput : nextColumns e E s=9+6 := (heu s hSL).trans hU15
        have hES := matched_e_step e E s 9 6 he (Nat.zero_lt_succ m) hSE heg
          (by decide) (by decide) hSPrevious hSLow hSOutput
        have hBetaS : carry e (E-s)≤1 :=
          carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)
        have hAliasesS := matched_aliases (e s) (carry e (E-s)) (carry e (s+1))
          6 hBetaS hES.1 hES.2
        have hHistoricalBoundary := one_back_boundary_or_room u E L s hEL hSE hUBS
        have hNotTen : e s≠10 := six_alias_not_ten (e s) (carry e (E-s)) hES.1
        have hRoom := room_after_non_ten_e e E s he hSE hEZero hNotTen
        have hTwoRoom : carry T 2=1 → s+2<E := by
          intro hTTwo
          have hNext := next_room_from_t_zero T E L (s+1) hEL hRoom hTheta hTTwo
          have hIndex : (s+1)+1=s+2 := two_successors s
          simpa only [hIndex] using hNext
        have hOriginal : u 1=7 → carry u 2=0 ∧ carry T 2=1 ∧ s+2<E := by
          intro hSecond
          have hBoth := hGuards hSecond
          exact ⟨hBoth.1,hBoth.2,hTwoRoom hBoth.2⟩
        exact Or.inr ⟨hSStrict,hSE,hU15,hT12,hR4,hQS,hEta,hTheta,hPhi,
          hULNext,hTLNext,hRLNext,hES.1,hES.2,hAliasesS,
          next_at_most_selected s selected hSStrict,hHistoricalBoundary,hRoom,hTwoRoom,hOriginal⟩


theorem selected_eight_three_seven_nine_ten_links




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
    SevenNineTenSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_four_return e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hkBefore hSeven
  have hReturn := hParent.2 hkBefore hSeven
  have hkThree : 3≤i+3 := three_below_offset i
  have hkStart : start≤i+3 := start_three_flat start i hStart
  exact physical_seven_four_nine_ten_links e u E L start (i+3) selected he hu hEL heg heu
    hU0 hT0 hR0 hFirst hkThree hkStart hReturn.1 hReturn.2.1 hSelectedL hExit hPrefix



end P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
