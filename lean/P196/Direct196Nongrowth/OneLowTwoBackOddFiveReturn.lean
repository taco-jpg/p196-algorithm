import P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures
import P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture

/-! The strict U5 stop returns to the SAME-selected finite boundary.
The p+1=selected arm is retained; the strict arm derives all room.
The copied scalar is used with an auxiliary expression, never with
the actual R-low-zero Q column as its R-low-one output. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddFiveReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
open P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddFiveReturnFrontier (e u : Nat → Nat) (E L start selected : Nat) : Prop :=
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ j b, start≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ Frame e u E L j b ∧
      u j≠9 ∧ (∀ k, start≤k → k<j → u k=9) ∧
      (u j=4 ∨ u j=6 ∨ u j=8) ∧
      (b=8 → u j=8) ∧ (j=selected → u j=8) ∧
      (j<selected → Q j=9) ∧
      BoundaryRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
      ((j<selected ∧ b=8 ∧ u j=8) ∨
       (j<selected ∧ b=1 ∧ u j=4) ∨
       (j=selected ∧ u j=8))

def OddFiveReturnPoint (u : Nat → Nat) (L k : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  R k=9 ∧ Q k=9 ∧
  carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=1 ∧ carry R (k+1)=0 ∧
  ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
   (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1))

def OddFiveStrictReturn (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let k := j+1
  let n := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalFollowing e u E L p selected ∧ j<selected ∧
  u j=10 ∧ T j=1 ∧ R j=4 ∧ Q j=9 ∧
  e j=6+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  carry u k=1 ∧ carry T k=0 ∧ carry R k=0 ∧
  carry u (L-k)=1 ∧ carry T (L-k)=1 ∧ carry R (L-k)=1 ∧
  k≤selected ∧ k<E ∧ OddFiveReturnPoint u L k ∧
  u k=14 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  e k=8+9*carry e (E-k) ∧ carry e n=carry e (E-k) ∧
  OddMatchedCases (e k) (carry e (E-k)) (carry e n) 8 ∧
  k<selected ∧ n≤selected ∧ n<E ∧ selected-n<selected-p ∧
  Frame e u E L n 8 ∧ OddFiveReturnFrontier e u E L n selected

def OddFiveTerminalProgress (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalFollowing e u E L p selected ∧
  (((p+1)=selected ∧ u (p+1)=11 ∧
      (Q (p+1)=10 ∨ Q (p+1)=11 ∨ Q (p+1)=14)) ∨
   OddFiveStrictReturn e u E L p selected)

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

private theorem grown_width_lt (E L : Nat) (h : L=E+1) : E<L := by omega

private theorem predecessor_successor (j : Nat) : (j+1)-1=j := by omega

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem matched_cases (value back low base : Nat) (hBack : back≤1)
    (hValue : value=base+9*back) (hLow : low=back) :
    OddMatchedCases value back low base := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨by simpa only [h0,Nat.mul_zero,Nat.add_zero] using hValue,h0,hLow.trans h0⟩
  · exact Or.inr ⟨by simpa only [h1,Nat.mul_one] using hValue,h1,hLow.trans h1⟩

private theorem mismatch_nine_upper (value digit beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10=digit+9+beta) : value≤9 := by omega

private theorem fourteen_not_upper_nine (x : Nat) (hLower : 14≤x) (hUpper : x≤9) :
    False := by omega

private theorem stop_after_start (i b count : Nat) (hStart : i<b) :
    i≤(b+2*count)+1 := by omega

private theorem original_start_before_m (i : Nat) : i<((i+1)+1)+1 := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem bounded_low_one_zero_one_scalar
    (x t r q eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hTB : 1=(t+theta)/10)
    (hR : r=t%10+(t+theta)%10)
    (hRB : 1=(r+phi)/10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    r=9 ∧ q=0 ∧ theta=1 ∧ phi=1 ∧
    ((x=14 ∧ t=9 ∧ eta=0) ∨ (x=16 ∧ t=14 ∧ eta=1)) := by
  have hxLower : 9≤x := by omega
  by_cases hNine : x=9
  · have hEtaOne : eta=1 := by omega
    rw [hNine,hEtaOne] at hT
    omega
  · have hxTen : 10≤x := by omega
    have hTLinear : t+20=2*x+1+eta := by omega
    have hTLower : 9≤t := by omega
    have hTUpper : t≤14 := by omega
    by_cases hTNine : t=9
    · have hTheta : theta=1 := by omega
      rw [hTNine,hTheta] at hR
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=14 := by omega
      have hEta : eta=0 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inl ⟨hX,hTNine,hEta⟩⟩
    · have hTTen : 10≤t := by omega
      have hRLinear : r+20=2*t+theta := by omega
      have hRLower : 9≤r := by omega
      have hTFourteen : t=14 := by omega
      have hTheta : theta=1 := by omega
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=16 := by omega
      have hEta : eta=1 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inr ⟨hX,hTFourteen,hEta⟩⟩

private theorem five_ten_row (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) (hx : x=10) :
    t=1 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 := by
  rcases h with h | h | h | h
  · exact h.2
  all_goals omega

private theorem six_previous_upper (value digit alpha beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(6+9*alpha)+beta) : value≤16 := by
  omega

private theorem six_sixteen_mismatch (a alpha back delta lowNext digit : Nat)
    (hA : a≤18) (hAlpha : alpha≤1) (hBackBound : back≤1)
    (hDelta : delta≤1) (hDigit : digit≤9)
    (hGrowth : 16+10*alpha=digit+(6+9*alpha)+back)
    (hColumn : digit+10*lowNext=a+alpha)
    (hBack : back=(a+delta)/10) :
    alpha=0 ∧ back=1 ∧ digit=9 ∧ a=9 ∧ lowNext=0 ∧ delta=1 := by
  have hAlphaZero : alpha=0 := by omega
  have hBackOne : back=1 := by omega
  have hDigitNine : digit=9 := by omega
  have hANine : a=9 := by omega
  have hLowZero : lowNext=0 := by omega
  rw [hANine] at hBack
  exact ⟨hAlphaZero,hBackOne,hDigitNine,hANine,hLowZero,by omega⟩

private theorem smaller_selected_distance (p n selected : Nat)
    (hPN : p<n) (hN : n≤selected) : selected-n<selected-p := by omega

private theorem following_five_of_successor
    (e u : Nat → Nat) (E L p selected : Nat)
    (h : OddTerminalSuccessor e u E L p selected) (hFive : u p=5) :
    OddFiveTerminalFollowing e u E L p selected := by
  obtain ⟨_hIncoming,_hStrict,_hLe,_hRoom,_hRank,hRows⟩ := h
  rcases hRows with hFour | hFiveRows | hSix
  · exact False.elim ((by decide : (5:Nat)≠4) (hFive.symm.trans hFour.1))
  · exact hFiveRows
  · exact False.elim ((by decide : (5:Nat)≠6) (hFive.symm.trans hSix.1))

theorem actual_low_one_zero_zero_back_one_one_one
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=0)
    (hTB : carry (nextColumns u L) (L-k)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) : OddFiveReturnPoint u L k := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTWidth : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hRWidth : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hTWidth] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hRWidth] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBack := back_equation u L k hu hkL
  have hTBack := back_equation T L k hTAdm hkL
  have hRBack := back_equation R L k hRAdm hkL
  have hTBAt : carry T (L-k)=1 := hTB
  have hRBAt : carry R (L-k)=1 := hRB
  rw [hUB] at hUBack
  rw [hTBAt] at hTBack
  rw [hRBAt] at hRBack
  have hind : L-1-k=L-(k+1) := by omega
  have hT := folded_emission_no_overflow u L k hkL hu.2.2.2.1 hU0
  have hR := folded_emission_no_overflow T L k hkL hTAdm.2.2.2.1 hTNG
  have hQ := folded_emission_no_overflow R L k hkL hRAdm.2.2.2.1 hRNG
  rw [hind] at hT hR hQ
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hT
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hR
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQ
  have hTLAt : carry T k=0 := hTL
  have hRLAt : carry R k=0 := hRL
  rw [hUL] at hT
  rw [hTLAt,Nat.add_zero] at hR
  rw [hRLAt,Nat.add_zero] at hQ
  have hRows := bounded_low_one_zero_one_scalar
    (u k) (T k) (R k) ((R k+1)%10+(R k+phi)%10) eta theta phi
    hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack rfl
  obtain ⟨hRNine,_hAuxZero,hThetaOne,hPhiOne,hCases⟩ := hRows
  have hQNine : Q k=9 := calc
    Q k=R k%10+(R k+phi)%10 := hQ
    _=9 := by rw [hRNine,hPhiOne]
  have hRNext : carry R (k+1)=0 := by
    change (R k+carry R k)/10=0
    rw [hRNine,hRLAt]
  have hUNext : carry u (k+1)=1 := by
    change (u k+carry u k)/10=1
    rw [hUL]
    rcases hCases with h | h <;> rw [h.1]
  change R k=9 ∧ Q k=9 ∧ _
  refine ⟨hRNine,hQNine,hThetaOne,hPhiOne,hUNext,hRNext,?_⟩
  rcases hCases with ⟨hX,hTValue,hEtaValue⟩ | ⟨hX,hTValue,hEtaValue⟩
  · have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTValue,hTLAt]
    exact Or.inl ⟨hX,hTValue,hEtaValue,hTNext⟩
  · have hTNext : carry T (k+1)=1 := by
      change (T k+carry T k)/10=1
      rw [hTValue,hTLAt]
    exact Or.inr ⟨hX,hTValue,hEtaValue,hTNext⟩

theorem physical_odd_five_terminal_return
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFollowing : OddFiveTerminalFollowing e u E L p selected)
    (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    OddFiveTerminalProgress e u E L p selected := by
  let j := p+1
  let k := j+1
  let n := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hPrefixAt : ∀ q, p≤q → q<selected → Q q=9 := hPrefix
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hCopy := hFollowing
  obtain ⟨_hUP,_hTP,_hRP,_hQP,_hEP,_hOldLow,_hULJ,_hTLJ,_hRLJ,
    _hUBJ,_hTBJ,_hRBJ,hPointJ,hEJ,hELowK,_hAliasesJ,hPosition⟩ := hCopy
  have hPositionAt : (j<selected ∧ Q j=9 ∧ u j=10) ∨
      (j=selected ∧ u j=11 ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) := hPosition
  change OddFiveTerminalFollowing e u E L p selected ∧ _
  refine ⟨hFollowing,?_⟩
  rcases hPositionAt with ⟨hJStrict,hQJ,hUJ⟩ | hSelected
  · have hkLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelectedRoom
    have hkL : k<L := Nat.lt_trans hkE (grown_width_lt E L hEL)
    have hk0 : 0<k := Nat.zero_lt_succ j
    have hPointJCopy := hPointJ
    obtain ⟨hRowsJ,hOutUJ,hOutTJ,hOutRJ⟩ := hPointJCopy
    have hRowsJAt : OddFiveTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hRowsJ
    obtain ⟨hTJ,hRJ,_hQJAgain,hEtaJ,hThetaJ,hPhiJ⟩ :=
      five_ten_row (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRowsJAt hUJ
    have hOutTJAt : carry T (j+1)=(T j+1)/10 := hOutTJ
    have hOutRJAt : carry R (j+1)=R j/10 := hOutRJ
    have hULK : carry u k=1 := calc
      carry u k=u j/10 := hOutUJ
      _=1 := by rw [hUJ]
    have hTLK : carry T k=0 := calc
      carry T k=(T j+1)/10 := hOutTJAt
      _=0 := by rw [hTJ]
    have hRLK : carry R k=0 := calc
      carry R k=R j/10 := hOutRJAt
      _=0 := by rw [hRJ]
    have hUBK : carry u (L-k)=1 := hEtaJ
    have hTBK : carry T (L-k)=1 := hThetaJ
    have hRBK : carry R (L-k)=1 := hPhiJ
    have hPreviousAt : e j=6+9*carry e (E-j) := calc
      e j=(u j-4)+9*carry e (E-j) := hEJ
      _=6+9*carry e (E-j) := by rw [hUJ]
    have hPrevious : e (k-1)=6+9*carry e (E-(k-1)) := by
      simpa only [k,predecessor_successor] using hPreviousAt
    have hCurrentLow : carry e k=carry e (E-(k-1)) := by
      simpa only [k,predecessor_successor] using hELowK
    have hGrowth := growth_identity e E k he heg hk0 hkE
    rw [heu k hkL,hPrevious] at hGrowth
    have hBackBound := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
    have hOutput := output_bounded e k
    have hUpper := six_previous_upper (u k) (output e k)
      (carry e (E-(k-1))) (carry e (E-k)) hOutput hBackBound hGrowth
    have hPointK := actual_low_one_zero_zero_back_one_one_one u L k hu hkL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper
    have hPointKCopy := hPointK
    obtain ⟨hRK,hQK,hThetaK,hPhiK,hULN,hRLN,hCasesK⟩ := hPointKCopy
    have hQKAt : Q k=9 := hQK
    have hKStrict : k<selected := nine_before_selected Q k selected hkLe hQKAt hExitAt
    have hnLe : n≤selected := Nat.succ_le_of_lt hKStrict
    have hnE : n<E := Nat.lt_of_le_of_lt hnLe hSelectedRoom
    have hnL : n<L := Nat.lt_trans hnE (grown_width_lt E L hEL)
    have hn0 : 0<n := Nat.zero_lt_succ k
    have hReturnCase : u k=14 ∧ T k=9 ∧
        carry u (L-(k+1))=0 ∧ carry T (k+1)=0 := by
      rcases hCasesK with hFourteen | hSixteen
      · exact hFourteen
      · have hUKSixteen : u k=16 := hSixteen.1
        have hEtaOne : carry u (L-(k+1))=1 := hSixteen.2.2.1
        have hOldBack := carry_bounded e E he.2.2.1 (E-(k-1)) (Nat.sub_le _ _)
        have hInner := carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
        have hColumn := column_equation e k
        rw [hCurrentLow] at hColumn
        have hEBack := back_equation e E k he hkE
        rw [hUKSixteen] at hGrowth
        obtain ⟨_hOldZero,hBackOne,_hDigitNine,hENine,_hNextZero,_hInnerOne⟩ :=
          six_sixteen_mismatch (e k) (carry e (E-(k-1))) (carry e (E-k))
            (carry e (E-(k+1))) (carry e (k+1)) (output e k)
            (he.2.2.1 k hkE) hOldBack hBackBound hInner hOutput hGrowth hColumn hEBack
        have hPrevNine : e (n-1)=9 := by
          simpa only [n,predecessor_successor] using hENine
        have hPrevBack : carry e (E-(n-1))=1 := by
          simpa only [n,predecessor_successor] using hBackOne
        have hNextGrowth := growth_identity e E n he heg hn0 hnE
        rw [heu n hnL,hPrevNine,hPrevBack,Nat.mul_one] at hNextGrowth
        have hNextBack := carry_bounded e E he.2.2.1 (E-n) (Nat.sub_le _ _)
        have hSmall := mismatch_nine_upper (u n) (output e n) (carry e (E-n))
          (output_bounded e n) hNextBack hNextGrowth
        have hLarge := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
          u L n hu hnL hU0 hULN hEtaOne hThetaK
        exact False.elim (fourteen_not_upper_nine (u n) hLarge hSmall)
    obtain ⟨hUK,hTK,hEtaK,hTLN⟩ := hReturnCase
    have hMatch := matched_incoming e u E L k 6 8 he hEL heg heu hk0 hkE
      hPrevious hCurrentLow hUK (by decide) (by decide)
    have hAliases := matched_cases (e k) (carry e (E-k)) (carry e (k+1))
      8 hBackBound hMatch.1 hMatch.2
    have hFramePrevious : e (n-1)=8+9*carry e (E-(n-1)) := by
      simpa only [n,predecessor_successor] using hMatch.1
    have hFrameLow : carry e n=carry e (E-(n-1)) := by
      simpa only [n,predecessor_successor] using hMatch.2
    have hFrame : Frame e u E L n 8 :=
      ⟨hFramePrevious,hFrameLow,hULN,hEtaK,hTLN,hThetaK,hRLN,hPhiK⟩
    have hPN : p<n :=
      Nat.lt_trans (Nat.lt_succ_self p)
        (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self k))
    have hRank := smaller_selected_distance p n selected hPN hnLe
    have hBefore : ∀ q, n≤q → q<selected → Q q=9 := by
      intro q hNQ hQSelected
      exact hPrefixAt q (Nat.le_trans (Nat.le_of_lt hPN) hNQ) hQSelected
    have hFrontier : OddFiveReturnFrontier e u E L n selected :=
      OneLowTwoBackFirstDeparture.first_non_nine_reduced e u E L n selected
        he hu hEL heg heu hn0 hnLe hSelectedRoom hU0 hT0 hR0 hFrame hBefore hExitAt
    apply Or.inr
    exact ⟨hFollowing,hJStrict,hUJ,hTJ,hRJ,hQJ,hPreviousAt,hELowK,
      hULK,hTLK,hRLK,hUBK,hTBK,hRBK,hkLe,hkE,hPointK,hUK,hTK,hRK,hQKAt,
      hEtaK,hThetaK,hPhiK,hMatch.1,hMatch.2,hAliases,hKStrict,hnLe,hnE,hRank,hFrame,hFrontier⟩
  · exact Or.inl hSelected

theorem selected_odd_five_terminal_return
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

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
  ((((((let j := i+1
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
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddEightNineProgress e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddOneTenCorridor e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → OddTerminalSuccessor e u E L p selected)) ∧
  (u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → u p=5 → OddFiveTerminalProgress e u E L p selected) := by
  have hParent := selected_odd_one_ten_terminal_departures e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hEight hNextStrict
  let m := ((i+1)+1)+1
  change ∀ count, OddOneTenStop e u E L m selected count →
    ((m+2*count)+1)<selected → u ((m+2*count)+1)=5 →
    OddFiveTerminalProgress e u E L ((m+2*count)+1) selected
  intro count hStop hStrict hFive
  let p := (m+2*count)+1
  have hSuccessor : OddTerminalSuccessor e u E L p selected :=
    hParent.2 hEight hNextStrict count hStop hStrict
  have hFollowing := following_five_of_successor e u E L p selected hSuccessor hFive
  have hStart : i≤p := stop_after_start i m count (original_start_before_m i)
  have hAtPrefix : ∀ q, p≤q → q<selected →
      nextColumns (nextColumns (nextColumns u L) L) L q=9 := by
    intro q hPQ hQSelected
    exact hPrefix q (Nat.le_trans hStart hPQ) hQSelected
  exact physical_odd_five_terminal_return e u E L p selected
    he hu hEL heg heu hU0 hT0 hR0 hFollowing hSelectedRoom hAtPrefix hExit


end P196.Direct196Nongrowth.OneLowTwoBackOddFiveReturn
