import P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight

/-! The exact strict odd-eight successor returns to the same101/010 mask.
Matched E8/E17 supplies the lower bound; no future Q or room premise is added. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddOneZeroOnePoint (u : Nat → Nat) (L m : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u m=9 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  carry u (L-(m+1))=0 ∧ carry T (L-(m+1))=1 ∧ carry R (L-(m+1))=0 ∧
  carry u (m+1)=1 ∧ carry T (m+1)=0 ∧ carry R (m+1)=1

def OddEightIncoming (e u : Nat → Nat) (E L m : Nat) : Prop :=
  OddOneZeroOnePoint u L m ∧
  carry e (E-(m-1))≤1 ∧ carry e (E-m)≤1 ∧
  carry e (E-(m+1))≤1 ∧ carry e (m+1)≤1 ∧
  u m+carry e (E-(m-1))=output e m+8+carry e (E-m) ∧
  e m+carry e (E-m)=1+10*carry e (m+1) ∧
  e m=1+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  ((e m=1 ∧ carry e (E-m)=0 ∧ carry e (m+1)=0) ∨
    (e m=10 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1))

def OddOneTenFrame (e u : Nat → Nat) (E L m : Nat) : Prop :=
  e m=1+9*carry e (E-m) ∧ carry e (m+1)=carry e (E-m) ∧
  carry u (m+1)=1 ∧ carry u (L-(m+1))=0 ∧
  carry (nextColumns u L) (m+1)=0 ∧
  carry (nextColumns u L) (L-(m+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (m+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(m+1))=0

def OddEightNineProgress (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let j := i+1
  let k := j+1
  let m := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddEightFollowing e u E L i selected ∧
  k<selected ∧ m≤selected ∧ m<E ∧ m<selected ∧
  m+1≤selected ∧ m+1<E ∧
  selected-m<selected-i ∧
  u k=13 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧
  carry u m=1 ∧ carry T m=0 ∧ carry R m=1 ∧
  carry u (L-m)=0 ∧ carry T (L-m)=1 ∧ carry R (L-m)=0 ∧
  e k=8+9*carry e (E-k) ∧ carry e m=carry e (E-k) ∧
  OddEightIncoming e u E L m ∧ OddOneTenFrame e u E L m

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

private theorem after_two_ge (i : Nat) : i≤(i+1)+1 := by omega

private theorem predecessor_successor (j : Nat) : (j+1)-1=j := by omega

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem zero_back_upper (x eta : Nat)
    (h : 0=(x+eta)/10) : x≤9 := by omega

private theorem quotient_one (v : Nat) (hLower : 10≤v) (hUpper : v≤19) :
    v/10=1 := by omega

private theorem t_bounds_below_nine (x t eta : Nat)
    (hLower : 7≤x) (hUpper : x≤8) (hEta : eta≤1)
    (hT : t=(x+1)+(x+eta)) : 15≤t ∧ t≤18 := by omega

private theorem sum_two_remainders (r t theta a b : Nat)
    (hR : r=a+b) (hA : a+10=t) (hB : b+10=t+theta) :
    r+20=2*t+theta := by omega

private theorem large_t_zero_r_back_impossible (t r theta : Nat)
    (hT : 15≤t) (hR : r≤9) (hBalance : r+20=2*t+theta) : False := by omega

private theorem zero_inner_at_nine (eta : Nat) (hEta : eta≤1)
    (h : 0=(9+eta)/10) : eta=0 := by omega

private theorem one_inner_at_nine (theta : Nat) (hTheta : theta≤1)
    (h : 1=(9+theta)/10) : theta=1 := by omega

private theorem lower_seven_same_mask
    (x t r q eta theta phi : Nat)
    (hLower : 7≤x) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hUB : 0=(x+eta)/10)
    (hTB : 1=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    x=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  have hXUpper : x≤9 := zero_back_upper x eta hUB
  have hRUpper : r≤9 := zero_back_upper r phi hRB
  have hXN : x=9 := by
    by_cases hEqual : x=9
    · exact hEqual
    · have hXSmall : x≤8 := by omega
      have hFirstMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      have hSecondMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
      have hTLinear : t=(x+1)+(x+eta) := by
        rw [hFirstMod,hSecondMod] at hT
        exact hT
      have hTBounds := t_bounds_below_nine x t eta hLower hXSmall hEta hTLinear
      have hTDiv : t/10=1 := quotient_one t (by omega) (by omega)
      have hTMod := Nat.mod_add_div t 10
      rw [hTDiv] at hTMod
      have hTModAt : t%10+10=t := hTMod
      have hSumMod := Nat.mod_add_div (t+theta) 10
      rw [hTB.symm] at hSumMod
      have hSumModAt : (t+theta)%10+10=t+theta := hSumMod
      have hRLinear : r+20=2*t+theta := sum_two_remainders r t theta
        (t%10) ((t+theta)%10) hR hTModAt hSumModAt
      exact False.elim (large_t_zero_r_back_impossible t r theta hTBounds.1 hRUpper hRLinear)
  have hEtaZero : eta=0 := zero_inner_at_nine eta hEta (by simpa only [hXN] using hUB)
  have hTNine : t=9 := calc
    t=(x+1)%10+(x+eta)%10 := hT
    _=9 := by rw [hXN,hEtaZero]
  have hThetaOne : theta=1 := one_inner_at_nine theta hTheta (by simpa only [hTNine] using hTB)
  have hRNine : r=9 := calc
    r=t%10+(t+theta)%10 := hR
    _=9 := by rw [hTNine,hThetaOne]
  have hPhiZero : phi=0 := zero_inner_at_nine phi hPhi (by simpa only [hRNine] using hRB)
  have hQNine : q=9 := calc
    q=(r+1)%10+(r+phi)%10 := hQ
    _=9 := by rw [hRNine,hPhiZero]
  exact ⟨hXN,hTNine,hRNine,hQNine,hEtaZero,hThetaOne,hPhiZero⟩

private theorem eight_previous_growth (value digit oldBack back : Nat)
    (hGrowth : value+10*oldBack=digit+(8+9*oldBack)+back) :
    value+oldBack=digit+8+back := by omega

private theorem eight_previous_lower (value digit oldBack back : Nat)
    (hOld : oldBack≤1) (hGrowth : value+oldBack=digit+8+back) :
    7≤value := by omega

private theorem one_aliases (a back lowNext : Nat) (hBack : back≤1)
    (hA : a=1+9*back) (hLow : lowNext=back) :
    (a=1 ∧ back=0 ∧ lowNext=0) ∨
    (a=10 ∧ back=1 ∧ lowNext=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by rw [hA,hZero],hZero,hLow.trans hZero⟩
  · exact Or.inr ⟨by rw [hA,hOne],hOne,hLow.trans hOne⟩

private theorem earlier_cursor_strict (i selected : Nat)
    (h : (i+1)+1<selected) : i+1<selected := by omega

private theorem next_cursor_rank (k selected : Nat)
    (h : k<selected) : selected-(k+1)<selected-k := by omega

private theorem eight_strict_row (x t r q eta theta phi : Nat)
    (hRows : OddEightNextRows x t r q eta theta phi) (hNine : q=9) :
    x=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases hRows with h1 | h2 | h3 | h4
  · exact h1
  · exact False.elim ((by decide : (9:Nat)≠10) (hNine.symm.trans h2.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠11) (hNine.symm.trans h3.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hNine.symm.trans h4.2.2.2.1))

private theorem incoming_supplies_same_mask_frame
    (e u : Nat → Nat) (E L m : Nat) (h : OddEightIncoming e u E L m) :
    OddOneTenFrame e u E L m := by
  obtain ⟨hPoint,_hOld,_hBack,_hInner,_hNext,_hGrowth,_hBalance,hValue,hMatched,_hAliases⟩ := h
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hPoint
  exact ⟨hValue,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩

theorem actual_low_one_zero_one_back_zero_one_zero
    (u : Nat → Nat) (L m : Nat) (hu : Admissible L u) (hm : m<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u m=1) (hUB : carry u (L-m)=0)
    (hTL : carry (nextColumns u L) m=0)
    (hTB : carry (nextColumns u L) (L-m)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) m=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-m)=0)
    (hLower : 7≤u m) : OddOneZeroOnePoint u L m := by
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
  have hEta := carry_bounded u L hu.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(m+1)) (Nat.sub_le L (m+1))
  have hUBack := back_equation u L m hu hm
  have hTBack := back_equation T L m hTAdm hm
  have hRBack := back_equation R L m hRAdm hm
  have hTLowAt : carry T m=0 := hTL
  have hTBackAt : carry T (L-m)=1 := hTB
  have hRLowAt : carry R m=1 := hRL
  have hRBackAt : carry R (L-m)=0 := hRB
  rw [hUB] at hUBack
  rw [hTBackAt] at hTBack
  rw [hRBackAt] at hRBack
  have hIndex : L-1-m=L-(m+1) := by omega
  have hTF := folded_emission_no_overflow u L m hm hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L m hm hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L m hm hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL] at hTF
  rw [hIndex,hTLowAt,Nat.add_zero] at hRF
  rw [hIndex,hRLowAt] at hQF
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hEtaZero,hThetaOne,hPhiZero⟩ :=
    lower_seven_same_mask (u m) (T m) (R m) (Q m)
      (carry u (L-(m+1))) (carry T (L-(m+1))) (carry R (L-(m+1)))
      hLower hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF
  refine ⟨hUNine,hTNine,hRNine,hQNine,hEtaZero,hThetaOne,hPhiZero,?_,?_,?_⟩
  · change (u m+carry u m)/10=1
    rw [hUNine,hUL]
  · change (T m+carry T m)/10=0
    rw [hTNine,hTLowAt]
  · change (R m+carry R m)/10=1
    rw [hRNine,hRLowAt]

theorem physical_eight_matched_same_mask_nine
    (e u : Nat → Nat) (E L m : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hm0 : 0<m) (hmE : m<E)
    (hPrevious : e (m-1)=8+9*carry e (E-(m-1)))
    (hLow : carry e m=carry e (E-(m-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u m=1) (hUB : carry u (L-m)=0)
    (hTL : carry (nextColumns u L) m=0)
    (hTB : carry (nextColumns u L) (L-m)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) m=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-m)=0) :
    OddEightIncoming e u E L m := by
  have hmL : m<L := Nat.lt_trans hmE (grown_width_lt E L hLE)
  have hOld := carry_bounded e E he.2.2.1 (E-(m-1)) (Nat.sub_le E (m-1))
  have hBack := carry_bounded e E he.2.2.1 (E-m) (Nat.sub_le E m)
  have hInner := carry_bounded e E he.2.2.1 (E-(m+1)) (Nat.sub_le E (m+1))
  have hNext := carry_bounded e E he.2.2.1 (m+1) (Nat.succ_le_of_lt hmE)
  have hGrowth := growth_identity e E m he heg hm0 hmE
  rw [heu m hmL,hPrevious] at hGrowth
  have hGrowthAt : u m+carry e (E-(m-1))=output e m+8+carry e (E-m) :=
    eight_previous_growth (u m) (output e m) (carry e (E-(m-1))) (carry e (E-m)) hGrowth
  have hLower : 7≤u m := eight_previous_lower (u m) (output e m)
    (carry e (E-(m-1))) (carry e (E-m)) hOld hGrowthAt
  have hPoint := actual_low_one_zero_one_back_zero_one_zero u L m hu hmL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hLower
  have hUNine : u m=9 := hPoint.1
  have hValue : u m=8+1 := hUNine
  have hColumn := column_equation e m
  rw [hLow] at hColumn
  have hBalance : e m+carry e (E-m)=1+10*carry e (m+1) :=
    matched_balance (e m) (u m) (carry e (E-(m-1))) (carry e (E-m))
      (carry e (m+1)) (output e m) 8 1 hColumn hGrowth hValue
  have hIncoming := matched_incoming e u E L m 8 1 he hLE heg heu hm0 hmE
    hPrevious hLow hValue (by decide) (by decide)
  have hAliases := one_aliases (e m) (carry e (E-m)) (carry e (m+1))
    hBack hIncoming.1 hIncoming.2
  exact ⟨hPoint,hOld,hBack,hInner,hNext,hGrowthAt,hBalance,hIncoming.1,hIncoming.2,hAliases⟩

theorem selected_odd_eight_nine_return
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
  (((let j := i+1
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
  (u (i+1)=8 → i+2<selected → OddEightNineProgress e u E L i selected) := by
  have hParent := selected_odd_seven_eight_following e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hEight hNextStrict
  let j := i+1
  let k := j+1
  let m := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hKStrict : k<selected := hNextStrict
  have hJStrict : j<selected := earlier_cursor_strict i selected hKStrict
  have hFollowing : OddEightFollowing e u E L i selected := hParent.2.2 hJStrict hEight
  have hFollowingCopy := hFollowing
  obtain ⟨_hJS,_hKLe,_hKE,hOldRank,_hUJ,_hTJ,_hRJ,_hQJ,
    _hULK,_hTLK,_hRLK,_hUBK,_hTBK,_hRBK,_hEJ,_hLowK,
    _hThirteen,hPoint,hECurrent,hCurrentMatched,_hAliases,_hPosition⟩ := hFollowingCopy
  have hQK : Q k=9 := hPrefix k (after_two_ge i) hKStrict
  have hPointAt : OddEightPoint u L k := hPoint
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := hPointAt
  have hRowsAt : OddEightNextRows (u k) (T k) (R k) (Q k)
      (carry u (L-m)) (carry T (L-m)) (carry R (L-m)) := hRows
  have hOutUAt : carry u m=u k/10 := hOutU
  have hOutTAt : carry T m=(T k+1)/10 := hOutT
  have hOutRAt : carry R m=(R k+1)/10 := hOutR
  have hEAt : e k=8+9*carry e (E-k) := hECurrent
  have hLowAt : carry e m=carry e (E-k) := hCurrentMatched
  obtain ⟨hUK,hTK,hRK,_hQK,hNextUB,hNextTB,hNextRB⟩ :=
    eight_strict_row (u k) (T k) (R k) (Q k)
      (carry u (L-m)) (carry T (L-m)) (carry R (L-m)) hRowsAt hQK
  have hNextUL : carry u m=1 := calc
    carry u m=u k/10 := hOutUAt
    _=1 := by rw [hUK]
  have hNextTL : carry T m=0 := calc
    carry T m=(T k+1)/10 := hOutTAt
    _=0 := by rw [hTK]
  have hNextRL : carry R m=1 := calc
    carry R m=(R k+1)/10 := hOutRAt
    _=1 := by rw [hRK]
  have hMLe : m≤selected := Nat.succ_le_of_lt hKStrict
  have hME : m<E := Nat.lt_of_le_of_lt hMLe hSelectedRoom
  have hM0 : 0<m := Nat.zero_lt_succ k
  have hPred : m-1=k := predecessor_successor k
  have hPreviousM : e (m-1)=8+9*carry e (E-(m-1)) := by
    rw [hPred]
    exact hEAt
  have hLowM : carry e m=carry e (E-(m-1)) := by
    rw [hPred]
    exact hLowAt
  have hIncoming := physical_eight_matched_same_mask_nine e u E L m
    he hu hEL heg heu hM0 hME hPreviousM hLowM hU0 hT0 hR0
    hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
  have hQM : Q m=9 := hIncoming.1.2.2.2.1
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hMStrict : m<selected := nine_before_selected Q m selected hMLe hQM hExitAt
  have hNextLe : m+1≤selected := Nat.succ_le_of_lt hMStrict
  have hNextE : m+1<E := Nat.lt_of_le_of_lt hNextLe hSelectedRoom
  have hRank : selected-m<selected-i :=
    Nat.lt_trans (next_cursor_rank k selected hKStrict) hOldRank
  have hFrame := incoming_supplies_same_mask_frame e u E L m hIncoming
  exact ⟨hFollowing,hKStrict,hMLe,hME,hMStrict,hNextLe,hNextE,hRank,
    hUK,hTK,hRK,hQK,hNextUL,hNextTL,hNextRL,hNextUB,hNextTB,hNextRB,
    hEAt,hLowAt,hIncoming,hFrame⟩


end P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
