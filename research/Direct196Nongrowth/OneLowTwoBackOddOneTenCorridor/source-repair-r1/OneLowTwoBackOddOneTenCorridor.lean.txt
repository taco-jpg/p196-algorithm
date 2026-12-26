import P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn

/-! Finite same101/010-mask departure after matched E1/E10.
The actual Q cover is retained; lower7 is never assumed for this predecessor. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddOneTenRows (x t r q eta theta phi : Nat) : Prop :=
  (x=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=5 ∧ t=12 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=5 ∧ t=12 ∧ r=4 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
  (x=5 ∧ t=12 ∧ r=5 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ t=13 ∧ r=6 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0)

def OddOneTenStrictDepartures (x t r eta theta phi : Nat) : Prop :=
  (x=4 ∧ t=9 ∧ r=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=5 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=6 ∧ t=14 ∧ r=9 ∧ eta=1 ∧ theta=1 ∧ phi=0)

def OddOneTenSelectedDepartures (x t r q eta theta phi : Nat) : Prop :=
  (x=5 ∧ t=12 ∧ r=4 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
  (x=5 ∧ t=12 ∧ r=5 ∧ q=11 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ t=13 ∧ r=6 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=1)

def OddOneTenPoint (u : Nat → Nat) (L p : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddOneTenRows (u p) (T p) (R p) (Q p)
    (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) ∧
  carry u (p+1)=(u p+1)/10 ∧ carry T (p+1)=T p/10 ∧
  carry R (p+1)=(R p+1)/10

def OddMatchedCases (value back low base : Nat) : Prop :=
  (value=base ∧ back=0 ∧ low=0) ∨
  (value=base+9 ∧ back=1 ∧ low=1)

def OddOneTenIncoming (e u : Nat → Nat) (E L p : Nat) : Prop :=
  OddOneTenPoint u L p ∧ 4≤u p ∧ u p≤9 ∧
  carry e (E-(p-1))≤1 ∧ carry e (E-p)≤1 ∧
  carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
  u p+carry e (E-(p-1))=output e p+1+carry e (E-p) ∧
  e p+carry e (E-p)=(u p-1)+10*carry e (p+1) ∧
  e p=(u p-1)+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
  (u p=4 → OddMatchedCases (e p) (carry e (E-p)) (carry e (p+1)) 3) ∧
  (u p=5 → OddMatchedCases (e p) (carry e (E-p)) (carry e (p+1)) 4) ∧
  (u p=6 → OddMatchedCases (e p) (carry e (E-p)) (carry e (p+1)) 5) ∧
  (u p=9 → OddMatchedCases (e p) (carry e (E-p)) (carry e (p+1)) 8)

def OddOneTenPairRecord (e u : Nat → Nat) (E L selected b : Nat) : Prop :=
  OddOneTenFrame e u E L b ∧ b+2<selected ∧
  OddOneTenIncoming e u E L (b+1) ∧ u (b+1)=9 ∧
  OddEightIncoming e u E L (b+2) ∧ OddOneTenFrame e u E L (b+2)

def OddOneTenStop (e u : Nat → Nat) (E L b selected count : Nat) : Prop :=
  let stop := (b+2*count)+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddOneTenFrame e u E L (b+2*count) ∧
  stop≤selected ∧ stop<E ∧ u stop≠9 ∧
  OddOneTenIncoming e u E L stop ∧
  (∀ s, s<count → OddOneTenPairRecord e u E L selected (b+2*s)) ∧
  (∀ j, b<j → j<stop → OddOneZeroOnePoint u L j) ∧
  ((stop<selected ∧ Q stop=9 ∧
      OddOneTenStrictDepartures (u stop) (T stop) (R stop)
        (carry u (L-(stop+1))) (carry T (L-(stop+1))) (carry R (L-(stop+1)))) ∨
   (stop=selected ∧
      OddOneTenSelectedDepartures (u stop) (T stop) (R stop) (Q stop)
        (carry u (L-(stop+1))) (carry T (L-(stop+1))) (carry R (L-(stop+1)))))

def OddOneTenCorridor (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let m := ((i+1)+1)+1
  OddEightNineProgress e u E L i selected ∧
  ∃ count, OddOneTenStop e u E L m selected count ∧
    selected-((m+2*count)+1)<selected-i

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

private theorem sum_two_remainders (r t theta a b : Nat)
    (hR : r=a+b) (hA : a+10=t) (hB : b+10=t+theta) :
    r+20=2*t+theta := by omega

private theorem zero_inner_at_nine (eta : Nat) (hEta : eta≤1)
    (h : 0=(9+eta)/10) : eta=0 := by omega

private theorem one_inner_at_nine (theta : Nat) (hTheta : theta≤1)
    (h : 1=(9+theta)/10) : theta=1 := by omega

private theorem incoming_supplies_same_mask_frame
    (e u : Nat → Nat) (E L m : Nat) (h : OddEightIncoming e u E L m) :
    OddOneTenFrame e u E L m := by
  obtain ⟨hPoint,_hOld,_hBack,_hInner,_hNext,_hGrowth,_hBalance,hValue,hMatched,_hAliases⟩ := h
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hPoint
  exact ⟨hValue,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem exit_not_nine (v : Nat)
    (h : v=10 ∨ v=11 ∨ v=14) : v≠9 := by
  omega

private theorem rank_drops_two (selected k d : Nat)
    (hSize : selected-(k+1)=d) (hNext : k+3≤selected) :
    selected-((k+2)+1)<d := by
  omega

private theorem shifted_pair_index (k n : Nat) :
    k+2*(n+1)=(k+2)+2*n := by
  omega

private theorem advance_start (start k : Nat)
    (h : start≤k+1) : start≤(k+2)+1 := by
  omega

private theorem previous_pair_before_selected (k selected : Nat)
    (h : k+3≤selected) : k+2<selected := by
  omega

private theorem strictly_before (p selected : Nat)
    (h : p≤selected) (hne : p≠selected) : p<selected := by
  omega

private theorem beyond_two_columns (k j : Nat)
    (hj : k<j) (hFirst : j≠k+1) (hSecond : j≠k+2) :
    k+2<j := by
  omega

private theorem empty_initial_interval (k j : Nat)
    (hLower : k<j) (hUpper : j<k+1) : False := by
  omega

private theorem two_nine_columns_before_selected (Q : Nat → Nat)
    (p selected : Nat) (hBefore : p≤selected)
    (hExit : Q selected≠9) (hFirst : Q p=9)
    (hSecond : Q (p+1)=9) : p+2≤selected := by
  have hFirstNe : p≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hFirst
  have hSecondNe : p+1≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hSecond
  omega

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem small_t_nine (x t eta : Nat)
    (hEta : eta≤1) (hT : t=2*x+1+eta) (hNine : t=9) :
    x=4 ∧ eta=0 := by omega

private theorem small_r_nine (x t r eta theta : Nat)
    (hEta : eta≤1) (hTheta : theta≤1)
    (hT : t=2*x+1+eta) (hR : r+20=2*t+theta) (hNine : r=9) :
    x=6 ∧ t=14 ∧ eta=1 ∧ theta=1 := by omega

private theorem small_linear_covered_rows (x t r q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hT : t=2*x+1+eta) (hR : r+20=2*t+theta)
    (hQ : q=2*r+1+phi)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddOneTenRows x t r q eta theta phi := by
  rcases hCover with h9 | h10 | h11 | h14
  · have hCase : x=5 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=0 := by omega
    obtain ⟨hx,ht,hr,he,hth,hp⟩ := hCase
    exact Or.inr (Or.inl ⟨hx,ht,hr,h9,he,hth,hp⟩)
  · have hCase : x=5 ∧ t=12 ∧ r=4 ∧ eta=1 ∧ theta=0 ∧ phi=1 := by omega
    obtain ⟨hx,ht,hr,he,hth,hp⟩ := hCase
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h10,he,hth,hp⟩)))
  · have hCase : x=5 ∧ t=12 ∧ r=5 ∧ eta=1 ∧ theta=1 ∧ phi=0 := by omega
    obtain ⟨hx,ht,hr,he,hth,hp⟩ := hCase
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h11,he,hth,hp⟩))))
  · have hCase : x=6 ∧ t=13 ∧ r=6 ∧ eta=0 ∧ theta=0 ∧ phi=1 := by omega
    obtain ⟨hx,ht,hr,he,hth,hp⟩ := hCase
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h14,he,hth,hp⟩)))))

private theorem small_same_mask_rows
    (x t r q eta theta phi : Nat)
    (hUpper : x≤6) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hTB : 1=(t+theta)/10) (hRB : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddOneTenRows x t r q eta theta phi := by
  have hFirstMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  have hSecondMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hTLinear : t=2*x+1+eta := by
    rw [hFirstMod,hSecondMod] at hT
    omega
  have hTBounds : 9≤t ∧ t≤14 := by omega
  by_cases hTNine : t=9
  · obtain ⟨hXFour,hEtaZero⟩ := small_t_nine x t eta hEta hTLinear hTNine
    have hThetaOne : theta=1 := one_inner_at_nine theta hTheta (by simpa only [hTNine] using hTB)
    have hRNine : r=9 := calc
      r=t%10+(t+theta)%10 := hR
      _=9 := by rw [hTNine,hThetaOne]
    have hPhiZero : phi=0 := zero_inner_at_nine phi hPhi (by simpa only [hRNine] using hRB)
    have hQNine : q=9 := calc
      q=(r+1)%10+(r+phi)%10 := hQ
      _=9 := by rw [hRNine,hPhiZero]
    exact Or.inl ⟨hXFour,hTNine,hRNine,hQNine,hEtaZero,hThetaOne,hPhiZero⟩
  · have hTLower : 10≤t := by omega
    have hTDiv : t/10=1 := quotient_one t hTLower (by omega)
    have hTMod := Nat.mod_add_div t 10
    rw [hTDiv] at hTMod
    have hTModAt : t%10+10=t := hTMod
    have hSumMod := Nat.mod_add_div (t+theta) 10
    rw [hTB.symm] at hSumMod
    have hSumModAt : (t+theta)%10+10=t+theta := hSumMod
    have hRLinear : r+20=2*t+theta := sum_two_remainders r t theta
      (t%10) ((t+theta)%10) hR hTModAt hSumModAt
    have hRUpper : r≤9 := zero_back_upper r phi hRB
    by_cases hRNine : r=9
    · obtain ⟨hXSix,hTFourteen,hEtaOne,hThetaOne⟩ :=
        small_r_nine x t r eta theta hEta hTheta hTLinear hRLinear hRNine
      have hPhiZero : phi=0 := zero_inner_at_nine phi hPhi (by simpa only [hRNine] using hRB)
      have hQNine : q=9 := calc
        q=(r+1)%10+(r+phi)%10 := hQ
        _=9 := by rw [hRNine,hPhiZero]
      exact Or.inr (Or.inr (Or.inl ⟨hXSix,hTFourteen,hRNine,hQNine,hEtaOne,hThetaOne,hPhiZero⟩))
    · have hRSmall : r≤8 := by omega
      have hRFirst : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
      have hRSecond : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
      have hQLinear : q=2*r+1+phi := by
        rw [hRFirst,hRSecond] at hQ
        omega
      exact small_linear_covered_rows x t r q eta theta phi
        hEta hTheta hPhi hTLinear hRLinear hQLinear hCover

private theorem one_previous_growth (value digit oldBack back : Nat)
    (hGrowth : value+10*oldBack=digit+(1+9*oldBack)+back) :
    value+oldBack=digit+1+back := by omega

private theorem one_offset_bounds (value : Nat) (hLower : 4≤value) (hUpper : value≤9) :
    value=1+(value-1) ∧ 1≤value-1 ∧ value-1≤8 := by omega

private theorem matched_cases (value back low base : Nat) (hBack : back≤1)
    (hValue : value=base+9*back) (hLow : low=back) :
    OddMatchedCases value back low base := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨by simpa only [h0,Nat.mul_zero,Nat.add_zero] using hValue,h0,hLow.trans h0⟩
  · exact Or.inr ⟨by simpa only [h1,Nat.mul_one] using hValue,h1,hLow.trans h1⟩

private theorem row_value_bounds (x t r q eta theta phi : Nat)
    (hRows : OddOneTenRows x t r q eta theta phi) : 4≤x ∧ x≤9 := by
  rcases hRows with h | h | h | h | h | h | h
  all_goals
    have hx := h.1
    constructor <;> omega

private theorem nine_row_fields (x t r q eta theta phi : Nat)
    (hRows : OddOneTenRows x t r q eta theta phi) (hNine : x=9) :
    t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact False.elim ((by decide : (9:Nat)≠4) (hNine.symm.trans h1.1))
  · exact False.elim ((by decide : (9:Nat)≠5) (hNine.symm.trans h2.1))
  · exact False.elim ((by decide : (9:Nat)≠6) (hNine.symm.trans h3.1))
  · exact False.elim ((by decide : (9:Nat)≠5) (hNine.symm.trans h4.1))
  · exact False.elim ((by decide : (9:Nat)≠5) (hNine.symm.trans h5.1))
  · exact False.elim ((by decide : (9:Nat)≠6) (hNine.symm.trans h6.1))
  · exact h7.2

private theorem strict_departure_rows (x t r q eta theta phi : Nat)
    (hRows : OddOneTenRows x t r q eta theta phi) (hQ : q=9) (hNotNine : x≠9) :
    OddOneTenStrictDepartures x t r eta theta phi := by
  rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h1
    exact Or.inl ⟨hx,ht,hr,he,hth,hp⟩
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h2
    exact Or.inr (Or.inl ⟨hx,ht,hr,he,hth,hp⟩)
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h3
    exact Or.inr (Or.inr ⟨hx,ht,hr,he,hth,hp⟩)
  · exact False.elim ((by decide : (9:Nat)≠10) (hQ.symm.trans h4.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠11) (hQ.symm.trans h5.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hQ.symm.trans h6.2.2.2.1))
  · exact False.elim (hNotNine h7.1)

private theorem selected_departure_rows (x t r q eta theta phi : Nat)
    (hRows : OddOneTenRows x t r q eta theta phi)
    (hExit : q=10 ∨ q=11 ∨ q=14) :
    OddOneTenSelectedDepartures x t r q eta theta phi := by
  have hNotNine := exit_not_nine q hExit
  rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact False.elim (hNotNine h1.2.2.2.1)
  · exact False.elim (hNotNine h2.2.2.2.1)
  · exact False.elim (hNotNine h3.2.2.2.1)
  · exact Or.inl h4
  · exact Or.inr (Or.inl h5)
  · exact Or.inr (Or.inr h6)
  · exact False.elim (hNotNine h7.2.2.2.1)

private theorem point_nine_exact (u : Nat → Nat) (L p : Nat)
    (hPoint : OddOneTenPoint u L p) (hNine : u p=9) :
    OddOneZeroOnePoint u L p := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := hPoint
  have hRowsAt : OddOneTenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) := hRows
  have hOutTAt : carry T (p+1)=T p/10 := hOutT
  have hOutRAt : carry R (p+1)=(R p+1)/10 := hOutR
  obtain ⟨hT,hR,hQ,he,hth,hp⟩ := nine_row_fields (u p) (T p) (R p) (Q p)
    (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) hRowsAt hNine
  refine ⟨hNine,hT,hR,hQ,he,hth,hp,?_,?_,?_⟩
  · calc
      carry u (p+1)=(u p+1)/10 := hOutU
      _=1 := by rw [hNine]
  · calc
      carry T (p+1)=T p/10 := hOutTAt
      _=0 := by rw [hT]
  · calc
      carry R (p+1)=(R p+1)/10 := hOutRAt
      _=1 := by rw [hR]

private theorem incoming_nine_eight (e u : Nat → Nat) (E L p : Nat)
    (hIncoming : OddOneTenIncoming e u E L p) (hNine : u p=9) :
    OddOneZeroOnePoint u L p ∧
    e p=8+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) := by
  obtain ⟨hPoint,_hLower,_hUpper,_hOld,_hBack,_hInner,_hNext,_hGrowth,_hBalance,
    hValue,hLow,_h4,_h5,_h6,_h9⟩ := hIncoming
  refine ⟨point_nine_exact u L p hPoint hNine,?_,hLow⟩
  calc
    e p=(u p-1)+9*carry e (E-p) := hValue
    _=8+9*carry e (E-p) := by rw [hNine]

private theorem returned_distance (i b selected count : Nat)
    (hStart : i<b+1) (hBefore : (b+2*count)+1≤selected) :
    selected-((b+2*count)+1)<selected-i := by omega

private theorem after_three_start (i : Nat) : i≤(((i+1)+1)+1)+1 := by omega

private theorem after_three_strict (i : Nat) : i<(((i+1)+1)+1)+1 := by omega

theorem actual_low_one_zero_one_back_zero_one_zero_covered
    (u : Nat → Nat) (L p : Nat) (hu : Admissible L u) (hp : p<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=1) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=0)
    (hTB : carry (nextColumns u L) (L-p)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14) :
    OddOneTenPoint u L p := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T p=0 := hTL
  have hTBackAt : carry T (L-p)=1 := hTB
  have hRLow : carry R p=1 := hRL
  have hRBackAt : carry R (L-p)=0 := hRB
  have hRows : OddOneTenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) := by
    by_cases hHigh : 7≤u p
    · have hNine := OneLowTwoBackOddEightNineReturn.actual_low_one_zero_one_back_zero_one_zero
        u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hHigh
      obtain ⟨hU,hT,hR,hQ,he,hth,hphi,_hUL,_hTL,_hRL⟩ := hNine
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hU,hT,hR,hQ,he,hth,hphi⟩)))))
    · have hSmall : u p≤6 := by omega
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
      have hEta := carry_bounded u L hu.2.2.1 (L-(p+1)) (Nat.sub_le L (p+1))
      have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(p+1)) (Nat.sub_le L (p+1))
      have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(p+1)) (Nat.sub_le L (p+1))
      have hTBack := back_equation T L p hTAdm hp
      have hRBack := back_equation R L p hRAdm hp
      rw [hTBackAt] at hTBack
      rw [hRBackAt] at hRBack
      have hIndex : L-1-p=L-(p+1) := by omega
      have hTF := folded_emission_no_overflow u L p hp hu.2.2.2.1 hU0
      have hRF := folded_emission_no_overflow T L p hp hTAdm.2.2.2.1 hTNG
      have hQF := folded_emission_no_overflow R L p hp hRAdm.2.2.2.1 hRNG
      rw [hIndex,hUL] at hTF
      rw [hIndex,hTLow,Nat.add_zero] at hRF
      rw [hIndex,hRLow] at hQF
      have hCoverAt : Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14 := hCover
      exact small_same_mask_rows (u p) (T p) (R p) (Q p)
        (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
        hSmall hEta hTheta hPhi hTBack hRBack hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u p+carry u p)/10=(u p+1)/10
    rw [hUL]
  · change (T p+carry T p)/10=T p/10
    rw [hTLow,Nat.add_zero]
  · change (R p+carry R p)/10=(R p+1)/10
    rw [hRLow]

theorem physical_one_ten_same_mask_incoming
    (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hp0 : 0<p) (hpE : p<E)
    (hPrevious : e (p-1)=1+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=1) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=0)
    (hTB : carry (nextColumns u L) (L-p)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14) :
    OddOneTenIncoming e u E L p := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hpL : p<L := Nat.lt_trans hpE (grown_width_lt E L hLE)
  have hPoint := actual_low_one_zero_one_back_zero_one_zero_covered u L p hu hpL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hRowsAt : OddOneTenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) := hPoint.1
  obtain ⟨hLower,hUpper⟩ := row_value_bounds (u p) (T p) (R p) (Q p)
    (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) hRowsAt
  obtain ⟨hValue,hC1,hC8⟩ := one_offset_bounds (u p) hLower hUpper
  have hOld := carry_bounded e E he.2.2.1 (E-(p-1)) (Nat.sub_le E (p-1))
  have hBack := carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le E p)
  have hInner := carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le E (p+1))
  have hNext := carry_bounded e E he.2.2.1 (p+1) (Nat.succ_le_of_lt hpE)
  have hGrowth := growth_identity e E p he heg hp0 hpE
  rw [heu p hpL,hPrevious] at hGrowth
  have hGrowthAt := one_previous_growth (u p) (output e p)
    (carry e (E-(p-1))) (carry e (E-p)) hGrowth
  have hColumn := column_equation e p
  rw [hLow] at hColumn
  have hBalance := matched_balance (e p) (u p) (carry e (E-(p-1)))
    (carry e (E-p)) (carry e (p+1)) (output e p) 1 (u p-1)
    hColumn hGrowth hValue
  have hIncoming := matched_incoming e u E L p 1 (u p-1) he hLE heg heu hp0 hpE
    hPrevious hLow hValue hC1 hC8
  refine ⟨hPoint,hLower,hUpper,hOld,hBack,hInner,hNext,hGrowthAt,hBalance,
    hIncoming.1,hIncoming.2,?_,?_,?_,?_⟩
  · intro hFour
    have hAt : e p=3+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hIncoming.1
      _=3+9*carry e (E-p) := by rw [hFour]
    exact matched_cases (e p) (carry e (E-p)) (carry e (p+1)) 3 hBack hAt hIncoming.2
  · intro hFive
    have hAt : e p=4+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hIncoming.1
      _=4+9*carry e (E-p) := by rw [hFive]
    exact matched_cases (e p) (carry e (E-p)) (carry e (p+1)) 4 hBack hAt hIncoming.2
  · intro hSix
    have hAt : e p=5+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hIncoming.1
      _=5+9*carry e (E-p) := by rw [hSix]
    exact matched_cases (e p) (carry e (E-p)) (carry e (p+1)) 5 hBack hAt hIncoming.2
  · intro hNine
    have hAt : e p=8+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hIncoming.1
      _=8+9*carry e (E-p) := by rw [hNine]
    exact matched_cases (e p) (carry e (E-p)) (carry e (p+1)) 8 hBack hAt hIncoming.2

theorem same_mask_paired_first_non_nine
    (e u : Nat → Nat) (E L b selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : OddOneTenFrame e u E L b)
    (hBefore : b+1≤selected) (hSelectedE : selected<E)
    (hPrefix : ∀ j, b+1≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    ∃ count, OddOneTenStop e u E L b selected count := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hExitNotNine : Q selected≠9 := exit_not_nine (Q selected) hExitAt
  have hgo : ∀ d c, selected-(c+1)=d →
      OddOneTenFrame e u E L c → c+1≤selected → b+1≤c+1 →
      ∃ count, OddOneTenStop e u E L c selected count := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro c hSize hAt hCursor hFrom
      have hpE : c+1<E := Nat.lt_of_le_of_lt hCursor hSelectedE
      have hAtCopy := hAt
      obtain ⟨hECurrent,hEMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hAtCopy
      have hPred : (c+1)-1=c := predecessor_successor c
      have hPrevious : e ((c+1)-1)=1+9*carry e (E-((c+1)-1)) := by
        rw [hPred]
        exact hECurrent
      have hLow : carry e (c+1)=carry e (E-((c+1)-1)) := by
        rw [hPred]
        exact hEMatched
      have hCover : Q (c+1)=9 ∨ Q (c+1)=10 ∨ Q (c+1)=11 ∨ Q (c+1)=14 :=
        same_selected_cover Q (b+1) (c+1) selected hFrom hCursor hPrefix hExitAt
      have hCurrent := physical_one_ten_same_mask_incoming e u E L (c+1)
        he hu hLE heg heu (Nat.zero_lt_succ c) hpE hPrevious hLow
        hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
      by_cases hNine : u (c+1)=9
      · obtain ⟨hFirst,hEFirst,hLowFirst⟩ := incoming_nine_eight e u E L (c+1) hCurrent hNine
        have hFirstQ : Q (c+1)=9 := hFirst.2.2.2.1
        have hFirstStrict : c+1<selected :=
          nine_before_selected Q (c+1) selected hCursor hFirstQ hExitAt
        have hSecondLe : c+2≤selected := Nat.succ_le_of_lt hFirstStrict
        have hSecondE : c+2<E := Nat.lt_of_le_of_lt hSecondLe hSelectedE
        have hFirstCopy := hFirst
        obtain ⟨_hU,_hT,_hR,_hQ,hNextUB,hNextTB,hNextRB,hNextUL,hNextTL,hNextRL⟩ := hFirstCopy
        have hPredSecond : (c+2)-1=c+1 := predecessor_successor (c+1)
        have hPreviousSecond : e ((c+2)-1)=8+9*carry e (E-((c+2)-1)) := by
          rw [hPredSecond]
          exact hEFirst
        have hLowSecond : carry e (c+2)=carry e (E-((c+2)-1)) := by
          rw [hPredSecond]
          exact hLowFirst
        have hSecond := OneLowTwoBackOddEightNineReturn.physical_eight_matched_same_mask_nine
          e u E L (c+2) he hu hLE heg heu (Nat.zero_lt_succ (c+1)) hSecondE
          hPreviousSecond hLowSecond hU0 hT0 hR0
          hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
        have hSecondPoint : OddOneZeroOnePoint u L (c+2) := hSecond.1
        have hSecondQ : Q (c+2)=9 := hSecondPoint.2.2.2.1
        have hNextFrame := incoming_supplies_same_mask_frame e u E L (c+2) hSecond
        have hNextBefore : c+3≤selected :=
          two_nine_columns_before_selected Q (c+1) selected hCursor
            hExitNotNine hFirstQ hSecondQ
        have hDrop : selected-((c+2)+1)<d := rank_drops_two selected c d hSize hNextBefore
        obtain ⟨count,hRest⟩ := ih (selected-((c+2)+1)) hDrop (c+2) rfl
          hNextFrame hNextBefore (advance_start (b+1) c hFrom)
        obtain ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNotNine,hFinalIncoming,
          hEarlierPairs,hEarlierPoints,hFinalPosition⟩ := hRest
        refine ⟨count+1,?_⟩
        unfold OddOneTenStop
        dsimp only
        rw [shifted_pair_index c count]
        refine ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNotNine,hFinalIncoming,?_,?_,hFinalPosition⟩
        · intro s hs
          cases s with
          | zero =>
            exact ⟨hAt,previous_pair_before_selected c selected hNextBefore,
              hCurrent,hNine,hSecond,hNextFrame⟩
          | succ s =>
            have hsn : s<count := Nat.lt_of_succ_lt_succ hs
            have hOld := hEarlierPairs s hsn
            simpa only [Nat.succ_eq_add_one,shifted_pair_index c s] using hOld
        · intro j hLower hUpper
          by_cases hFirstIndex : j=c+1
          · simpa only [hFirstIndex] using hFirst
          · by_cases hSecondIndex : j=c+2
            · simpa only [hSecondIndex] using hSecondPoint
            · exact hEarlierPoints j
                (beyond_two_columns c j hLower hFirstIndex hSecondIndex) hUpper
      · refine ⟨0,?_⟩
        change OddOneTenFrame e u E L c ∧ c+1≤selected ∧ c+1<E ∧
          u (c+1)≠9 ∧ OddOneTenIncoming e u E L (c+1) ∧
          (∀ s, s<0 → OddOneTenPairRecord e u E L selected (c+2*s)) ∧
          (∀ j, c<j → j<c+1 → OddOneZeroOnePoint u L j) ∧
          ((c+1<selected ∧ Q (c+1)=9 ∧
              OddOneTenStrictDepartures (u (c+1)) (T (c+1)) (R (c+1))
                (carry u (L-((c+1)+1))) (carry T (L-((c+1)+1))) (carry R (L-((c+1)+1)))) ∨
           (c+1=selected ∧
              OddOneTenSelectedDepartures (u (c+1)) (T (c+1)) (R (c+1)) (Q (c+1))
                (carry u (L-((c+1)+1))) (carry T (L-((c+1)+1))) (carry R (L-((c+1)+1)))))
        refine ⟨hAt,hCursor,hpE,hNine,hCurrent,?_,?_,?_⟩
        · intro s hs
          exact False.elim ((Nat.not_lt_zero s) hs)
        · intro j hLower hUpper
          exact False.elim (empty_initial_interval c j hLower hUpper)
        · have hRowsAt : OddOneTenRows (u (c+1)) (T (c+1)) (R (c+1)) (Q (c+1))
              (carry u (L-((c+1)+1))) (carry T (L-((c+1)+1))) (carry R (L-((c+1)+1))) := hCurrent.1.1
          by_cases hEqual : c+1=selected
          · have hExitCurrent : Q (c+1)=10 ∨ Q (c+1)=11 ∨ Q (c+1)=14 := by
              simpa only [hEqual] using hExitAt
            exact Or.inr ⟨hEqual,selected_departure_rows (u (c+1)) (T (c+1)) (R (c+1)) (Q (c+1))
              (carry u (L-((c+1)+1))) (carry T (L-((c+1)+1))) (carry R (L-((c+1)+1)))
              hRowsAt hExitCurrent⟩
          · have hStrict : c+1<selected := strictly_before (c+1) selected hCursor hEqual
            have hQCurrent : Q (c+1)=9 := hPrefix (c+1) hFrom hStrict
            exact Or.inl ⟨hStrict,hQCurrent,strict_departure_rows
              (u (c+1)) (T (c+1)) (R (c+1)) (Q (c+1))
              (carry u (L-((c+1)+1))) (carry T (L-((c+1)+1))) (carry R (L-((c+1)+1)))
              hRowsAt hQCurrent hNine⟩
  exact hgo (selected-(b+1)) b rfl hFrame hBefore (Nat.le_refl (b+1))

theorem selected_odd_eight_one_ten_corridor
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
  ((((let j := i+1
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
  (u (i+1)=8 → i+2<selected → OddOneTenCorridor e u E L i selected) := by
  have hParent := selected_odd_eight_nine_return e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hEight hNextStrict
  let m := ((i+1)+1)+1
  have hProgress : OddEightNineProgress e u E L i selected := hParent.2 hEight hNextStrict
  have hProgressCopy := hProgress
  obtain ⟨_hFollowing,_hKStrict,_hMLe,_hME,_hMStrict,hNextLe,_hNextE,_hRank,
    _hUK,_hTK,_hRK,_hQK,_hULM,_hTLM,_hRLM,_hUBM,_hTBM,_hRBM,
    _hEAt,_hLowAt,_hIncoming,hFrame⟩ := hProgressCopy
  have hAtFrame : OddOneTenFrame e u E L m := hFrame
  have hAtBefore : m+1≤selected := hNextLe
  have hAtPrefix : ∀ j, m+1≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9 := by
    intro j hj hStrict
    exact hPrefix j (Nat.le_trans (after_three_start i) hj) hStrict
  obtain ⟨count,hStop⟩ := same_mask_paired_first_non_nine e u E L m selected
    he hu hEL heg heu hU0 hT0 hR0 hAtFrame hAtBefore hSelectedRoom hAtPrefix hExit
  have hStopBefore : (m+2*count)+1≤selected := hStop.2.1
  have hDrop : selected-((m+2*count)+1)<selected-i :=
    returned_distance i m selected count (after_three_strict i) hStopBefore
  exact ⟨hProgress,count,hStop,hDrop⟩


end P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
