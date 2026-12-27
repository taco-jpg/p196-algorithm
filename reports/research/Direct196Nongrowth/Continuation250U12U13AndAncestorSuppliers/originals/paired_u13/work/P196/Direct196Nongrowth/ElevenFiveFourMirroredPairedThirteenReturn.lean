import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance

/- E-only U13 finite return at the SAME selected exit. The accepted P13 point and exact private helper bodies are reused; immediate selected equality is retained. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance

def ThirteenReturnSeed (u : Nat → Nat) (L q : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9 ∧
  carry u (L-(q+1))=0 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=0 ∧
  carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=1

def ThirteenReturnFour (e u : Nat → Nat) (E L r : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
  carry u (L-(r+1))=1 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=0 ∧
  carry u (r+1)=0 ∧ carry T (r+1)=1 ∧ carry R (r+1)=1 ∧
  e r=1+9*carry e (E-r) ∧ carry e (r+1)=carry e (E-r) ∧
  ((e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨
   (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1))

def PairedThirteenReturnProfile
    (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let q := p+1
  let r := q+1
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  e p=5+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧
  ((e p=5 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨
   (e p=14 ∧ carry e (E-p)=1 ∧ carry e q=1)) ∧
  q≤selected ∧
  ((q=selected ∧ (Q q=10 ∨ Q q=11 ∨ Q q=14)) ∨
   (q<selected ∧ r<selected ∧ r+1<E ∧ selected-r<selected-p ∧
    ThirteenReturnSeed u L q ∧
    e q=3+9*carry e (E-q) ∧ carry e r=carry e (E-q) ∧
    ((e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨
     (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1)) ∧
    ThirteenReturnFour e u E L r))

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

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

private theorem one_cut_nine_bit (b : Nat)
    (hb : b≤1) (hCut : 1=(9+b)/10) : b=1 := by
  omega

private theorem one_cut_lower (v b : Nat)
    (hb : b≤1) (hCut : 1=(v+b)/10) : 9≤v := by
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

private theorem thirteen_seed_scalar (x y z eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1) (hZUpper : z≤18)
    (hXBack : 0=(x+eta)/10) (hYBack : 1=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : 9=(z+1)%10+(z+phi)%10) :
    x=8 ∧ y=17 ∧ z=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  have hZLower := one_cut_lower z phi hPhi hZBack
  have hZLarge : 10≤z := by
    by_cases hNine : z=9
    · have hZCut := hZBack
      rw [hNine] at hZCut
      have hPhiOne := one_cut_nine_bit phi hPhi hZCut
      rw [hNine,hPhiOne] at hQ
      omega
    · omega
  have hZDiv : (z+1)/10=1 := by omega
  have hZLowRem := Nat.mod_add_div (z+1) 10
  have hZBackRem := Nat.mod_add_div (z+phi) 10
  rw [hZDiv] at hZLowRem
  rw [←hZBack] at hZBackRem
  have hZFourteen : z=14 := by omega
  have hPhiZero : phi=0 := by omega
  have hYLower := one_cut_lower y theta hTheta hYBack
  have hYLarge : 10≤y := by
    by_cases hNine : y=9
    · have hYCut := hYBack
      rw [hNine] at hYCut
      have hThetaOne := one_cut_nine_bit theta hTheta hYCut
      rw [hNine,hThetaOne] at hZ
      omega
    · omega
  have hYDiv : y/10=1 := by omega
  have hYLowRem := Nat.mod_add_div y 10
  have hYBackRem := Nat.mod_add_div (y+theta) 10
  rw [hYDiv] at hYLowRem
  rw [←hYBack] at hYBackRem
  have hYSeventeen : y=17 := by omega
  have hThetaZero : theta=0 := by omega
  have hXUpper := zero_cut_upper x eta hXBack
  have hXSmall : x≤8 := by
    by_cases hNine : x=9
    · have hXCut := hXBack
      rw [hNine] at hXCut
      have hEtaZero := zero_cut_nine_bit eta hXCut
      rw [hNine,hEtaZero] at hY
      omega
    · omega
  have hXLowMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  have hXBackMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  rw [hXLowMod,hXBackMod] at hY
  have hXEight : x=8 := by omega
  have hEtaZero : eta=0 := by omega
  exact ⟨hXEight,hYSeventeen,hZFourteen,hEtaZero,hThetaZero,hPhiZero⟩

private theorem zero_after_one (e epsilon : Nat)
    (hEquation : 0=(e+1)%10+(e+epsilon)/10) : e=9 := by
  have hDiv : (e+epsilon)/10=0 := by omega
  have hUpper : e≤9 := by omega
  by_cases hNine : e=9
  · exact hNine
  · have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hEquation
    omega

private theorem zero_low_nine_scalar (x y eta theta : Nat)
    (hLower : 9≤x)
    (hXBack : 0=(x+eta)/10) (hYBack : 0=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10) : False := by
  have hXUpper := zero_cut_upper x eta hXBack
  have hYUpper := zero_cut_upper y theta hYBack
  have hXNine : x=9 := by omega
  have hXCut := hXBack
  rw [hXNine] at hXCut
  have hEtaZero := zero_cut_nine_bit eta hXCut
  rw [hXNine,hEtaZero] at hY
  omega

private theorem physical_zero_low_nine_impossible
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=0)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hLower : 9≤u i) : False := by
  let T := nextColumns u L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hTB : carry T (L-i)=0 := hTBack
  have hUBq := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  rw [hUBack] at hUBq
  rw [hTB] at hTBq
  change 0=(u i+eta)/10 at hUBq
  change 0=(T i+theta)/10 at hTBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  rw [hind] at hTF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  rw [hULow,Nat.add_zero] at hTF
  exact zero_low_nine_scalar (u i) (T i) eta theta hLower hUBq hTBq hTF

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem matched_balance
    (value back nextCarry beta d c : Nat)
    (hGrowth : (d+c)+10*(nextCarry+beta)=value+(d+9*beta)+beta+back) :
    value+back=c+10*nextCarry := by
  omega

private theorem matched_aliases
    (value back low c : Nat) (hBack : back≤1)
    (hValue : value=c+9*back) (hLow : low=back) :
    (value=c ∧ back=0 ∧ low=0) ∨
      (value=c+9 ∧ back=1 ∧ low=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem physical_matched_incoming
    (e u : Nat → Nat) (E L i d c : Nat)
    (he : Admissible E e) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E) (hiL : i<L)
    (hPrevious : e (i-1)=d+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=d+c) (hC0 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  let beta := carry e (E-(i-1))
  let inner := carry e (E-(i+1))
  have hBeta : beta≤1 := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hInner : inner≤1 := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_equation e E i he hi0 hiE heg
  rw [heu i hiL,hValue,hPrevious,hLow] at hGrowth
  have hAt :
      (d+c)+10*(carry e (i+1)+beta)=
        e i+(d+9*beta)+beta+carry e (E-i) := hGrowth
  have hBalance := matched_balance (e i) (carry e (E-i)) (carry e (i+1))
    beta d c hAt
  have hBack := back_equation e E i he hiE
  have hNext : carry e (i+1)=(e i+beta)/10 := by
    change (e i+carry e i)/10=(e i+beta)/10
    rw [hLow]
  exact incoming_a_base (e i) beta inner (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hiE) hBeta hInner hC0 hC8 hBack hNext hBalance

private theorem thirteen_return_indices (E L p : Nat)
    (hEL : L=E+1) (hRoom : p+2<E) :
    p<E ∧ p<L ∧ p+1<E ∧ p+1<L ∧ (p+1)+1<E ∧ (p+1)+1<L := by
  omega

private theorem strict_successor_order (p selected : Nat)
    (hBefore : p<selected) : p+1≤selected := by
  omega

private theorem strict_when_unequal (q selected : Nat)
    (hOrder : q≤selected) (hUnequal : q≠selected) : q<selected := by
  omega

private theorem nine_precedes_exit (Q : Nat → Nat) (i selected : Nat)
    (hOrder : i≤selected) (hNine : Q i=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : i<selected := by
  have hNotEqual : i≠selected := by
    intro hEqual
    have hNineAt : Q selected=9 := by rw [← hEqual]; exact hNine
    rcases hExit with hTen | hEleven | hFourteen <;> omega
  omega

private theorem two_step_rank (selected p : Nat)
    (hBefore : (p+1)+1<selected) :
    selected-((p+1)+1)<selected-p := by
  omega

private theorem two_or_four_room
    (u : Nat → Nat) (E L r : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hrE : r<E) (hOne : u 1=7) (hRows : u r=2 ∨ u r=4) :
    r+1<E := by
  have hrL : r<L := by omega
  have hNotBoundary : r+1≠E := by
    intro hBoundary
    have hIndex : L-1-r=1 := by omega
    have hMirror := hu.2.2.2.1 r hrL
    rw [hIndex,hOne] at hMirror
    rcases hRows with hTwo | hFour <;> omega
  omega

private theorem grow_three_lower_two
    (value out back : Nat)
    (hGrowth : value=out+3+back) : 2≤value := by
  omega

private theorem grow_twelve_lower_two
    (value out back : Nat)
    (hGrowth : value+10=out+12+back) : 2≤value := by
  omega

private theorem grow_nine_lower_nine
    (value out back : Nat)
    (hGrowth : value=out+9+back) : 9≤value := by
  omega

private theorem grow_twelve_zero
    (out back : Nat) (hGrowth : 2+10=out+12+back) :
    0=out+back ∧ back=0 := by
  omega

private theorem grow_three_not_two
    (out back : Nat) (hGrowth : 2=out+3+back) : False := by
  omega

private theorem actual_thirteen_strict_seed
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hQ : nextColumns (nextColumns (nextColumns u L) L) L i=9) :
    ThirteenReturnSeed u L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTWidth : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos hU0
  have hRWidth : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos hTNG
  have hTAdm : Admissible L T := by
    have h := NormalizationBridge.admissible_next u L hu
    rw [hTWidth] at h
    exact h
  have hRAdm : Admissible L R := by
    have h := NormalizationBridge.admissible_next T L hTAdm
    rw [hRWidth] at h
    exact h
  have hTLow : carry T i=0 := hTL
  have hTBack : carry T (L-i)=1 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=1 := hRB
  have hQQAt : Q i=9 := hQ
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hUBq := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUB] at hUBq
  rw [hTBack] at hTBq
  rw [hRBack] at hRBq
  change 0=(u i+eta)/10 at hUBq
  change 1=(T i+theta)/10 at hTBq
  change 1=(R i+phi)/10 at hRBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hUL] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  rw [hQQAt,hRLow] at hQF
  have hSeed := thirteen_seed_scalar (u i) (T i) (R i) eta theta phi
    hEta hTheta hPhi (hRAdm.2.2.1 i hi) hUBq hTBq hRBq hTF hRF hQF
  obtain ⟨hUI,hTI,hRI,hUBNext,hTBNext,hRBNext⟩ := hSeed
  have hULNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUI,hUL]
  have hTLNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTI,hTLow]
  have hRLNext : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hRI,hRLow]
  exact ⟨hUI,hTI,hRI,hQQAt,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩

private theorem transfer_before_width (E L i : Nat)
    (hEL : L=E+1) (hi : i<E) : i<L := by
  omega

theorem physical_paired_thirteen_return
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 0<p) (hRoom : p+2<E) (hOne : u 1=7)
    (hPrevious : e (p-1)=8+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hThirteen : u p=13)
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, p<j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    PairedThirteenReturnProfile e u E L p selected := by
  let q := p+1
  let r := q+1
  let s := r+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hpE,hpL,hqE,hqL,hrE,hrL⟩ := thirteen_return_indices E L p hEL hRoom
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have hs0 : 0<s := Nat.zero_lt_succ r
  have hqPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hrPrevious : r-1=q := Nat.add_sub_cancel q 1
  have hsPrevious : s-1=r := Nat.add_sub_cancel r 1
  have hMatchedP := physical_matched_incoming e u E L p 8 5 he heg heu
    hp0 hpE hpL hPrevious hLow hThirteen (by decide) (by decide)
  have hPCases :
      (e p=5 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨
      (e p=14 ∧ carry e (E-p)=1 ∧ carry e q=1) :=
    matched_aliases (e p) (carry e (E-p)) (carry e q) 5
      (carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le _ _)) hMatchedP.1 hMatchedP.2
  have hQOrder : q≤selected := strict_successor_order p selected hBefore
  refine ⟨hMatchedP.1,hMatchedP.2,hPCases,hQOrder,?_⟩
  by_cases hEqual : q=selected
  · have hAtExit : Q q=10 ∨ Q q=11 ∨ Q q=14 := by
      rw [hEqual]
      exact hExit
    exact Or.inl ⟨hEqual,hAtExit⟩
  · have hQBefore : q<selected := strict_when_unequal q selected hQOrder hEqual
    have hQQ : Q q=9 := hRun q (Nat.lt_succ_self p) hQBefore
    have hSeed := actual_thirteen_strict_seed u L q hu hqL hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hQQ
    have hSeedCopy := hSeed
    obtain ⟨hUQ,_hTQ,_hRQ,_hQQAt,hUBR,hTBR,hRBR,hULR,hTLR,hRLR⟩ := hSeedCopy
    have hPreviousQ : e (q-1)=5+9*carry e (E-(q-1)) := by
      rw [hqPrevious]
      exact hMatchedP.1
    have hLowQ : carry e q=carry e (E-(q-1)) := by
      rw [hqPrevious]
      exact hMatchedP.2
    have hMatchedQ := physical_matched_incoming e u E L q 5 3 he heg heu
      hq0 hqE hqL hPreviousQ hLowQ hUQ (by decide) (by decide)
    have hQCases :
        (e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨
        (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1) :=
      matched_aliases (e q) (carry e (E-q)) (carry e r) 3
        (carry_bounded e E he.2.2.1 (E-q) (Nat.sub_le _ _)) hMatchedQ.1 hMatchedQ.2
    have hEGrowthR := growth_identity e E r he heg hr0 hrE
    rw [hrPrevious,heu r hrL] at hEGrowthR
    have hLowerR : 2≤u r := by
      rcases hQCases with ⟨hThree,hB0,_hL0⟩ | ⟨hTwelve,hB1,_hL1⟩
      · have hAt : u r=output e r+3+carry e (E-r) := by
          simpa only [hThree,hB0,Nat.mul_zero,Nat.add_zero] using hEGrowthR
        exact grow_three_lower_two (u r) (output e r) (carry e (E-r)) hAt
      · have hAt : u r+10=output e r+12+carry e (E-r) := by
          simpa only [hTwelve,hB1,Nat.mul_one] using hEGrowthR
        exact grow_twelve_lower_two (u r) (output e r) (carry e (E-r)) hAt
    have hRPoint := physical_low_zero_one_one_lower_two
      u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hLowerR
    obtain ⟨hRR,hQR,hTBS,hRBS,hULS,hRLS,hRCases⟩ := hRPoint
    have hRValues : u r=2 ∨ u r=4 := by
      rcases hRCases with hTwo | hFour
      · exact Or.inl hTwo.1
      · exact Or.inr hFour.1
    have hsE : s<E := two_or_four_room u E L r hu hEL hrE hOne hRValues
    have hsL : s<L := transfer_before_width E L s hEL hsE
    have hEBackR := back_equation e E r he hrE
    have hFour : u r=4 ∧ T r=9 ∧ carry u (L-s)=1 ∧ carry T s=1 := by
      rcases hRCases with ⟨hTwo,_hTFour,hUBS0,_hTLS0⟩ | hFour
      · rcases hQCases with ⟨hThree,hEBQ0,_hELR0⟩ | ⟨hTwelve,hEBQ1,hELR1⟩
        · have hAt : 2=output e r+3+carry e (E-r) := by
            simpa only [hTwo,hThree,hEBQ0,Nat.mul_zero,Nat.add_zero] using hEGrowthR
          exact False.elim (grow_three_not_two (output e r) (carry e (E-r)) hAt)
        · have hAt : 2+10=output e r+12+carry e (E-r) := by
            simpa only [hTwo,hTwelve,hEBQ1,Nat.mul_one] using hEGrowthR
          obtain ⟨hZeroSum,hEBR0⟩ := grow_twelve_zero (output e r) (carry e (E-r)) hAt
          have hZeroDigit : 0=(e r+1)%10+(e r+carry e (E-s))/10 := by
            change 0=(e r+carry e r)%10+carry e (E-r) at hZeroSum
            rw [hELR1,hEBackR] at hZeroSum
            exact hZeroSum
          have hERNine := zero_after_one (e r) (carry e (E-s)) hZeroDigit
          have hEGrowthS := growth_identity e E s he heg hs0 hsE
          rw [hsPrevious,heu s hsL,hERNine,hEBR0] at hEGrowthS
          have hAtS : u s=output e s+9+carry e (E-s) := by
            simpa only [Nat.mul_zero,Nat.add_zero] using hEGrowthS
          have hLowerS := grow_nine_lower_nine (u s) (output e s) (carry e (E-s)) hAtS
          exact False.elim (physical_zero_low_nine_impossible
            u L s hu hsL hU0 hULS hUBS0 hTBS hLowerS)
      · exact hFour
    obtain ⟨hUR,hTR,hUBS,hTLS⟩ := hFour
    have hPreviousR : e (r-1)=3+9*carry e (E-(r-1)) := by
      rw [hrPrevious]
      exact hMatchedQ.1
    have hLowR : carry e r=carry e (E-(r-1)) := by
      rw [hrPrevious]
      exact hMatchedQ.2
    have hMatchedR := physical_matched_incoming e u E L r 3 1 he heg heu
      hr0 hrE hrL hPreviousR hLowR hUR (by decide) (by decide)
    have hERCases :
        (e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0) ∨
        (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1) :=
      matched_aliases (e r) (carry e (E-r)) (carry e s) 1
        (carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le _ _)) hMatchedR.1 hMatchedR.2
    have hROrder : r≤selected := strict_successor_order q selected hQBefore
    have hRBefore : r<selected := nine_precedes_exit Q r selected hROrder hQR hExit
    have hRank : selected-r<selected-p := two_step_rank selected p hRBefore
    refine Or.inr ⟨hQBefore,hRBefore,hsE,hRank,hSeed,hMatchedQ.1,hMatchedQ.2,hQCases,?_⟩
    exact ⟨hUR,hTR,hRR,hQR,hUBS,hTBS,hRBS,hULS,hTLS,hRLS,
      hMatchedR.1,hMatchedR.2,hERCases⟩

#print axioms physical_paired_thirteen_return
end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn
