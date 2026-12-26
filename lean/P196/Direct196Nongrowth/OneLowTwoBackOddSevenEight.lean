import P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine

/-! Two actual odd departures; preserve the admitted29-argument parent.
No future Q cover, extra room, T-low2 guard, native execution or orbit claim. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddSevenNextRows (x t r q eta theta phi : Nat) : Prop :=
  (x=7 ∧ t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=8 ∧ t=16 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=8 ∧ t=17 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
  (x=9 ∧ t=18 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0)

def OddEightNextRows (x t r q eta theta phi : Nat) : Prop :=
  (x=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=13 ∧ t=6 ∧ r=14 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
  (x=13 ∧ t=7 ∧ r=16 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1)

def OddSevenPoint (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddSevenNextRows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
  carry u (i+1)=u i/10 ∧
  carry T (i+1)=(T i+1)/10 ∧ carry R (i+1)=R i/10

def OddEightPoint (u : Nat → Nat) (L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddEightNextRows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
  carry u (i+1)=u i/10 ∧
  carry T (i+1)=(T i+1)/10 ∧ carry R (i+1)=(R i+1)/10

def OddSevenFollowing (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<selected ∧ k≤selected ∧ k<E ∧ selected-k<selected-i ∧
  u j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧
  carry u k=0 ∧ carry T k=1 ∧ carry R k=0 ∧
  carry u (L-k)=0 ∧ carry T (L-k)=1 ∧ carry R (L-k)=1 ∧
  e j=4+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  7≤u k ∧ u k≤9 ∧ OddSevenPoint u L k ∧
  e k=(u k-4)+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  ((k<selected ∧ Q k=9 ∧ (u k=7 ∨ u k=8)) ∨
    (k=selected ∧
      ((u k=8 ∧ Q k=10) ∨ (u k=8 ∧ Q k=11) ∨ (u k=9 ∧ Q k=14))))

def OddEightFollowing (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<selected ∧ k≤selected ∧ k<E ∧ selected-k<selected-i ∧
  u j=8 ∧ T j=17 ∧ R j=14 ∧ Q j=9 ∧
  carry u k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry u (L-k)=1 ∧ carry T (L-k)=0 ∧ carry R (L-k)=1 ∧
  e j=5+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  u k=13 ∧ OddEightPoint u L k ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  ((e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
    (e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)) ∧
  ((k<selected ∧ Q k=9) ∨
    (k=selected ∧ (Q k=10 ∨ Q k=11 ∨ Q k=14)))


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


private theorem odd_seven_rows (x t r q eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 0=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddSevenNextRows x t r q eta theta phi := by
  have hXEta : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hTLinear : t=2*x+eta := by rw [hXL,hXR] at hT; omega
  have hTRange : 9≤t ∧ t≤18 := by omega
  have hTTen : 10≤t := by
    by_cases hNine : t=9
    · have hTheta : theta=1 := by omega
      have hRZero : r=0 := by simpa only [hNine,hTheta] using hR
      omega
    · omega
  have hTL : (t+1)%10=t+1-10 := by omega
  have hTR : (t+theta)%10=t+theta-10 := by omega
  have hRLinear : r+20=2*t+1+theta := by rw [hTL,hTR] at hR; omega
  have hRRange : 9≤r ∧ r≤18 := by omega
  by_cases hRNine : r=9
  · have hPhi : phi=1 := by omega
    have hQ9 : q=9 := by simpa only [hRNine,hPhi] using hQ
    have hT14 : t=14 := by omega
    have hTheta : theta=0 := by omega
    have hX7 : x=7 := by omega
    have hEta : eta=0 := by omega
    exact Or.inl ⟨hX7,hT14,hRNine,hQ9,hEta,hTheta,hPhi⟩
  · have hRTen : 10≤r := by omega
    have hRL : r%10=r-10 := by omega
    have hRR : (r+phi)%10=r+phi-10 := by omega
    have hQLinear : q+20=2*r+phi := by rw [hRL,hRR] at hQ; omega
    rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
    · have hR14 : r=14 := by omega
      have hPhi1 : phi=1 := by omega
      have hT16 : t=16 := by omega
      have hTheta1 : theta=1 := by omega
      have hX8 : x=8 := by omega
      have hEta0 : eta=0 := by omega
      exact Or.inr (Or.inl ⟨hX8,hT16,hR14,hQ9,hEta0,hTheta1,hPhi1⟩)
    · have hR15 : r=15 := by omega
      have hPhi0 : phi=0 := by omega
      have hT17 : t=17 := by omega
      have hTheta0 : theta=0 := by omega
      have hX8 : x=8 := by omega
      have hEta1 : eta=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX8,hT17,hR15,hQ10,hEta1,hTheta0,hPhi0⟩))
    · have hR15 : r=15 := by omega
      have hPhi1 : phi=1 := by omega
      have hT17 : t=17 := by omega
      have hTheta0 : theta=0 := by omega
      have hX8 : x=8 := by omega
      have hEta1 : eta=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX8,hT17,hR15,hQ11,hEta1,hTheta0,hPhi1⟩)))
    · have hR17 : r=17 := by omega
      have hPhi0 : phi=0 := by omega
      have hT18 : t=18 := by omega
      have hTheta0 : theta=0 := by omega
      have hX9 : x=9 := by omega
      have hEta0 : eta=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX9,hT18,hR17,hQ14,hEta0,hTheta0,hPhi0⟩)))

private theorem odd_eight_rows (x t r q eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddEightNextRows x t r q eta theta phi := by
  have hXRange : 9≤x ∧ x+eta≤19 := by omega
  have hTRange : t+theta≤9 := by omega
  have hRLower : 9≤r := by omega
  have hQNe : q≠0 := by rcases hCover with h | h | h | h <;> omega
  have hTNineFalse : t≠9 := by
    intro hNine
    have hTheta : theta=0 := by omega
    have hRNine : r=9 := by simpa only [hNine,hTheta] using hR
    have hPhi : phi=1 := by omega
    have hQZero : q=0 := by simpa only [hRNine,hPhi] using hQ
    exact hQNe hQZero
  have hXTen : 10≤x := by
    by_cases hNine : x=9
    · have hEta : eta=1 := by omega
      have hTNine : t=9 := by simpa only [hNine,hEta] using hT
      exact False.elim (hTNineFalse hTNine)
    · omega
  have hXL : x%10=x-10 := by omega
  have hXR : (x+eta)%10=x+eta-10 := by omega
  have hTLinear : t+20=2*x+eta := by rw [hXL,hXR] at hT; omega
  have hTUpper : t≤8 := by omega
  have hTL : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have hTR : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  have hRLinear : r=2*t+1+theta := by rw [hTL,hTR] at hR; omega
  have hRUpper : r≤18 := by omega
  have hRTen : 10≤r := by
    by_cases hNine : r=9
    · have hPhi : phi=1 := by omega
      have hQZero : q=0 := by simpa only [hNine,hPhi] using hQ
      exact False.elim (hQNe hQZero)
    · omega
  have hRL : (r+1)%10=r+1-10 := by omega
  have hRR : (r+phi)%10=r+phi-10 := by omega
  have hQLinear : q+20=2*r+1+phi := by rw [hRL,hRR] at hQ; omega
  rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
  · have hR14 : r=14 := by omega
    have hPhi0 : phi=0 := by omega
    have hT6 : t=6 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta0 : eta=0 := by omega
    exact Or.inl ⟨hX13,hT6,hR14,hQ9,hEta0,hTheta1,hPhi0⟩
  · have hR14 : r=14 := by omega
    have hPhi1 : phi=1 := by omega
    have hT6 : t=6 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta0 : eta=0 := by omega
    exact Or.inr (Or.inl ⟨hX13,hT6,hR14,hQ10,hEta0,hTheta1,hPhi1⟩)
  · have hR15 : r=15 := by omega
    have hPhi0 : phi=0 := by omega
    have hT7 : t=7 := by omega
    have hTheta0 : theta=0 := by omega
    have hX13 : x=13 := by omega
    have hEta1 : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hX13,hT7,hR15,hQ11,hEta1,hTheta0,hPhi0⟩))
  · have hR16 : r=16 := by omega
    have hPhi1 : phi=1 := by omega
    have hT7 : t=7 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta1 : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hX13,hT7,hR16,hQ14,hEta1,hTheta1,hPhi1⟩))

private theorem four_seven_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=7) :
    t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem four_eight_strict_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=8) (hQ : q=9) :
    t=17 ∧ r=14 ∧ eta=1 ∧ theta=0 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem seven_bounds (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) : 7≤x ∧ x≤9 := by
  rcases hRows with h | h | h | h | h <;> omega

private theorem seven_strict_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) (hQ : q=9) :
    x=7 ∨ x=8 := by
  rcases hRows with h | h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
  · omega
  · omega
  · omega

private theorem seven_exit_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) :
    (x=8 ∧ q=10) ∨ (x=8 ∧ q=11) ∨ (x=9 ∧ q=14) := by
  rcases hRows with h | h | h | h | h
  · rcases hQ with hQ | hQ | hQ <;> omega
  · rcases hQ with hQ | hQ | hQ <;> omega
  · exact Or.inl ⟨h.1,h.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)

private theorem eight_value (x t r q eta theta phi : Nat)
    (hRows : OddEightNextRows x t r q eta theta phi) : x=13 := by
  rcases hRows with h | h | h | h <;> exact h.1

private theorem seven_offset (x : Nat) (hLower : 7≤x) (hUpper : x≤9) :
    x=4+(x-4) ∧ 1≤x-4 ∧ x-4≤8 := by omega

private theorem grown_width_lt (E L : Nat) (h : L=E+1) : E<L := by omega

private theorem after_two_ge (i : Nat) : i≤(i+1)+1 := by omega

private theorem successor_rank (i selected : Nat) (h : i+1<selected) :
    selected-((i+1)+1)<selected-i := by omega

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

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem eight_aliases (a back lowNext : Nat) (hBack : back≤1)
    (hA : a=8+9*back) (hLow : lowNext=back) :
    (a=8 ∧ back=0 ∧ lowNext=0) ∨ (a=17 ∧ back=1 ∧ lowNext=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩


theorem actual_low_zero_one_zero_back_zero_one_one
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    OddSevenPoint u L i := by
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
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=1 := hTB
  have hRLow : carry R i=0 := hRL
  have hRBack : carry R (L-i)=1 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow,Nat.add_zero] at hQF
  have hCoverAt : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := hCover
  have hRows := odd_seven_rows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  · change (T i+carry T i)/10=(T i+1)/10
    rw [hTLow]
  · change (R i+carry R i)/10=R i/10
    rw [hRLow,Nat.add_zero]

theorem actual_low_zero_one_one_back_one_zero_one
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    OddEightPoint u L i := by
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
  have hTLow : carry T i=1 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRLow : carry R i=1 := hRL
  have hRBack : carry R (L-i)=1 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow] at hQF
  have hCoverAt : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := hCover
  have hRows := odd_eight_rows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  · change (T i+carry T i)/10=(T i+1)/10
    rw [hTLow]
  · change (R i+carry R i)/10=(R i+1)/10
    rw [hRLow]


theorem selected_odd_seven_eight_following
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
  ((let j := i+1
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
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected) := by
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hParent := selected_odd_four_four_nine e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  have hFollowing : FourFollowing e u E L i := hParent.1.2.1
  obtain ⟨_hECurrent,_hCurrentMatched,_hJE,hRows,hEJ,hEMatched,hOutU,hOutT,hOutR⟩ := hFollowing
  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) := hRows
  have hEJAt : e j=(u j-3)+9*carry e (E-j) := hEJ
  have hMatchedAt : carry e k=carry e (E-j) := hEMatched
  have hOutUAt : carry u k=u j/10 := hOutU
  have hOutTAt : carry T k=T j/10 := hOutT
  have hOutRAt : carry R k=R j/10 := hOutR
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hPrefixAt : ∀ n, i≤n → n<selected → Q n=9 := hPrefix
  have hJLe : j≤selected := Nat.succ_le_of_lt hBefore
  have hIK : i≤k := after_two_ge i
  have hELt : E<L := grown_width_lt E L hEL
  have hPred : k-1=j := predecessor_successor j
  refine ⟨hParent,?_,?_⟩
  · intro hSeven
    have hSevenAt : u j=7 := hSeven
    obtain ⟨hTJ,hRJ,hQJ,hUBK,hTBK,hRBK⟩ := four_seven_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hSevenAt
    have hJStrict : j<selected := nine_before_selected Q j selected hJLe hQJ hExitAt
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hSevenAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=0 := calc
      carry R k=R j/10 := hOutRAt
      _=0 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_zero_back_zero_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hBounds := seven_bounds (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFour : e j=4+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=4+9*carry e (E-j) := by rw [hSevenAt]
    have hPreviousK : e (k-1)=4+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFour
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hOffset := seven_offset (u k) hBounds.1 hBounds.2
    have hIncoming := matched_incoming e u E L k 4 (u k-4)
      he hEL heg heu hK0 hKE hPreviousK hLowK hOffset.1 hOffset.2.1 hOffset.2.2
    have hPosition :
        (k<selected ∧ Q k=9 ∧ (u k=7 ∨ u k=8)) ∨
        (k=selected ∧
          ((u k=8 ∧ Q k=10) ∨ (u k=8 ∧ Q k=11) ∨ (u k=9 ∧ Q k=14))) := by
      by_cases hEqual : k=selected
      · have hAt : Q k=10 ∨ Q k=11 ∨ Q k=14 := by
          simpa only [hEqual] using hExitAt
        exact Or.inr ⟨hEqual,seven_exit_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        have hNine : Q k=9 := hPrefixAt k hIK hStrict
        exact Or.inl ⟨hStrict,hNine,seven_strict_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hNine⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hSevenAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFour,hMatchedAt,hBounds.1,hBounds.2,hPoint,hIncoming.1,hIncoming.2,hPosition⟩
  · intro hBeforeEight hEight
    have hJStrict : j<selected := hBeforeEight
    have hEightAt : u j=8 := hEight
    have hIJ : i≤j := Nat.le_succ i
    have hQJ : Q j=9 := hPrefixAt j hIJ hJStrict
    obtain ⟨hTJ,hRJ,hUBK,hTBK,hRBK⟩ := four_eight_strict_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hEightAt hQJ
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hEightAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=1 := calc
      carry R k=R j/10 := hOutRAt
      _=1 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_one_back_one_zero_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hThirteen : u k=13 := eight_value (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFive : e j=5+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=5+9*carry e (E-j) := by rw [hEightAt]
    have hPreviousK : e (k-1)=5+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFive
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hIncoming := matched_incoming e u E L k 5 8
      he hEL heg heu hK0 hKE hPreviousK hLowK hThirteen (by decide) (by decide)
    have hBackBound := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
    have hAliases := eight_aliases (e k) (carry e (E-k)) (carry e (k+1))
      hBackBound hIncoming.1 hIncoming.2
    have hPosition : (k<selected ∧ Q k=9) ∨
        (k=selected ∧ (Q k=10 ∨ Q k=11 ∨ Q k=14)) := by
      by_cases hEqual : k=selected
      · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExitAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        exact Or.inl ⟨hStrict,hPrefixAt k hIK hStrict⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hEightAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFive,hMatchedAt,hThirteen,hPoint,hIncoming.1,hIncoming.2,hAliases,hPosition⟩


end P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
