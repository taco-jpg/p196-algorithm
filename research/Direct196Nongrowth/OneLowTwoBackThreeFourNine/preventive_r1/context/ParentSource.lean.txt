import P196.Direct196Nongrowth.OneLowTwoBackEightDeparture

/-! SAME U3 continuation; all selected equality arms are retained.
Source candidate only, with no native or admission claim. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ThreeNextRows (x y z q eta theta phi : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=13 ∧ z=6 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=1)

def ThreeStrictRows (x y z eta theta phi : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=12 ∧ z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ eta=0 ∧ theta=1 ∧ phi=0)

def ThreeExitRows (x y z q eta theta phi : Nat) : Prop :=
  (x=6 ∧ y=12 ∧ z=4 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=6 ∧ y=12 ∧ z=5 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
  (x=6 ∧ y=13 ∧ z=6 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=1)

def ThreeAdvanceProfile (e u : Nat → Nat) (E L p : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=3 ∧ T p=6 ∧ R p=14 ∧ Q p=9 ∧ j<E ∧
  e p=3+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry u (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  ThreeNextRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  e j=(u j-3)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10

def ThreeSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  EightSelectedProgress e u E L start i selected ∧
  (i+1<selected →
    let p := i+1
    let j := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ThreeAdvanceProfile e u E L p ∧ j≤selected ∧ selected-j<selected-p ∧
    ((j<selected ∧ Q j=9 ∧
        ThreeStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
        (u j=6 → j+1=selected ∧ selected=E ∧
          u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10) ∧
        (u 1=7 → u j≠6)) ∨
     (j=selected ∧ ThreeExitRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))))))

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

private theorem departure_strict
    (x y z q eta theta phi : Nat)
    (h : DepartureRows x y z q eta theta phi) (hQ : q=9) :
    x=3 ∧ y=6 ∧ z=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h
  · exact h
  · omega
  · omega
  · omega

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

private theorem three_scalar
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    ThreeNextRows x y z q eta theta phi := by
  have hXRange : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hYRange : 9≤y ∧ y≤18 := by omega
  by_cases hYNine : y=9
  · have hT1 : theta=1 := by omega
    have hZ9 : z=9 := by simpa only [hYNine,hT1] using hZ
    have hP0 : phi=0 := by omega
    have hQ9 : q=9 := by simpa only [hZ9,hP0] using hQ
    have hX4 : x=4 := by omega
    have hE1 : eta=1 := by omega
    exact Or.inl ⟨hX4,hYNine,hZ9,hQ9,hE1,hT1,hP0⟩
  · have hYTen : 10≤y := by omega
    have hYL : y%10=y-10 := by omega
    have hYR : (y+theta)%10=y+theta-10 := by omega
    have hZLinear : z+20=2*y+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ9 : q=9 := by simpa only [hZNine,hP0] using hQ
      have hY14 : y=14 := by omega
      have hT1 : theta=1 := by omega
      have hX7 : x=7 := by omega
      have hE0 : eta=0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX7,hY14,hZNine,hQ9,hE0,hT1,hP0⟩))
    · have hZ8 : z≤8 := by omega
      have hZL : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hZR : (z+phi)%10=z+phi := Nat.mod_eq_of_lt (by omega)
      have hQLinear : q=2*z+1+phi := by rw [hZL,hZR] at hQ; omega
      rcases hCover with h9 | h10 | h11 | h14
      · have hz : z=4 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inl ⟨hx,hy,hz,h9,he,ht,hp⟩)
      · have hz : z=4 := by omega
        have hp : phi=1 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h10,he,ht,hp⟩)))
      · have hz : z=5 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=1 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h11,he,ht,hp⟩))))
      · have hz : z=6 := by omega
        have hp : phi=1 := by omega
        have hy : y=13 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hy,hz,h14,he,ht,hp⟩))))

private theorem three_range (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) : 4≤x ∧ x≤7 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem three_strict (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hQ : q=9) :
    ThreeStrictRows x y z eta theta phi := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · omega
  · omega
  · omega

private theorem three_selected (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : ThreeExitRows x y z q eta theta phi := by
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem three_six_fields (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hX : x=6) (hQ : q=9) :
    y=12 ∧ z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem zero_back_small
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 0=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : x≤1 := by
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hY9 : y≤9 := by omega
  by_cases hYNine : y=9
  · have hT0 : theta=0 := by omega
    have hZ9 : z=9 := by simpa only [hYNine,hT0] using hZ
    have hP0 : phi=0 := by omega
    have hQ18 : q=18 := by simpa only [hZ9,hP0] using hQ
    omega
  · have hY8 : y≤8 := by omega
    have hYL : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    have hYR : (y+theta)%10=y+theta := Nat.mod_eq_of_lt (by omega)
    have hZLinear : z=2*y+1+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ18 : q=18 := by simpa only [hZNine,hP0] using hQ
      omega
    · omega

private theorem zero_inner_boundary
    (x y z q : Nat) (hSmall : x≤1)
    (hY : y=x%10+x%10)
    (hZ : z=(y+1)%10+y%10)
    (hQ : q=z%10+z%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    x=1 ∧ y=2 ∧ z=5 ∧ q=10 := by
  have hXM : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [hXM] at hY
  have hY2 : y≤2 := by omega
  have hYM : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hYP : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  rw [hYM,hYP] at hZ
  have hZ5 : z≤5 := by omega
  have hZM : z%10=z := Nat.mod_eq_of_lt (by omega)
  rw [hZM] at hQ
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem growth_three_lower
    (value digit alpha beta : Nat) (hAlpha : alpha≤1)
    (hGrowth : value+10*alpha=digit+(3+9*alpha)+beta) : 2≤value := by omega

private theorem two_not_one (x : Nat) (hTwo : 2≤x) (hOne : x≤1) : False := by omega

private theorem three_offset (x : Nat) (hLower : 4≤x) (hUpper : x≤7) :
    1≤x-3 ∧ x-3≤8 ∧ x=3+(x-3) := by omega

private theorem equal_selected_not_before (i selected : Nat)
    (hEqual : i=selected) (hBefore : i+1<selected) : False := by omega

private theorem actual_zero_back_small
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i≤1 ∧
    ((carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0) →
      u i=1 ∧ T i=2 ∧ R i=5 ∧ Q i=10) := by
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
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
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
  rw [hIndex,hRL,Nat.add_zero] at hQF
  have hSmall := zero_back_small (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hSmall,?_⟩
  intro hZeros
  rcases hZeros with ⟨hEta0,hTheta0,hPhi0⟩
  rw [hEta0,Nat.add_zero] at hTF
  rw [hTheta0,Nat.add_zero] at hRF
  rw [hPhi0,Nat.add_zero] at hQF
  exact zero_inner_boundary (u i) (T i) (R i) (Q i) hSmall hTF hRF hQF hCover

private theorem six_tail_boundary
    (e u : Nat → Nat) (E L j selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hE : e j=3+9*carry e (E-j))
    (hUL : carry u (j+1)=0) (hUB : carry u (L-(j+1))=0)
    (hTL : carry (nextColumns u L) (j+1)=1)
    (hTB : carry (nextColumns u L) (L-(j+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (j+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(j+1))=0)
    (hNextLe : j+1≤selected) (hSelectedL : selected<L)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    j+1=selected ∧ selected=E ∧
    u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hNextL : j+1<L := Nat.lt_of_le_of_lt hNextLe hSelectedL
  have hSmall := actual_zero_back_small u L (j+1) hu hNextL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hEnd : j+1=E := by
    by_cases hInterior : j+1<E
    · have hGrowth := growth_identity e E (j+1) he heg (Nat.zero_lt_succ j) hInterior
      have hPred : (j+1)-1=j := by omega
      rw [heu (j+1) hNextL,hPred,hE] at hGrowth
      have hAlpha := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
      have hLower := growth_three_lower (u (j+1)) (output e (j+1))
        (carry e (E-j)) (carry e (E-(j+1))) hAlpha hGrowth
      exact False.elim (two_not_one (u (j+1)) hLower hSmall.1)
    · omega
  have hSelectedEnd : selected=E := by omega
  have hZeroIndex : L-((j+1)+1)=0 := by omega
  have hZeros : carry u (L-((j+1)+1))=0 ∧
      carry T (L-((j+1)+1))=0 ∧ carry R (L-((j+1)+1))=0 := by
    rw [hZeroIndex]
    exact ⟨rfl,rfl,rfl⟩
  exact ⟨hEnd.trans hSelectedEnd.symm,hSelectedEnd,hSmall.2 hZeros⟩

private theorem six_end_excluded_by_second
    (u : Nat → Nat) (E L j : Nat) (hu : Admissible L u)
    (hEL : L=E+1) (hEnd : j+1=E)
    (hSix : u j=6) (hSecond : u 1=7) : False := by
  have hjL : j<L := by omega
  have hIndex : L-1-j=1 := by omega
  have hMirror := hu.2.2.2.1 j hjL
  rw [hIndex,hSecond] at hMirror
  exact (by decide : (6 : Nat)≠7) (hSix.symm.trans hMirror)

theorem actual_low_zero_zero_one_back_zero_one_zero
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ThreeNextRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
    carry u (i+1)=u i/10 ∧
    carry T (i+1)=T i/10 ∧ carry R (i+1)=(R i+1)/10 := by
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
  rw [hIndex,hRL] at hQF
  have hRows := three_scalar (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  refine ⟨hRows,?_,?_,?_⟩
  · change (u i+carry u i)/10=u i/10
    rw [hUL,Nat.add_zero]
  · change (T i+carry T i)/10=T i/10
    rw [hTL,Nat.add_zero]
  · change (R i+carry R i)/10=(R i+1)/10
    rw [hRL]


theorem physical_three_advance
    (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hp : p<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hECurrent : e p=3+9*carry e (E-p))
    (hEMatched : carry e (p+1)=carry e (E-p))
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L p=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (p+1)=9 ∨ Q (p+1)=10 ∨ Q (p+1)=11 ∨ Q (p+1)=14) :
    ThreeAdvanceProfile e u E L p := by
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hpL : p<L := by omega
  have hjL : j<L := by omega
  have hCover : Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14 := Or.inl hNine
  obtain ⟨hRows,hU3,hULJ,hTLJ,hRLJ⟩ :=
    actual_low_zero_one_one_back_zero_zero_one u L p hu hpL
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨_hX,hT6,hR14,_hQ,hUBJ,hTBJ,hRBJ⟩ :=
    departure_strict (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) hRows hNine
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hNextRoom := room_from_zero_low_one_back T L j hTAdm hjL hT0 hTLJ hTBJ
  have hjE : j<E := by omega
  obtain ⟨hNextRows,hNextU,hNextT,hNextR⟩ :=
    actual_low_zero_zero_one_back_zero_one_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hNextCover
  have hRange := three_range (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hNextRows
  obtain ⟨hC1,hC8,hSum⟩ := three_offset (u j) hRange.1 hRange.2
  have hPred : j-1=p := by omega
  have hPrevious : e (j-1)=3+9*carry e (E-(j-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e j=carry e (E-(j-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E j=3+(u j-3) := (heu j hjL).trans hSum
  have hNextE := matched_e_step e E j 3 (u j-3) he (Nat.zero_lt_succ p) hjE heg
    hC1 hC8 hPrevious hLow hNext
  exact ⟨hU3,hT6,hR14,hNine,hjE,hECurrent,hEMatched,hULJ,hTLJ,hRLJ,
    hUBJ,hTBJ,hRBJ,hNextRows,hNextE.1,hNextE.2,hNextU,hNextT,hNextR⟩

theorem selected_eight_three_advance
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
    ThreeSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_departure e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hpBefore
  let p := i+1
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  rcases hParent with ⟨_,_,_,_,_,_,_,hCases⟩
  rcases hCases with ⟨hEqual,_⟩ | ⟨_hiBefore,_hpLe,hpE,_hOldRank,hDeparture,_hOldPosition⟩
  · exact False.elim (equal_selected_not_before i selected hEqual hpBefore)
  · rcases hDeparture with ⟨_,_,_,_,hUBP,hTBP,hRBP,hULP,hTLP,hRLP,_,_,_,_,_,_,hEP,hEMatch,_,_⟩
    have hpStart : start≤p := Nat.le_trans hStart (Nat.le_succ i)
    have hjStart : start≤j := Nat.le_trans hpStart (Nat.le_succ p)
    have hjLe : j≤selected := Nat.succ_le_of_lt hpBefore
    have hNineP : Q p=9 := hPrefix p hpStart hpBefore
    have hCoverJ : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      by_cases hEqual : j=selected
      · exact Or.inr (by simpa only [hEqual] using hExit)
      · exact Or.inl (hPrefix j hjStart (by omega))
    have hAdvance := physical_three_advance e u E L p he hu hEL heg heu hpE
      hU0 hT0 hR0 hULP hUBP hTLP hTBP hRLP hRBP hEP hEMatch hNineP hCoverJ
    have hFull := hAdvance
    rcases hAdvance with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows,hEJ,_hEJMatched,hOutU,hOutT,hOutR⟩
    have hRank : selected-j<selected-p := by omega
    refine ⟨hFull,hjLe,hRank,?_⟩
    by_cases hEqual : j=selected
    · have hAt : Q j=10 ∨ Q j=11 ∨ Q j=14 := by simpa only [hEqual] using hExit
      exact Or.inr ⟨hEqual,three_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAt⟩
    · have hjBefore : j<selected := by omega
      have hAt : Q j=9 := hPrefix j hjStart hjBefore
      have hStrict := three_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAt
      have hShort : u j=6 → j+1=selected ∧ selected=E ∧
          u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10 := by
        intro hSix
        obtain ⟨hT12,hR4,hUBNext,hTBNext,hRBNext⟩ :=
          three_six_fields (u j) (T j) (R j) (Q j)
            (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hSix hAt
        have hULNext : carry u (j+1)=0 := by
          have hAtU : carry u (j+1)=u j/10 := hOutU
          simpa only [hSix] using hAtU
        have hTLNext : carry T (j+1)=1 := by
          have hAtT : carry T (j+1)=T j/10 := hOutT
          simpa only [hT12] using hAtT
        have hRLNext : carry R (j+1)=0 := by
          have hAtR : carry R (j+1)=(R j+1)/10 := hOutR
          simpa only [hR4] using hAtR
        have hEThree : e j=3+9*carry e (E-j) := by
          have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ
          simpa only [hSix] using hAtE
        have hNextLe : j+1≤selected := Nat.succ_le_of_lt hjBefore
        have hNextStart : start≤j+1 := Nat.le_trans hjStart (Nat.le_succ j)
        have hNextCover : Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14 := by
          by_cases hNextEqual : j+1=selected
          · exact Or.inr (by simpa only [hNextEqual] using hExit)
          · exact Or.inl (hPrefix (j+1) hNextStart (by omega))
        exact six_tail_boundary e u E L j selected he hu hEL heg heu hU0 hT0 hR0
          hEThree hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hNextLe hSelectedL hNextCover
      have hExclude : u 1=7 → u j≠6 := by
        intro hSecond hSix
        have hBoundary := hShort hSix
        have hEnd : j+1=E := hBoundary.1.trans hBoundary.2.1
        exact six_end_excluded_by_second u E L j hu hEL hEnd hSix hSecond
      exact Or.inl ⟨hjBefore,hAt,hStrict,hShort,hExclude⟩


end P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
