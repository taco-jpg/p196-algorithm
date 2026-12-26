import P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary

/-! Exact U8 departure from the one-low/two-back boundary.
No native result is asserted by this source artifact. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def DepartureRows
    (x y z q eta theta phi : Nat) : Prop :=
  (x=3 ∧ y=6 ∧ z=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=3 ∧ y=6 ∧ z=14 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=3 ∧ y=7 ∧ z=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
    (x=3 ∧ y=7 ∧ z=16 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1)

def DepartureSelectedRows
    (x y z q eta theta phi : Nat) : Prop :=
  (x=3 ∧ y=6 ∧ z=14 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=3 ∧ y=7 ∧ z=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=0) ∨
    (x=3 ∧ y=7 ∧ z=16 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=1)

def CurrentSelectedRows
    (x y z q eta theta phi : Nat) : Prop :=
  (x=8 ∧ y=17 ∧ z=15 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=8 ∧ y=17 ∧ z=15 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=8 ∧ y=18 ∧ z=17 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=0)

def EightAncestor
    (e : Nat → Nat) (E i : Nat) : Prop :=
  (e i=0 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
    (e i=9 ∧ carry e (E-i)=1 ∧ carry e (E-(i+1))=1 ∧ carry e (i+1)=1 ∧
      e (i-1)=17 ∧ carry e (E-(i-1))=1 ∧ carry e i=1)

def EightDepartureProfile
    (e u : Nat → Nat) (E L i : Nat) : Prop :=
  let k := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u i=8 ∧ T i=17 ∧ R i=14 ∧ Q i=9 ∧
  carry u (L-k)=0 ∧ carry T (L-k)=0 ∧ carry R (L-k)=1 ∧
  carry u k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  EightAncestor e E i ∧
  DepartureRows (u k) (T k) (R k) (Q k)
    (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) ∧
  u k=3 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  e k=3+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  ((e k=3 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
   (e k=12 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)) ∧
  (e i=9 → e k=12 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)

def EightSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  let k := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  EightAncestor e E i ∧
  BoundaryRows (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
  carry u (i+1)=(u i+1)/10 ∧ carry T (i+1)=T i/10 ∧ carry R (i+1)=R i/10 ∧
  (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
  (∀ j, start≤j → j<selected → Q j=9) ∧
  ((i=selected ∧ CurrentSelectedRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))) ∨
   (i<selected ∧ k≤selected ∧ k<E ∧ selected-k<selected-i ∧
    EightDepartureProfile e u E L i ∧
    ((k<selected ∧ u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧
        carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=0) ∨
     (k=selected ∧ DepartureSelectedRows (u k) (T k) (R k) (Q k)
        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))))))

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

private theorem departure_scalar
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 0=(y+theta)/10)
    (hZB : 1=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    DepartureRows x y z q eta theta phi := by
  have hX9 : x≤9 := by omega
  have hXR : x+eta<10 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXRMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt hXR
  have hYLinear : y=2*x+eta := by rw [hXL,hXRMod] at hY; omega
  have hY9 : y≤9 := by omega
  by_cases hYNine : y=9
  · have hT0 : theta=0 := by omega
    have hZ9 : z=9 := by simpa only [hYNine,hT0] using hZ
    have hP1 : phi=1 := by omega
    have hQ0 : q=0 := by simpa only [hZ9,hP1] using hQ
    omega
  · have hY8 : y≤8 := by omega
    have hYL : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    have hYR : (y+theta)%10=y+theta := Nat.mod_eq_of_lt (by omega)
    have hZLinear : z=2*y+1+theta := by rw [hYL,hYR] at hZ; omega
    have hZRange : 9≤z ∧ z≤18 := by omega
    by_cases hZNine : z=9
    · have hP1 : phi=1 := by omega
      have hQ0 : q=0 := by simpa only [hZNine,hP1] using hQ
      omega
    · have hZ10 : 10≤z := by omega
      have hZL : (z+1)%10=z+1-10 := by omega
      have hZR : (z+phi)%10=z+phi-10 := by omega
      have hQLinear : q+20=2*z+1+phi := by rw [hZL,hZR] at hQ; omega
      rcases hCover with h9 | h10 | h11 | h14
      · have hz : z=14 := by omega
        have hp : phi=0 := by omega
        have hy : y=6 := by omega
        have ht : theta=1 := by omega
        have hx : x=3 := by omega
        have he : eta=0 := by omega
        exact Or.inl ⟨hx,hy,hz,h9,he,ht,hp⟩
      · have hz : z=14 := by omega
        have hp : phi=1 := by omega
        have hy : y=6 := by omega
        have ht : theta=1 := by omega
        have hx : x=3 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inl ⟨hx,hy,hz,h10,he,ht,hp⟩)
      · have hz : z=15 := by omega
        have hp : phi=0 := by omega
        have hy : y=7 := by omega
        have ht : theta=0 := by omega
        have hx : x=3 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h11,he,ht,hp⟩))
      · have hz : z=16 := by omega
        have hp : phi=1 := by omega
        have hy : y=7 := by omega
        have ht : theta=1 := by omega
        have hx : x=3 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨hx,hy,hz,h14,he,ht,hp⟩))

private theorem departure_values
    (x y z q eta theta phi : Nat)
    (h : DepartureRows x y z q eta theta phi) :
    x=3 ∧ y≤7 ∧ 14≤z ∧ z≤16 := by
  rcases h with h | h | h | h <;> omega

private theorem departure_strict
    (x y z q eta theta phi : Nat)
    (h : DepartureRows x y z q eta theta phi) (hQ : q=9) :
    x=3 ∧ y=6 ∧ z=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h
  · exact h
  · omega
  · omega
  · omega

private theorem departure_selected
    (x y z q eta theta phi : Nat)
    (h : DepartureRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) :
    DepartureSelectedRows x y z q eta theta phi := by
  rcases h with h | h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem zero_balance_cases
    (x alpha delta back low : Nat)
    (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBackBound : back≤1) (hLowBound : low≤1)
    (hBack : back=(x+delta)/10) (hLow : low=(x+alpha)/10)
    (hBalance : x+back=10*low) :
    (x=0 ∧ back=0 ∧ low=0) ∨
    (x=9 ∧ back=1 ∧ delta=1 ∧ low=1 ∧ alpha=1) := by
  have hCases : low=0 ∨ low=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,by omega,hZero⟩
  · have hX : x=9 := by omega
    have hB : back=1 := by omega
    have hD : delta=1 := by omega
    have hA : alpha=1 := by omega
    exact Or.inr ⟨hX,hB,hD,hOne,hA⟩

private theorem eight_ancestor
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8) :
    EightAncestor e E i := by
  have hiL : i<L := by omega
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hEight,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hMatched] at hColumn
  have hBalance : e i+carry e (E-i)=10*carry e (i+1) := by omega
  have hAlpha := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hBackBound := carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hLowBound := carry_bounded e E he.2.2.1 (i+1) (by omega)
  have hBack := back_equation e E i he hi
  have hLow : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hMatched]
  have hCases := zero_balance_cases (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1))
    hAlpha hDelta hBackBound hLowBound hBack hLow hBalance
  rcases hCases with h | ⟨hX,hB,hD,hLowOne,hA⟩
  · exact Or.inl h
  · have hPreviousSeventeen : e (i-1)=17 := by simpa only [hA] using hPrevious
    have hCurrentLow : carry e i=1 := hMatched.trans hA
    exact Or.inr ⟨hX,hB,hD,hLowOne,hPreviousSeventeen,hA,hCurrentLow⟩

private theorem ancestor_matched_zero
    (e : Nat → Nat) (E i : Nat) (h : EightAncestor e E i) :
    e i=0+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    (e i=9 → carry e (E-(i+1))=1) := by
  rcases h with ⟨hE,hB,hLow⟩ | ⟨hE,hB,hInner,hLow,_,_,_⟩
  · refine ⟨?_,hLow.trans hB.symm,?_⟩
    · rw [hE,hB]
    · intro hNine
      omega
  · refine ⟨?_,hLow.trans hB.symm,?_⟩
    · rw [hE,hB]
    · intro _
      exact hInner

private theorem first_one_r_low_one
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 0<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hFirst : u 0=1) :
    carry (nextColumns (nextColumns u L) L) 1=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hUInner := carry_bounded u L hu.2.2.1 (L-1) (Nat.sub_le _ _)
  have hTF := folded_emission_no_overflow u L 0 hL hu.2.2.2.1 hU0
  change T 0=(u 0+0)%10+(u 0+carry u (L-1))%10 at hTF
  rw [hFirst] at hTF
  have hTBound : T 0≤3 := by omega
  have hTInner := carry_bounded T L hTAdm.2.2.1 (L-1) (Nat.sub_le _ _)
  have hRF := folded_emission_no_overflow T L 0 hL hTAdm.2.2.2.1 hT0
  change R 0=(T 0+0)%10+(T 0+carry T (L-1))%10 at hRF
  have hLeft : T 0%10=T 0 := Nat.mod_eq_of_lt (by omega)
  have hRight : (T 0+carry T (L-1))%10=T 0+carry T (L-1) :=
    Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_zero,hLeft,hRight] at hRF
  have hRBound : R 0≤7 := by omega
  change (R 0+0)/10=0
  omega

private theorem following_room
    (u : Nat → Nat) (E L i selected : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hFirst : u 0=1) (hNextLe : i+1≤selected) (hSelected : selected<L)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-(i+1))=1) :
    i+1<E := by
  have hRLow := first_one_r_low_one u L hu (by omega) hU0 hT0 hFirst
  by_cases hRoom : i+1<E
  · exact hRoom
  · have hIndex : L-(i+1)=1 := by omega
    rw [hIndex,hRLow] at hRBack
    exact False.elim ((by decide : (0 : Nat)≠1) hRBack)

theorem actual_low_zero_one_one_back_zero_zero_one
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    DepartureRows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) ∧
    u i=3 ∧ carry u (i+1)=0 ∧ carry T (i+1)=0 ∧ carry R (i+1)=1 := by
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
  have hRows := departure_scalar (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    hEta hTheta hPhi hUBEq hTBEq hRBEq hTF hRF hQF hCover
  have hValues := departure_values (u i) (T i) (R i) (Q i)
    (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) hRows
  refine ⟨hRows,hValues.1,?_,?_,?_⟩
  · change (u i+carry u i)/10=0
    rw [hUL,hValues.1]
  · change (T i+carry T i)/10=0
    rw [hTL]
    omega
  · change (R i+carry R i)/10=1
    rw [hRL]
    omega

theorem physical_eight_departure
    (e u : Nat → Nat) (E L i : Nat)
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
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hNextRoom : i+1<E)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
    EightDepartureProfile e u E L i := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hStrict := actual_matched_eight_strict e u E L i he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hNine
  have hCurrent :
      u i=8 ∧ T i=17 ∧ R i=14 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
      carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1 := by
    rcases hStrict.2 with h | h
    · exact h
    · have hBad : u i=9 := h.1
      exact False.elim ((by decide : (8 : Nat)≠9) (hEight.symm.trans hBad))
  rcases hCurrent with ⟨hXi,hYi,hZi,hUBk,hTBk,hRBk,hULk,hTLk,hRLk⟩
  have hkL : i+1<L := by omega
  obtain ⟨hRows,hXk,hUOut,hTOut,hROut⟩ :=
    actual_low_zero_one_one_back_zero_zero_one u L (i+1) hu hkL
      hU0 hT0 hR0 hULk hUBk hTLk hTBk hRLk hRBk hNextCover
  have hAncestor := eight_ancestor e u E L i he hEL heg heu hi0 hi hPrevious hMatched hEight
  have hZero := ancestor_matched_zero e E i hAncestor
  have hIndex : (i+1)-1=i := by omega
  have hPreviousAt : e ((i+1)-1)=0+9*carry e (E-((i+1)-1)) := by
    rw [hIndex]
    exact hZero.1
  have hLowAt : carry e (i+1)=carry e (E-((i+1)-1)) := by
    rw [hIndex]
    exact hZero.2.1
  have hNext : nextColumns e E (i+1)=0+3 :=
    (heu (i+1) hkL).trans hXk
  have hMatchedNext := matched_e_step e E (i+1) 0 3 he (by omega) hNextRoom heg
    (by decide) (by decide) hPreviousAt hLowAt hNext
  have hBackBound := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hAliases :
      (e (i+1)=3 ∧ carry e (E-(i+1))=0 ∧ carry e ((i+1)+1)=0) ∨
      (e (i+1)=12 ∧ carry e (E-(i+1))=1 ∧ carry e ((i+1)+1)=1) := by
    have hCases : carry e (E-(i+1))=0 ∨ carry e (E-(i+1))=1 := by omega
    rcases hCases with hZeroBack | hOneBack
    · exact Or.inl ⟨by simpa only [hZeroBack] using hMatchedNext.1,
        hZeroBack,hMatchedNext.2.trans hZeroBack⟩
    · exact Or.inr ⟨by simpa only [hOneBack] using hMatchedNext.1,
        hOneBack,hMatchedNext.2.trans hOneBack⟩
  have hSpecial : e i=9 →
      e (i+1)=12 ∧ carry e (E-(i+1))=1 ∧ carry e ((i+1)+1)=1 := by
    intro hE9
    have hBackOne : carry e (E-(i+1))=1 := hZero.2.2 hE9
    exact ⟨by simpa only [hBackOne] using hMatchedNext.1,
      hBackOne,hMatchedNext.2.trans hBackOne⟩
  exact ⟨hXi,hYi,hZi,hNine,hUBk,hTBk,hRBk,hULk,hTLk,hRLk,
    hAncestor,hRows,hXk,hUOut,hTOut,hROut,hMatchedNext.1,hMatchedNext.2,hAliases,hSpecial⟩

theorem selected_eight_departure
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
    EightSelectedProgress e u E L start i selected := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hiL : i<L := by omega
  have hCover : Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := by
    by_cases hEqual : i=selected
    · have hAt : Q i=10 ∨ Q i=11 ∨ Q i=14 := by simpa only [hEqual] using hExit
      exact Or.inr hAt
    · exact Or.inl (hPrefix i hStart (by omega))
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hAncestor := eight_ancestor e u E L i he hEL heg heu hi0 hi hPrevious hMatched hEight
  refine ⟨hAncestor,hRows,hOutU,hOutT,hOutR,hExit,hPrefix,?_⟩
  by_cases hEqual : i=selected
  · have hAt : Q i=10 ∨ Q i=11 ∨ Q i=14 := by simpa only [hEqual] using hExit
    have hSelectedRows := selected_boundary_rows (u i) (T i) (R i) (Q i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) hRows hAt
    exact Or.inl ⟨hEqual,hSelectedRows⟩
  · have hBefore : i<selected := by omega
    have hCurrentNine : Q i=9 := hPrefix i hStart hBefore
    have hStrict := actual_matched_eight_strict e u E L i he hu hEL heg heu hi0 hi
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hCurrentNine
    have hNextRBack : carry R (L-(i+1))=1 := by
      rcases hStrict.2 with h | h
      · exact h.2.2.2.2.2.1
      · have hBad : u i=9 := h.1
        exact False.elim ((by decide : (8 : Nat)≠9) (hEight.symm.trans hBad))
    have hNextLe : i+1≤selected := by omega
    have hRoom := following_room u E L i selected hu hEL hU0 hT0 hFirst hNextLe hSelectedL hNextRBack
    have hNextStart : start≤i+1 := by omega
    have hNextCover : Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14 := by
      by_cases hNextEqual : i+1=selected
      · have hAt : Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14 := by
          simpa only [hNextEqual] using hExit
        exact Or.inr hAt
      · exact Or.inl (hPrefix (i+1) hNextStart (by omega))
    have hDeparture := physical_eight_departure e u E L i he hu hEL heg heu hi0 hi
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hCurrentNine hRoom hNextCover
    have hFull := hDeparture
    rcases hDeparture with ⟨_,_,_,_,_,_,_,_,_,_,_,hFollowing,_,_,_,_,_,_,_,_⟩
    have hPosition :
        ((i+1<selected ∧ u (i+1)=3 ∧ T (i+1)=6 ∧ R (i+1)=14 ∧ Q (i+1)=9 ∧
          carry u (L-((i+1)+1))=0 ∧ carry T (L-((i+1)+1))=1 ∧ carry R (L-((i+1)+1))=0) ∨
         (i+1=selected ∧ DepartureSelectedRows (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
          (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1))))) := by
      by_cases hNextEqual : i+1=selected
      · have hAt : Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14 := by
          simpa only [hNextEqual] using hExit
        exact Or.inr ⟨hNextEqual,departure_selected (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
          (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1))) hFollowing hAt⟩
      · have hNextBefore : i+1<selected := by omega
        have hAt : Q (i+1)=9 := hPrefix (i+1) hNextStart hNextBefore
        exact Or.inl ⟨hNextBefore,departure_strict (u (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
          (carry u (L-((i+1)+1))) (carry T (L-((i+1)+1))) (carry R (L-((i+1)+1))) hFollowing hAt⟩
    have hRank : selected-(i+1)<selected-i := by omega
    exact Or.inr ⟨hBefore,hNextLe,hRoom,hRank,hFull,hPosition⟩

end P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
