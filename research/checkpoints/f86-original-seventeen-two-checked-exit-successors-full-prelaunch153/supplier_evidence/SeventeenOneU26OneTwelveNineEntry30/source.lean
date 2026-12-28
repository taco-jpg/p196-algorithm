import SeventeenOneU26OneFiftyTwoPairs2829
import ComplementaryNineSevenStep

namespace P196.Research.SeventeenOneU26OneTwelveNineEntry30
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.TwoDoubleGrowthPort
open P196.Research.ComplementaryNineSevenStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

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
      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by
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
    (carry e (E-(i-1))) (carry e (E-i)) (DecimalDigits.output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem selected_nine (t0 r0 q0 a0 b0 c0 t r q a b c : Nat)
    (h : ((12,t0,r0,q0,a0,b0,c0),(9,t,r,q,a,b,c)) ∈ AllowedPairs52) :
    t0=4 ∧ r0=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simp [AllowedPairs52,Prod.mk.injEq] at h
  omega

theorem same_u26_one_twelve_nine_enters_complementary30
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 →
    32≤V ∧ 34≤L ∧ P 29=7 ∧
    A 29=4+9*carry A (V-29) ∧ carry A 30=carry A (V-29) ∧
    P 30=11 ∧ A 30=7+9*carry A (V-30) ∧ carry A 31=carry A (V-30) ∧
    U 30=9 ∧ T U L 30=9 ∧ R U L 30=9 ∧ Q U L 30=9 ∧
    carry U 30=1 ∧ carry (T U L) 30=0 ∧ carry (R U L) 30=1 ∧
    carry U (L-31)=0 ∧ carry (T U L) (L-31)=1 ∧ carry (R U L) (L-31)=0 ∧
    carry P 30=0 ∧ carry P (W-30)=1 ∧ carry P 31=1 := by
  intro hu28 hu29
  obtain ⟨hv,hl,aa,pp,al,pl,_,pairs⟩ := same_u26_one_nine27_fiftytwo_pairs28_29 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine
  have chosen := pairs
  rw [hu28,hu29] at chosen
  obtain ⟨ht28,hr28,ht29,hr29,hq29,uh30,th30,rh30⟩ := selected_nine
    (T U L 28) (R U L 28) (Q U L 28)
    (carry U (L-29)) (carry (T U L) (L-29)) (carry (R U L) (L-29))
    (T U L 29) (R U L 29) (Q U L 29)
    (carry U (L-30)) (carry (T U L) (L-30)) (carry (R U L) (L-30)) chosen
  have a28 : A 28=12 := aa.trans hu28
  have p28 : P 28=2 := by omega
  have ports := same_two_double_growth_port A P U V W 28 hA hP hWV (by omega)
    hGrowA hGrowP hAP hPU a28 al p28 pl
  have p29 : P 29=7 := (ports.2.2 hu29).1
  have ab28 := row_bit A V (V-29) hA (Nat.sub_le V 29)
  have ah28e := row_high A V 28 hA (by omega)
  change carry A (V-28)=(A 28+carry A (V-29))/10 at ah28e
  have ah28 : carry A (V-28)=1 := by rw [a28] at ah28e; omega
  have a28match : A 28=3+9*carry A (V-28) := by rw [a28,ah28]
  have a29match := matched_e_step A V 29 3 4 hA (by decide) (by omega)
    hGrowA (by decide) (by decide) a28match
    (by rw [al,ah28]) (by rw [hAP 29 (by omega),p29])
  obtain ⟨a29,al30⟩ := a29match
  have ub28 := row_bit U L 28 hU (by omega)
  have tb28 := row_bit (T U L) L 28 hT (by omega)
  have ul29 : carry U 29=1 := by rw [row_low U 28,hu28]; omega
  have tl29 : carry (T U L) 29=0 := by rw [row_low (T U L) 28,ht28]; omega
  have rb29 := row_bit (R U L) L 29 hR (by omega)
  have qe : Q U L 29=(R U L 29+carry (R U L) 29)%10+
      (R U L 29+carry (R U L) (L-30))%10 :=
    row_ng (R U L) L 29 hR (by omega) hcR
  rw [hq29,hr29,rh30] at qe
  have rl29 : carry (R U L) 29=1 := by omega
  have step := complementary_nine_seven_step A P U V W L 29 hWV hLW hA hP hU hT hR
    (by omega) hGrowA hGrowP hcU hcT hcR hAP hPU hA0 a29 al30 p29 hu29 ht29 hr29
    ul29 tl29 rl29 uh30 th30 rh30
  obtain ⟨hv32,p30,a30,al31,u30,t30,r30,q30,ul30,tl30,rl30,uh31,th31,rh31,pl30,ph30,pl31⟩ := step
  exact ⟨by omega,by omega,p29,a29,al30,p30,a30,al31,u30,t30,r30,q30,
    ul30,tl30,rl30,uh31,th31,rh31,pl30,ph30,pl31⟩

#print axioms same_u26_one_twelve_nine_enters_complementary30
end P196.Research.SeventeenOneU26OneTwelveNineEntry30
