import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryNineSevenStep
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem complementary_large_nine (u t r a b c : Nat)
    (hl : 7≤u) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=1) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) :
    u=9 ∧ t=9 ∧ r=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  have hU : u=7 ∨ u=8 ∨ u=9 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hC : c=0 ∨ c=1 := by omega
  rcases hU with hU | hU | hU <;> rcases hA with hA | hA <;>
    rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst u a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

private theorem seven_growing_port (p x b : Nat)
    (hp : p≤18) (hx : x≤1) (hb : b≤1)
    (he : x=(p+b)/10) (hu : p%10+x=2) : p=2 ∨ p=11 := by
  by_cases hSmall : p<10
  · rw [Nat.mod_eq_of_lt hSmall] at hu
    have hx0 : x=0 := by rw [he]; exact Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hx1 : x=1 := by omega
    have hpDiv : p/10=1 := by omega
    have hm := Nat.mod_add_div p 10
    exact Or.inr (by omega)

theorem complementary_nine_seven_step
    (A P U : Nat → Nat) (V W L i : Nat)
    (hVW : W=V+1) (hWL : L=W+1)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i<V) (hAg : carry A V=1) (hPg : carry P W=1)
    (hU0 : carry U L=0) (hT0 : carry (nextColumns U L) L=0)
    (hR0 : carry (nextColumns (nextColumns U L) L) L=0)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=4+9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=7)
    (hUi : U i=9) (hTi : nextColumns U L i=9)
    (hRi : nextColumns (nextColumns U L) L i=9)
    (hUl : carry U i=1) (hTl : carry (nextColumns U L) i=0)
    (hRl : carry (nextColumns (nextColumns U L) L) i=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=1)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<V ∧ P (i+1)=11 ∧
    A (i+1)=7+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=0 ∧
    carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
    carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=0 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1 := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change T i=9 at hTi
  change R i=9 at hRi
  change carry T i=0 at hTl
  change carry R i=1 at hRl
  change carry T (L-(i+1))=1 at hTh
  change carry R (L-(i+1))=0 at hRh
  have ab := row_bit A V (V-i) hA (Nat.sub_le V i)
  have hiA : i+1<V := by
    by_cases h : i+1<V
    · exact h
    have hv : V=i+1 := by omega
    have hs := hA.2.2.2.1 i hi
    have hz : V-1-i=0 := by omega
    rw [hz,hA0,hAi] at hs
    omega
  have plb := row_bit P W i hP (by omega)
  have pl : carry P (i+1)=0 := by
    rw [row_low P i,hPi]
    exact Nat.div_eq_of_lt (by omega)
  have pb := row_bit P W (W-(i+1)) hP (Nat.sub_le W (i+1))
  have ep : U (i+1)=P (i+1)%10+7+carry P (W-(i+1)) := by
    have he := row_grow P W i hP (by omega) hPg
    rw [hPU (i+1) (by omega),hPi,pl,Nat.add_zero] at he
    rw [Nat.mod_eq_of_lt (show 7+carry P (W-(i+1))<10 by omega)] at he
    omega
  have ul : carry U (i+1)=1 := by rw [row_low U i,hUi,hUl]
  have tl : carry T (i+1)=0 := by rw [row_low T i,hTi,hTl]
  have rl : carry R (i+1)=1 := by rw [row_low R i,hRi,hRl]
  have ub := row_bit U L (L-(i+2)) hU (Nat.sub_le L (i+2))
  have tb := row_bit T L (L-(i+2)) hT (Nat.sub_le L (i+2))
  have rb := row_bit R L (L-(i+2)) hR (Nat.sub_le L (i+2))
  have uh := row_high U L (i+1) hU (by omega)
  have th := row_high T L (i+1) hT (by omega)
  have rh := row_high R L (i+1) hR (by omega)
  have et : T (i+1)=(U (i+1)+1)%10+(U (i+1)+carry U (L-(i+2)))%10 := by
    simpa only [ul,Nat.add_assoc] using row_ng U L (i+1) hU (by omega) hU0
  have er : R (i+1)=T (i+1)%10+(T (i+1)+carry T (L-(i+2)))%10 := by
    simpa only [tl,Nat.add_zero,Nat.add_assoc] using row_ng T L (i+1) hT (by omega) hT0
  simp only [Nat.add_assoc,hUh] at uh
  simp only [Nat.add_assoc,hTh] at th
  simp only [Nat.add_assoc,hRh] at rh
  obtain ⟨un,tn,rn,uhn,thn,rhn⟩ := complementary_large_nine
    (U (i+1)) (T (i+1)) (R (i+1))
    (carry U (L-(i+2))) (carry T (L-(i+2))) (carry R (L-(i+2)))
    (by omega) ub tb rb uh.symm th.symm rh.symm et er
  have pbn := row_bit P W (W-(i+2)) hP (Nat.sub_le W (i+2))
  have ph : carry P (W-(i+1))=(P (i+1)+carry P (W-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high P W (i+1) hP (by omega)
  have pc := seven_growing_port (P (i+1)) (carry P (W-(i+1)))
    (carry P (W-(i+2))) (hP.2.2.1 (i+1) (by omega)) pb pbn ph (by omega)
  have ag := growth_identity A V (i+1) hA hAg (by omega) hiA
  simp only [Nat.add_sub_cancel] at ag
  rw [hAP (i+1) (by omega),hAi] at ag
  have pn : P (i+1)=11 := by omega
  have ah := matched_e_step A V (i+1) 4 7 hA (by omega) hiA hAg
    (by decide) (by decide) (by simpa only [Nat.add_sub_cancel] using hAi)
    (by simpa only [Nat.add_sub_cancel] using hAl)
    (by rw [hAP (i+1) (by omega),pn])
  obtain ⟨an,aln⟩ := ah
  have abn := row_bit A V (V-(i+1)) hA (Nat.sub_le V (i+1))
  have hiAA : i+2<V := by
    by_cases h : i+2<V
    · exact h
    have hs := hA.2.2.2.1 (i+1) hiA
    have hz : V-1-(i+1)=0 := by omega
    rw [hz,hA0,an] at hs
    omega
  have qn : nextColumns R L (i+1)=9 := by
    simpa only [rl,rn,Nat.add_assoc,rhn] using row_ng R L (i+1) hR (by omega) hR0
  have phn : carry P (W-(i+1))=1 := by rw [pn] at ep; omega
  have pln : carry P (i+2)=1 := by
    simpa only [Nat.add_assoc,pn,pl] using row_low P (i+1)
  exact ⟨hiAA,pn,an,by simpa only [Nat.add_assoc] using aln,
    un,tn,rn,qn,ul,tl,rl,uhn,thn,rhn,pl,phn,pln⟩

#print axioms complementary_nine_seven_step
end P196.Research.ComplementaryNineSevenStep
