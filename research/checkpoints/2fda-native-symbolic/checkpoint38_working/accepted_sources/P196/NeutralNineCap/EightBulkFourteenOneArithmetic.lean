import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! New third14 / penultimate1 branch. The complete final pair below
uses the same actual middle coefficients. The previous third10 proof
supplies only its existing window APIs and scalar last-source lemma. -/
namespace NeutralNineCap.EightBulkFourteenOneArithmetic
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

-- Scalar helpers keep each arithmetic context independent of unrelated rows.
private theorem inlet_binary (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem zero_sum_bound (a c : Nat) (h : (a+c)/10=0) :
    a+c<10 := by omega

private theorem last_two_zero (c d r : Nat)
    (hc : c≤18) (hd : d≤18) (hr : r≤1)
    (hz : (d+r)%10+(c+(d+1)/10)%10=0)
    (ht : (d+r)/10+(d+1)%10=2) :
    d=10 ∧ r=0 ∧ c=9 := by
  rcases thirdTenTerminalTwo d r hd hr ht with hd1|hd10
  · have hm : (d+r)%10=1+r := by
      rw [hd1]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have hlow : (d+r)%10=r := by omega
    have hhigh : (d+1)/10=1 := by omega
    have hcz : r+(c+1)%10=0 := by
      simpa only [hlow,hhigh] using hz
    have hr0 : r=0 := by omega
    have hc9 : c=9 := by omega
    exact ⟨hd10,hr0,hc9⟩

private theorem nine_reset (q : Nat) (hq : q≤1)
    (h : (9+q)/10=0) : q=0 := by omega

private theorem source_seven (b p : Nat) (hb : b≤18) (hp : p≤1)
    (hq : (b+p)/10=0) (h : 9+(b+1)%10=17) : b=7 := by omega

private theorem seven_mod (p : Nat) (hp : p≤1) :
    (7+p)%10=7+p := by omega

private theorem seven_lower (a p A : Nat)
    (h : 7+p+a%10=A) : 7≤A := by omega

private theorem zero_border (r : Nat) (h : 4+r=4) : r=0 := by omega

private theorem one_terminal (C q : Nat) (hq : q≤1) (_hC : C≤18)
    (hr : (C+q)/10=0) (h : (C+q)%10+C%10=1) :
    C=0 ∧ q=1 := by
  have hlt : C+q<10 := zero_sum_bound C q hr
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hlt
  omega

private theorem fourteen_middle (B p : Nat) (_hB : B≤18) (hp : p≤1)
    (hq : (B+p)/10=1) (h : (B+p)%10+B%10=14) :
    B=17 ∧ p=0 := by
  have hB10 : 10≤B := by
    by_cases hsmall : 10≤B
    · exact hsmall
    · have hB9 : B=9 := by omega
      have hp1 : p=1 := by omega
      omega
  have hBm : B%10=B-10 := by omega
  have hBpm : (B+p)%10=B+p-10 := by omega
  omega

private theorem closing_scalar_options (A m x : Nat)
    (hA : 7≤A) (hm : m≤1) (hAm : A+m<10)
    (hx : x=(A+m)%10+(A+1)%10) :
    x=9 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  by_cases h9 : A=9
  · have hm0 : m=0 := by omega
    simp only [h9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem opening_L_bound (x c L : Nat) (hx : x≤18) (hc : c≤1)
    (h : L=4+(x+c)/10+(x+1)%10) : L≤14 := by omega

private theorem sum_mod_bound (a b z : Nat)
    (h : z=a%10+b%10) : z≤18 := by omega

private theorem opening_V_formula (q p V : Nat) (hq : q≤1) (hp : p≤1)
    (h : V=(10+(12+q+p)/10)%10+(13+q)%10) :
    V=4+q := by omega

private theorem opening_H_formula (q u H : Nat) (hq : q≤1) (hu : u≤1)
    (h : H=(4+q+u)%10+(4+q)%10) :
    H=8+2*q+u := by omega

private theorem opening_border_select (q u v H : Nat)
    (hq : q≤1) (hu : u≤1) (hv : v≤1)
    (hH : H=8+2*q+u) (h : 4+(H+v)/10+H%10=5) :
    q=1 ∧ u=0 ∧ H=10 := by
  have hq01 : q=0 ∨ q=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hq01 with rfl|rfl <;>
    rcases hu01 with rfl|rfl <;>
    rcases hv01 with rfl|rfl <;>
    subst H <;> simp_all

private theorem opening_terminal_options (A c : Nat) (hc : c≤1)
    (hr : (A+c)/10=0)
    (h : (A+c)%10+A%10=4 ∨ (A+c)%10+A%10=13) :
    A=2 ∨ A=6 := by omega

private theorem opening_U_formula (z p U : Nat) (hp : p≤1)
    (h : U=(13+p)%10+(z+1)%10) :
    U=3+p+(z+1)%10 := by
  have hm : (13+p)%10=3+p := by omega
  simpa only [hm] using h

private theorem opening_K_linear (U c K : Nat)
    (hr : (U+c)/10=0) (h : K=(U+c)%10+U%10) :
    K=2*U+c := by omega

private theorem opening_A_reduction (K c A : Nat) (hK : K≤18) (hc : c≤1)
    (h : A=(10+(K+c)/10)%10+(K+1)%10) :
    A=(K+c)/10+(K+1)%10 := by omega

private theorem opening_L_nine (c L : Nat) (hc : c≤1)
    (h : L=4+(9+c)/10+(9+1)%10) : L≤5 := by omega

private theorem small_L_no_reset (L c : Nat) (hL : L≤5) (hc : c≤1)
    (h : (L+c)/10=1) : False := by omega

private theorem opening_L_sixteen (c L : Nat) (hc : c≤1)
    (h : L=4+(16+c)/10+(16+1)%10) : L=12 := by omega

private theorem opening_L_seventeen (c L : Nat) (hc : c≤1)
    (h : L=4+(17+c)/10+(17+1)%10) : L=13 := by omega

private theorem opening_L_eighteen (c L : Nat) (hc : c≤1)
    (h : L=4+(18+c)/10+(18+1)%10) : L=14 := by omega

private theorem opening_z_twelve (c z : Nat) (hc : c≤1)
    (h : z=(12+c)%10+12%10) : 4≤z ∧ z≤5 := by omega

private theorem opening_z_thirteen (c z : Nat) (hc : c≤1)
    (h : z=(13+c)%10+13%10) : 6≤z ∧ z≤7 := by omega

private theorem opening_z_fourteen (c z : Nat) (hc : c≤1)
    (h : z=(14+c)%10+14%10) : z=8 ∨ z=9 := by omega

private theorem opening_U_low (z c U : Nat) (hz : z≤8) (hc : c≤1)
    (h : U=3+(z+c)/10+(z+1)%10) : U=z+4 := by omega

private theorem opening_U_nine (c U : Nat) (hc : c≤1)
    (h : U=3+(9+c)/10+(9+1)%10) : U=3+c := by omega

private theorem opening_U_ge_eight (z U : Nat) (hz : 4≤z)
    (h : U=z+4) : 8≤U := by omega

private theorem opening_K_ge_sixteen (U c K : Nat) (hU : 8≤U)
    (h : K=2*U+c) : 16≤K := by omega

private theorem opening_A_high (K c A : Nat)
    (hKlo : 16≤K) (hKhi : K≤18) (hc : c≤1)
    (h : A=(K+c)/10+(K+1)%10) : 8≤A := by omega

private theorem high_A_no_terminal (A : Nat) (hA : 8≤A)
    (h : A=2 ∨ A=6) : False := by omega

private theorem opening_U_reset_contra (z U c : Nat) (hz : 6≤z)
    (h : U=z+4) (hr : (U+c)/10=0) : False := by omega

private theorem opening_K_six_to_nine (c d K : Nat) (hc : c≤1) (hd : d≤1)
    (h : K=2*(3+c)+d) : 6≤K ∧ K≤9 := by omega

private theorem opening_A_middle (K c A : Nat)
    (hKlo : 6≤K) (hKhi : K≤9) (hc : c≤1)
    (h : A=(K+c)/10+(K+1)%10) : A≠2 ∧ A≠6 := by
  by_cases hK9 : K=9
  · have hq : (9+c)/10≤1 := by omega
    have heq : A=(9+c)/10 := by
      simpa only [hK9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using h
    have hAhi : A≤1 := by simpa only [heq] using hq
    omega
  · have hK8 : K≤8 := by omega
    have hdiv : (K+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : (K+1)%10=K+1 := Nat.mod_eq_of_lt (by omega)
    have heq : A=K+1 := by
      simpa only [hdiv,hmod,Nat.zero_add] using h
    omega

private theorem even_seventeen_zero_predecessor_ge
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,17,0,2]) : 7≤A := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := inlet_binary a l ha hl
  have hq : q≤1 := inlet_binary b p hb hp
  have hr : r≤1 := inlet_binary c q hc hq
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,17,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  obtain ⟨hd10,hr0,hc9⟩ := last_two_zero c d r hc hd hr hC hD
  have hhigh : (d+1)/10=1 := by
    simp only [hd10,Nat.reduceAdd,Nat.reduceDiv]
  have hr' : (c+q)/10=0 := hr0
  have hq0 : q=0 := nine_reset q hq (by simpa only [hc9] using hr')
  have hB' : 9+(b+1)%10=17 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb7 : b=7 := source_seven b p hb hp hq0 hB'
  have hpm : (7+p)%10=7+p := seven_mod p hp
  have hA' : 7+p+a%10=A := by
    simpa only [hb7,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  exact seven_lower a p A hA'

private theorem odd_fourteen_one_inverse
    (A B C m x : Nat) (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (ho : oddTail [A,B,C] m 2=[x,14,1,4]) :
    B=17 ∧ C=0 ∧ A+m<10 ∧ x=(A+m)%10+(A+1)%10 := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := inlet_binary A m hA hm
  have hq : q≤1 := inlet_binary B p hB hp
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,14,1,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨hx,hy,hz,hborder⟩ := ho
  have hr0 : r=0 := zero_border r hborder
  obtain ⟨hC0,hq1⟩ := one_terminal C q hq hC hr0 hz
  have hy' : (B+p)%10+B%10=14 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hy
  obtain ⟨hB17,hp0⟩ := fourteen_middle B p hB hp hq1 hy'
  have hAm : A+m<10 := zero_sum_bound A m hp0
  refine ⟨hB17,hC0,hAm,?_⟩
  simpa only [hB17,hC0,Nat.zero_div,Nat.add_zero,Nat.reduceDiv] using hx.symm

/-- The same middle row connects the two genuine final suffix maps. -/
theorem closing_fourteen_fourth_options
    (a b c d l A B C m x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,14,1,4]) : x=9 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  obtain ⟨hB17,hC0,hAm,hx⟩ := odd_fourteen_one_inverse A B C m x hA hB hC hm ho
  have hA7 := even_seventeen_zero_predecessor_ge a b c d l A ha hb hc hd hl
    (by simpa only [hB17,hC0] using he)
  exact closing_scalar_options A m x hA7 hm hAm hx

/-- Intersect the original closing alternatives with the six opening
borders and the actual phase6 terminal test. No carry is chosen here. -/
theorem closing_opening_fourteen_scalar
    (x c0 L c1 z c2 U V c3 K H c4 A c5 : Nat)
    (hx : x≤18) (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1)
    (hUb : U≤18) (hKb : K≤18)
    (hclose : x=9 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18)
    (hL : L=4+(x+c0)/10+(x+1)%10)
    (hz : z=(L+c1)%10+L%10)
    (hU : U=(12+(L+c1)/10+(z+c2)/10)%10+
      (z+(13+(L+c1)/10)/10)%10)
    (hV : V=(10+(12+(L+c1)/10+(z+c2)/10)/10)%10+
      (13+(L+c1)/10)%10)
    (hK : K=(U+c3)%10+(U+V/10)%10)
    (hH : H=(V+(U+c3)/10)%10+V%10)
    (hA : A=(H+(K+c4)/10)%10+(K+H/10)%10)
    (hborder4 : 4+(H+(K+c4)/10)/10+H%10=5)
    (hborder5 : (A+c5)/10=0)
    (hterminal : (A+c5)%10+A%10=4 ∨ (A+c5)%10+A%10=13) : x=15 := by
  have hLhi : L≤14 := opening_L_bound x c0 L hx hc0 hL
  have hq : (L+c1)/10≤1 :=
    inlet_binary L c1 (Nat.le_trans hLhi (by decide)) hc1
  have hzhi : z≤18 := sum_mod_bound (L+c1) L z hz
  have hp : (z+c2)/10≤1 := inlet_binary z c2 hzhi hc2
  have hkp : (K+c4)/10≤1 := inlet_binary K c4 hKb hc4
  have huq : (U+c3)/10≤1 := inlet_binary U c3 hUb hc3
  have hv : V=4+(L+c1)/10 :=
    opening_V_formula ((L+c1)/10) ((z+c2)/10) V hq hp hV
  have hh : H=8+2*((L+c1)/10)+(U+c3)/10 :=
    opening_H_formula ((L+c1)/10) ((U+c3)/10) H hq huq
      (by simpa only [hv] using hH)
  obtain ⟨hq1,huq0,hh10⟩ :=
    opening_border_select ((L+c1)/10) ((U+c3)/10) ((K+c4)/10) H
      hq huq hkp hh hborder4
  have haopts : A=2 ∨ A=6 :=
    opening_terminal_options A c5 hc5 hborder5 hterminal
  have huForm : U=3+(z+c2)/10+(z+1)%10 :=
    opening_U_formula z ((z+c2)/10) U hp
      (by simpa only [hq1,Nat.reduceAdd,Nat.reduceDiv] using hU)
  have hkLin : K=2*U+c3 :=
    opening_K_linear U c3 K huq0
      (by simpa only [hv,hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hK)
  have haRed : A=(K+c4)/10+(K+1)%10 :=
    opening_A_reduction K c4 A hKb hc4
      (by simpa only [hh10,Nat.reduceDiv] using hA)
  rcases hclose with hx9|hx15|hx16|hx17|hx18
  · have hsmall : L≤5 := opening_L_nine c0 L hc0
      (by simpa only [hx9] using hL)
    exact False.elim (small_L_no_reset L c1 hsmall hc1 hq1)
  · exact hx15
  · have hl12 : L=12 := opening_L_sixteen c0 L hc0
      (by simpa only [hx16] using hL)
    obtain ⟨hzlo,hzhi'⟩ := opening_z_twelve c1 z hc1
      (by simpa only [hl12] using hz)
    have huLin : U=z+4 := opening_U_low z c2 U
      (Nat.le_trans hzhi' (by decide)) hc2 huForm
    have hu8 : 8≤U := opening_U_ge_eight z U hzlo huLin
    have hk16 : 16≤K := opening_K_ge_sixteen U c3 K hu8 hkLin
    have ha8 : 8≤A := opening_A_high K c4 A hk16 hKb hc4 haRed
    exact False.elim (high_A_no_terminal A ha8 haopts)
  · have hl13 : L=13 := opening_L_seventeen c0 L hc0
      (by simpa only [hx17] using hL)
    obtain ⟨hzlo,hzhi'⟩ := opening_z_thirteen c1 z hc1
      (by simpa only [hl13] using hz)
    have huLin : U=z+4 := opening_U_low z c2 U
      (Nat.le_trans hzhi' (by decide)) hc2 huForm
    exact False.elim (opening_U_reset_contra z U c3 hzlo huLin huq0)
  · have hl14 : L=14 := opening_L_eighteen c0 L hc0
      (by simpa only [hx18] using hL)
    have hz89 : z=8 ∨ z=9 := opening_z_fourteen c1 z hc1
      (by simpa only [hl14] using hz)
    rcases hz89 with hz8|hz9
    · have huLin : U=z+4 := opening_U_low z c2 U (by simpa only [hz8] using (Nat.le_refl 8)) hc2 huForm
      have hz6 : 6≤z := by simpa only [hz8] using (show 6≤8 by decide)
      exact False.elim (opening_U_reset_contra z U c3 hz6 huLin huq0)
    · have hu9 : U=3+c2 := opening_U_nine c2 U hc2
        (by simpa only [hz9] using huForm)
      obtain ⟨hk6,hk9⟩ := opening_K_six_to_nine c2 c3 K hc2 hc3
        (by simpa only [hu9] using hkLin)
      obtain ⟨ha2,ha6⟩ := opening_A_middle K c4 A hk6 hk9 hc4 haRed
      rcases haopts with he|he
      · exact False.elim (ha2 he)
      · exact False.elim (ha6 he)

#print axioms closing_fourteen_fourth_options
#print axioms closing_opening_fourteen_scalar
end NeutralNineCap.EightBulkFourteenOneArithmetic

