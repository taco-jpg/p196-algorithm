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

private theorem even_seventeen_zero_predecessor_ge
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,17,0,2]) : 7≤A := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,17,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  have hd10 : d=10 := by
    rcases thirdTenTerminalTwo d r hd hr hD with h1|h10
    · have hm : (d+r)%10=1+r := by
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · exact h10
  have hlow : (d+r)%10=r := by omega
  have hhigh : (d+1)/10=1 := by omega
  have hcz : r+(c+1)%10=0 := by simpa only [hlow,hhigh] using hC
  have hr0 : r=0 := by omega
  have hc9 : c=9 := by omega
  have hq0 : q=0 := by
    have he : (c+q)/10=0 := hr0
    omega
  have hB' : 9+(b+1)%10=17 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    have he : (b+p)/10=0 := hq0
    omega
  have hb7 : b=7 := by omega
  have hpm : (7+p)%10=7+p := Nat.mod_eq_of_lt (by omega)
  have hA' : 7+p+a%10=A := by
    simpa only [hb7,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  omega

private theorem odd_fourteen_one_inverse
    (A B C m x : Nat) (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (ho : oddTail [A,B,C] m 2=[x,14,1,4]) :
    B=17 ∧ C=0 ∧ A+m<10 ∧ x=(A+m)%10+(A+1)%10 := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,14,1,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨hx,hy,hz,hborder⟩ := ho
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC0 : C=0 := by omega
  have hq1 : q=1 := by omega
  have hy' : (B+p)%10+B%10=14 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hy
  have hB10 : 10≤B := by
    by_cases hsmall : 10≤B
    · exact hsmall
    · have hB9 : B=9 := by
        have he : (B+p)/10=1 := hq1
        omega
      have hp1 : p=1 := by
        have he : (B+p)/10=1 := hq1
        omega
      omega
  have hBm : B%10=B-10 := by omega
  have hBpm : (B+p)%10=B+p-10 := by omega
  have hB17 : B=17 := by omega
  have hp0 : p=0 := by omega
  have hAm : A+m<10 := by
    have he : (A+m)/10=0 := hp0
    omega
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
  by_cases h9 : A=9
  · have hm0 : m=0 := by omega
    simp only [h9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    omega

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
  have hLhi : L≤14 := by omega
  have hq : (L+c1)/10≤1 := by omega
  have hzhi : z≤18 := by omega
  have hp : (z+c2)/10≤1 := by omega
  have hkp : (K+c4)/10≤1 := by omega
  have huq : (U+c3)/10≤1 := by omega
  have hv : V=4+(L+c1)/10 := by omega
  have hh : H=8+2*((L+c1)/10)+(U+c3)/10 := by omega
  have hq1 : (L+c1)/10=1 := by omega
  have huq0 : (U+c3)/10=0 := by omega
  have hh10 : H=10 := by omega
  have haopts : A=2 ∨ A=6 := by omega
  rcases hclose with hx9|hx15|hx16|hx17|hx18
  · omega
  · exact hx15
  · have hl12 : L=12 := by omega
    have hc1cases : c1=0 ∨ c1=1 := by omega
    rcases hc1cases with hc10|hc11
    · have hz4 : z=4 := by omega
      have hu8 : U=8 := by omega
      have hk : K=16+c3 := by omega
      omega
    · have hz5 : z=5 := by omega
      have hu9 : U=9 := by omega
      have hc30 : c3=0 := by omega
      have hk18 : K=18 := by omega
      omega
  · have hl13 : L=13 := by omega
    have hz67 : z=6 ∨ z=7 := by omega
    omega
  · have hl14 : L=14 := by omega
    have hc11 : c1=1 := by
      by_cases he : c1=0
      · have hz8 : z=8 := by omega
        have hu12 : U=12 := by omega
        omega
      · omega
    have hz9 : z=9 := by omega
    have hc2cases : c2=0 ∨ c2=1 := by omega
    rcases hc2cases with hc20|hc21
    · have hu3 : U=3 := by omega
      have hk : K=6+c3 := by omega
      omega
    · have hu4 : U=4 := by omega
      have hk : K=8+c3 := by omega
      omega

#print axioms closing_fourteen_fourth_options
#print axioms closing_opening_fourteen_scalar
end NeutralNineCap.EightBulkFourteenOneArithmetic

