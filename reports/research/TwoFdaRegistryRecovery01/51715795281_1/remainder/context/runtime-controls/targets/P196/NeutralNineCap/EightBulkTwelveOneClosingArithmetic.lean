import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! New third12 / penultimate1 branch. The complete final pair below
uses the same actual middle coefficients. The previous third10 proof
supplies only its existing window APIs and scalar last-source lemma. -/
namespace NeutralNineCap.EightBulkTwelveOneClosingArithmetic
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem even_sixteen_zero_predecessor_ge
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,16,0,2]) : 6≤A := by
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
     (d+r)/10+(d+1)%10]=[A,16,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  have hd10 : d=10 := by
    clear hA hB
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
  have hc9 : c=9 := by
    clear hA hB hC hD
    omega
  have hq0 : q=0 := by
    clear hA hB hC hD
    have he : (c+q)/10=0 := hr0
    omega
  have hB' : 9+(b+1)%10=16 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    clear hA hB hC hD
    have he : (b+p)/10=0 := hq0
    omega
  have hb6 : b=6 := by
    clear hA hB hC hD
    omega
  have hpm : (6+p)%10=6+p := Nat.mod_eq_of_lt (by omega)
  have hA' : 6+p+a%10=A := by
    simpa only [hb6,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  omega

private theorem odd_twelve_one_inverse
    (A B C m x : Nat) (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (ho : oddTail [A,B,C] m 2=[x,12,1,4]) :
    B=16 ∧ C=0 ∧ A+m<10 ∧ x=(A+m)%10+(A+1)%10 := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,12,1,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨hx,hy,hz,hborder⟩ := ho
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC0 : C=0 := by
    clear hx hy
    omega
  have hq1 : q=1 := by
    clear hx hy
    omega
  have hy' : (B+p)%10+B%10=12 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hy
  have hB10 : 10≤B := by
    clear hx hz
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
  have hB16 : B=16 := by omega
  have hp0 : p=0 := by omega
  have hAm : A+m<10 := by
    have he : (A+m)/10=0 := hp0
    omega
  refine ⟨hB16,hC0,hAm,?_⟩
  simpa only [hB16,hC0,Nat.zero_div,Nat.add_zero,Nat.reduceDiv] using hx.symm

/-- The same middle row connects the two genuine final suffix maps. -/
theorem closing_twelve_fourth_ge_nine
    (a b c d l A B C m x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,12,1,4]) : 9≤x := by
  obtain ⟨hB16,hC0,hAm,hx⟩ := odd_twelve_one_inverse A B C m x hA hB hC hm ho
  have hA6 := even_sixteen_zero_predecessor_ge a b c d l A ha hb hc hd hl
    (by simpa only [hB16,hC0] using he)
  by_cases h9 : A=9
  · have hm0 : m=0 := by omega
    simp only [h9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    omega


#print axioms closing_twelve_fourth_ge_nine
end NeutralNineCap.EightBulkTwelveOneClosingArithmetic
