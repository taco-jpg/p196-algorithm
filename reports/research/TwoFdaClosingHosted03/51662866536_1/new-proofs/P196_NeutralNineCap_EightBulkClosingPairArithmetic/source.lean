import P196.N228RootSuffixObstruction.Bridge

/-! Symbolic suffix arithmetic for the two ORIGINAL final right frames.
The physical caller must supply the same middle row and its actual prefix
carry. No returned family, table, or independent normalizer is introduced. -/
namespace NeutralNineCap.EightBulkClosingPairArithmetic
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76RootSuffixObstruction
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem even_four_formula (a b c d l : Nat) :
    evenTail [a,b,c,d] l 1 0 =
      [(b+(a+l)/10)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
       (c+(b+(a+l)/10)/10)%10+(b+(c+(d+1)/10)/10)%10,
       (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+1)/10)%10,
       (d+(c+(b+(a+l)/10)/10)/10)/10+(d+1)%10] := by
  simp [evenTail,digits,exitCarry]

theorem odd_three_formula (A B C m : Nat) :
    oddTail [A,B,C] m 2 =
      [(A+m)%10+(A+(B+C/10)/10)%10,
       (B+(A+m)/10)%10+(B+C/10)%10,
       (C+(B+(A+m)/10)/10)%10+C%10,
       4+(C+(B+(A+m)/10)/10)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem terminal_two_options (d r : Nat) (hd : d≤18) (hr : r≤1)
    (h : (d+r)/10+(d+1)%10=2) : d=1 ∨ d=10 := by
  by_cases hlo : d≤8
  · have hq : (d+r)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · by_cases h9 : d=9
    · have hq : (d+r)/10≤1 := by omega
      have hm : (d+1)%10=0 := by omega
      omega
    · have hq : (d+r)/10=1 := by omega
      have hm : (d+1)%10=d-9 := by omega
      exact Or.inr (by omega)

/-- If the genuine even raw tail ends in10,0,2, its preceding
coefficient is at most10. All four original source coefficients remain. -/
theorem even_ten_zero_predecessor_le
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (h : evenTail [a,b,c,d] l 1 0=[A,10,0,2]) : A≤10 := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  rw [even_four_formula] at h
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,10,0,2] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hA,hB,hC,hD⟩ := h
  have hd10 : d=10 := by
    rcases terminal_two_options d r hd hr hD with h1|h10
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
  have hB' : 9+(b+1)%10=10 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    have he : (b+p)/10=0 := hq0
    omega
  have hb0 : b=0 := by omega
  have hpmod : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hA' : p+a%10=A := by
    simpa only [hb0,hc9,hhigh,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceDiv,Nat.add_zero,hpmod] using hA
  have hm : a%10≤9 := by
    have hh := Nat.mod_lt a (by decide : 0<10)
    omega
  omega

private theorem five_last_source (c d q r : Nat)
    (hc : c≤18) (hd : d≤18) (hq : q≤1) (hr : r≤1)
    (hrdef : r=(c+q)/10)
    (hborder : (d+r)/10+(d+1)%10=2)
    (hfive : (d+r)%10+(c+(d+1)/10)%10=5) : c=4 ∨ c=13 := by
  have hdopts := terminal_two_options d r hd hr hborder
  rcases hdopts with hd1|hd10
  · have hdh : (d+1)/10=0 := by omega
    have hdl : (d+r)%10=1+r := by
      rw [hd1]
      exact Nat.mod_eq_of_lt (by omega)
    have he : 1+r+c%10=5 := by simpa only [hdh,hdl,Nat.add_zero] using hfive
    by_cases hlo : c≤8
    · have hr0 : r=0 := by
        have hh : (c+q)/10=0 := Nat.div_eq_of_lt (by omega)
        omega
      have hm : c%10=c := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : c=9
      · have hm : c%10=9 := by omega
        omega
      · have hr1 : r=1 := by
          have hh : (c+q)/10=1 := by omega
          omega
        have hm : c%10=c-10 := by omega
        exact Or.inr (by omega)
  · have hdh : (d+1)/10=1 := by omega
    have hdl : (d+r)%10=r := by omega
    have he : r+(c+1)%10=5 := by simpa only [hdh,hdl] using hfive
    by_cases hlo : c≤8
    · have hr0 : r=0 := by
        have hh : (c+q)/10=0 := Nat.div_eq_of_lt (by omega)
        omega
      have hm : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : c=9
      · have hm : (c+1)%10=0 := by omega
        omega
      · have hr1 : r=1 := by
          have hh : (c+q)/10=1 := by omega
          omega
        have hm : (c+1)%10=c-9 := by omega
        exact Or.inr (by omega)

/-- A genuine even raw tail ending in5,2 has penultimate coefficient
at least3; this is an inequality, not an independent carry choice. -/
theorem even_five_predecessor_ge
    (a b c d l A B : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (h : evenTail [a,b,c,d] l 1 0=[A,B,5,2]) : 3≤B := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  rw [even_four_formula] at h
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,B,5,2] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨_,hB,hC,hD⟩ := h
  have hcs := five_last_source c d q r hc hd hq hr rfl hD hC
  rcases hcs with hc4|hc13
  · have hm : (c+q)%10=4+q := by
      rw [hc4]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have hm : (c+q)%10=3+q := by omega
    omega

/-- In the true closing odd suffix, a terminal target1 immediately
before4 forces source0; the preceding target1 then forces source10. -/
theorem odd_one_one_inverse (A B C m x : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (h : oddTail [A,B,C] m 2=[x,1,1,4]) :
    B=10 ∧ C=0 ∧ (A+m)/10=1 ∧
      x=(A+m)%10+(A+1)%10 := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at h
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,1,1,4] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hx,hsecond,hlast,hborder⟩ := h
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCmod : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqmod : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC0 : C=0 := by omega
  have hq1 : q=1 := by omega
  have hsecond' : (B+p)%10+B%10=1 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hsecond
  have hB10 : B=10 := by
    have he : (B+p)/10=1 := hq1
    by_cases hBlo : B≤9
    · have hB9 : B=9 := by omega
      have hp1 : p=1 := by omega
      simp only [hB9,hp1,Nat.reduceAdd,Nat.reduceMod] at hsecond'
      omega
    · have hm0 : B%10=B-10 := by omega
      have hm1 : (B+p)%10=B+p-10 := by omega
      omega
  have hp1 : p=1 := by
    have hpmod : (B+p)%10=p := by omega
    have hBmod : B%10=0 := by omega
    omega
  refine ⟨hB10,hC0,hp1,?_⟩
  simpa only [hB10,hC0,Nat.zero_div,Nat.add_zero,Nat.reduceDiv] using hx.symm

/-- This pair uses the SAME three middle coefficients and prefix carry. -/
theorem closing_one_one_fourth_options
    (a b c d l A B C m x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,1,1,4]) :
    x=0 ∨ x=1 ∨ x=2 := by
  obtain ⟨hB10,hC0,hcarry,hx⟩ := odd_one_one_inverse A B C m x hA hB hC hm ho
  have hA10 := even_ten_zero_predecessor_le a b c d l A ha hb hc hd hl
    (by simpa only [hB10,hC0] using he)
  have hAopts : A=9 ∨ A=10 := by omega
  rcases hAopts with h9|h10
  · have hm1 : m=1 := by omega
    have hx0 : x=0 := by simpa only [h9,hm1,Nat.reduceAdd,Nat.reduceMod] using hx
    exact Or.inl hx0
  · have hm0 : (A+m)%10=m := by omega
    have hm1 : (A+1)%10=1 := by omega
    exact Or.inr (by omega)

/-- If the target penultimate coefficient is10, its preceding
coefficient is at least6 after these two complete closing windows. -/
theorem closing_ten_third_ge_six
    (a b c d l A B C m x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,y,10,4]) : 6≤y := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,y,10,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨_,hy,hz,hborder⟩ := ho
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have hh : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC5 : C=5 := by omega
  have hq0 : q=0 := by omega
  have hB3 := even_five_predecessor_ge a b c d l A B ha hb hc hd hl
    (by simpa only [hC5] using he)
  have hBp : B+p<10 := by
    have hh : (B+p)/10=0 := hq0
    omega
  have hBm : B%10=B := Nat.mod_eq_of_lt (by omega)
  have hBpm : (B+p)%10=B+p := Nat.mod_eq_of_lt hBp
  have hy' : B+p+B=y := by
    simpa only [hC5,Nat.reduceDiv,Nat.add_zero,hBm,hBpm] using hy
  omega

#print axioms even_four_formula
#print axioms odd_three_formula
#print axioms even_ten_zero_predecessor_le
#print axioms even_five_predecessor_ge
#print axioms odd_one_one_inverse
#print axioms closing_one_one_fourth_options
#print axioms closing_ten_third_ge_six
end NeutralNineCap.EightBulkClosingPairArithmetic
