import P196.NeutralNineCap.EightBulkClosingPair

/-! A symbolic bound for the remaining small odd third coefficients.
This extends the scalar closing pair without changing its frozen source.
The physical wrapper uses the original shared middle row and full return. -/
namespace NeutralNineCap.EightBulkClosingOddThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingClosingTerminalTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPairArithmetic
    `NeutralNineCap.EightBulkClosingPairArithmetic.terminal_two_options))

macro "existingClosingSuffixPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_suffix_pair))

macro "existingClosingActualWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_closing_windows))

private theorem even_zero_middle_le
    (a b c d l A B : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hB10 : 10≤B)
    (h : evenTail [a,b,c,d] l 1 0=[A,B,0,2]) : A≤B := by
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
     (d+r)/10+(d+1)%10]=[A,B,0,2] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hA,hB,hC,hD⟩ := h
  have hd10 : d=10 := by
    rcases existingClosingTerminalTwo d r hd hr hD with h1|h10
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
  have hB' : 9+(b+1)%10=B := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    have he : (b+p)/10=0 := hq0
    omega
  have hb8 : b≤8 := by
    by_cases h9 : b=9
    · have hm : (b+1)%10=0 := by omega
      omega
    · omega
  have hbh : (b+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hbm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  have hbpm : (b+p)%10=b+p := Nat.mod_eq_of_lt (by omega)
  have hA' : b+p+a%10=A := by
    simpa only [hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,hbh,
      Nat.add_zero,hbpm] using hA
  have ham : a%10≤9 := by
    have hh := Nat.mod_lt a (by decide : 0<10)
    omega
  omega

private theorem odd_small_inverse
    (A B C m x j : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1) (hj : j≤2)
    (h : oddTail [A,B,C] m 2=[x,2*j+1,1,4]) :
    C=0 ∧ B=j+10 ∧ (A+m)/10=1 ∧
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
     (C+q)%10+C%10,4+r]=[x,2*j+1,1,4] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hx,hsecond,hlast,hborder⟩ := h
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC0 : C=0 := by omega
  have hq1 : q=1 := by omega
  have hsecond' : (B+p)%10+B%10=2*j+1 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hsecond
  have hB10 : 10≤B := by
    have he : (B+p)/10=1 := hq1
    by_cases hlo : B≤9
    · have hB9 : B=9 := by omega
      have hp1 : p=1 := by omega
      have hmB : B%10=9 := by omega
      have hmBp : (B+p)%10=0 := by omega
      omega
    · omega
  have hmB : B%10=B-10 := by omega
  have hmBp : (B+p)%10=B+p-10 := by omega
  have hp1 : p=1 := by omega
  have hBj : B=j+10 := by omega
  have hBd : B/10=1 := by omega
  refine ⟨hC0,hBj,hp1,?_⟩
  simpa only [hC0,Nat.zero_div,Nat.add_zero,hBd] using hx.symm

/-- For target third1,3,5 and penultimate1, the two closing windows bound
the preceding target coefficient by2,4,6 respectively. -/
theorem closing_small_odd_third_bound
    (a b c d l A B C m x j : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1) (hj : j≤2)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,2*j+1,1,4]) : x≤2*j+2 := by
  obtain ⟨hC0,hBj,hcarry,hx⟩ :=
    odd_small_inverse A B C m x j hA hB hC hm hj ho
  have hB10 : 10≤B := by omega
  have hAB := even_zero_middle_le a b c d l A B ha hb hc hd hl hB10
    (by simpa only [hC0] using he)
  have hA9 : 9≤A := by omega
  by_cases he9 : A=9
  · have hm1 : m=1 := by omega
    have hx0 : x=0 := by
      simpa only [he9,hm1,Nat.reduceAdd,Nat.reduceMod] using hx
    omega
  · have hA10 : 10≤A := by omega
    have hAm : (A+m)%10=A+m-10 := by omega
    have hA1 : (A+1)%10=A-9 := by omega
    omega

/-- The scalar bound is attached to the actual final two rows of the
unchanged positive304*k family, using the same middle prefix carry. -/
theorem returning_full_small_odd_third_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x j : Nat) (hj : j≤2)
    (hroot : word 0++R 0=P0++[x,2*j+1,1,4]) : x≤2*j+2 := by
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := existingClosingActualWindows k R hk h
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    existingClosingSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9
      x (2*j+1) 1 hlen he ho hroot
  have ha : a≤18 := hXb a (by change a∈X; rw [hX]; simp)
  have hb : b≤18 := hXb b (by change b∈X; rw [hX]; simp)
  have hc : c≤18 := hXb c (by change c∈X; rw [hX]; simp)
  have hd : d≤18 := hXb d (by change d∈X; rw [hX]; simp)
  have hA : A≤18 := hYb A (by change A∈Y; rw [hY]; simp)
  have hB : B≤18 := hYb B (by change B∈Y; rw [hY]; simp)
  have hC : C≤18 := hYb C (by change C∈Y; rw [hY]; simp)
  have hP : exitCarry P 1≤1 :=
    exit_bound P 1 (by decide) (fun t ht => hXb t (by
      change t∈X
      rw [hX]
      exact List.mem_append_left _ ht))
  have hW : exitCarry W 0≤1 :=
    exit_bound W 0 (by decide) (fun t ht => hYb t (by
      change t∈Y
      rw [hY]
      exact List.mem_append_left _ ht))
  exact closing_small_odd_third_bound a b c d (exitCarry P 1)
    A B C (exitCarry W 0) x j ha hb hc hd hP hA hB hC hW hj heT hoT

#print axioms closing_small_odd_third_bound
#print axioms returning_full_small_odd_third_bound
end NeutralNineCap.EightBulkClosingOddThird
