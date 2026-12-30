import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eight_low55 : ∀ b : Fin 2,
    (Terminal56SixSixteenSixteenTwoOneNinth.row55 8 0 b).getD 8 0=8 := by
  decide +kernel

theorem eight_rows :
    Terminal56SixSixteenSixteenTwoOneNinth.row54 8 1=[5,1,11,12,14,12,9,0,18] ∧
    ∀ b : Fin 2,
      Terminal56SixSixteenSixteenTwoOneNinth.row55 8 1 b=[7,6,3,5,8,8,2,10,9] := by
  decide +kernel

theorem incoming_inverse (n p k L : Nat)
    (hn : n=8 ∨ n=17) (hp : p≤18) (hk : k≤1) (hL : L≤1)
    (image : (p+(n+L)/10)%10+(n+(p+k)/10)%10=8) :
    p=0 ∨ (p=9 ∧ k=1) := by
  have qBound : (p+k)/10≤1 := by omega
  rcases hn with rfl | rfl
  · have low : (8+L)/10=0 := by omega
    have high : (8+(p+k)/10)%10=8+(p+k)/10 := by
      apply Nat.mod_eq_of_lt
      omega
    rw [low,Nat.add_zero,high] at image
    have qnonneg : 0≤(p+k)/10 := Nat.zero_le _
    have remnonneg : 0≤p%10 := Nat.zero_le _
    have qzero : (p+k)/10=0 := by omega
    have small : p<10 := by omega
    have digit : p%10=p := Nat.mod_eq_of_lt small
    rw [digit] at image
    exact Or.inl (by omega)
  · have low : (17+L)/10=1 := by omega
    have high : (17+(p+k)/10)%10=7+(p+k)/10 := by omega
    rw [low,high] at image
    by_cases small : p≤8
    · have digit : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
      have qzero : (p+k)/10=0 := by omega
      rw [digit] at image
      exact Or.inl (by omega)
    · by_cases nine : p=9
      · rw [nine] at image
        exact Or.inr ⟨nine,by omega⟩
      · have qone : (p+k)/10=1 := by omega
        have pquotient : (p+1)/10=1 := by omega
        omega

theorem source_low : ∀ L : Fin 2,
    (norm [12,10,5,6,7,6,4,10,8] L.val).2=0 ∧
    (norm [12,10,5,6,7,6,4,10,8,9] L.val).2=0 := by
  decide +kernel

theorem middle_high : ∀ L : Fin 2,
    (norm [5,1,11,12,14,12,9,0,18,9] L.val).2=1 := by
  decide +kernel

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,5,6,7,6,4,10,8,x.val] a.val).take 10
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 10
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 10
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 9
def row58 (x : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 57 (row57 x a b c d) e.val).take 9
def row59 (x : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 58 (row58 x a b c d e) f.val).take 9

theorem high_row : row54 9 1=[5,1,11,12,14,12,9,0,18,9] := by
  decide +kernel

theorem high_gates : ∀ b c : Fin 2,
    ((row55 9 1 b).getD 9 0+c.val)/10=1 →
    b.val=1 ∧ c.val=1 := by
  decide +kernel

theorem low_future : ∀ b d e f : Fin 2,
    (row55 10 0 b).getD 9 0=9 ∧
    (row56 10 0 b 1).getD 9 0=0 ∧
    (row57 10 0 b 1 d).getD 8 0=0 ∧
    (row59 10 0 b 1 d e f).getD 8 0=2+e.val := by
  decide +kernel

theorem late_four : ∀ f h : Fin 2,
    (Terminal56SixSixteenSixteenTwoOneNinth.row61 9 1 0 0 f 0 h).getD 6 0=4 := by
  decide +kernel

#print axioms eight_low55
#print axioms eight_rows
#print axioms incoming_inverse
#print axioms source_low
#print axioms middle_high
#print axioms high_row
#print axioms high_gates
#print axioms low_future
#print axioms late_four
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosed
