import P196.W20ScalarT240.Terminal73TwelveEightFifthAlgebra

namespace W20ScalarT240.Terminal73TwelveEightTailClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem image75 (p b : Nat) :
    ((step 74 [4,6,5,18,9,p] b).take 6).getD 5 0=
      (p+1)%10+(9+(p+b)/10)%10 := by
  rfl

theorem early_forced (p b q c : Nat) (hb : b≤1) (hc : c≤1)
    (source : (p+b)/10=0) (target : (q+c)/10=0)
    (image : q=(p+1)%10+9) :
    p=9 ∧ b=0 ∧ q=9 ∧ c=0 := by
  have pSmall : p≤9 := by omega
  have qNine : q=9 := by omega
  have cZero : c=0 := by omega
  have pNine : p=9 := by omega
  have bZero : b=0 := by omega
  exact ⟨pNine,bZero,qNine,cZero⟩

theorem image76 :
    ((step 75 [10,10,11,14,8,9] 0).take 6).getD 5 0=18 := by
  rfl

theorem image77 (d : Nat) (hd : d≤1) :
    ((step 76 [1,2,4,9,17,18] d).take 5).getD 4 0=17 := by
  change (18+1)%10+(17+(18+d)/10)%10=17
  have quotient : (18+d)/10=1 := by omega
  rw [quotient]

theorem image78 (a : Nat) (ha : a≤1) :
    ((step 77 [3,6,14,7,17] a).take 5).getD 4 0=14+a := by
  change 7+(17+a)%10=14+a
  have remainder : (17+a)%10=7+a := by omega
  rw [remainder]
  omega

theorem image79 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    ((step 78 [7,13,8,16,14+a] b).take 5).getD 4 0=12+a := by
  change (14+a+1)%10+(16+(14+a+b)/10)%10=12+a
  have quotient : (14+a+b)/10=1 := by omega
  have remainder : (14+a+1)%10=5+a := by omega
  rw [quotient,remainder]
  change 5+a+7=12+a
  omega

#print axioms image75
#print axioms early_forced
#print axioms image76
#print axioms image77
#print axioms image78
#print axioms image79
end W20ScalarT240.Terminal73TwelveEightTailClosed
