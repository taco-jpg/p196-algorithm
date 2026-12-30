import P196.W20ScalarT240.Terminal69FourteenThirteenNineFifthAlgebra

namespace W20ScalarT240.Terminal69FourteenThirteenNineThreeClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem row70_three :
    Terminal69FourteenThirteenNineFifth.row70 (3 : Fin 10) (0 : Fin 2)=
      [5,10,7,9,7] := by
  decide +kernel

theorem row71_three : ∀ b : Fin 2,
    Terminal69FourteenThirteenNineFifth.row71 (3 : Fin 10) (0 : Fin 2) b=
      [13,6,8,16,16] := by
  decide +kernel

theorem row72_three : ∀ b : Fin 2,
    Terminal69FourteenThirteenNineFifth.row72 (3 : Fin 10) (0 : Fin 2) b (0 : Fin 2)=
      [7,13,17,13,13] := by
  decide +kernel

theorem shifted70_lower (u f : Nat) (hu : u≤18) (hf : f≤1) :
    7≤((step 70 [5,10,7,9,7,u] f).take 6).getD 5 0 := by
  change 7≤u%10+(7+(u+f)/10)%10
  have quotient : (u+f)/10≤1 := by omega
  have remainder : (7+(u+f)/10)%10=7+(u+f)/10 := by omega
  rw [remainder]
  omega

theorem image72 (v g : Nat) :
    ((step 71 [13,6,8,16,16,v] g).take 6).getD 5 0=
      (v+1)%10+(v+g)%10 := by
  rfl

theorem image73 (w h : Nat) :
    ((step 72 [7,13,17,13,13,w] h).take 5).getD 4 0=
      (w+1)%10+(13+(w+h)/10)%10 := by
  rfl

theorem tail_excluded
    (v g w h z : Nat) (lower : 7≤v) (hg : g≤1) (hh : h≤1)
    (source : (v+g)/10=0)
    (imageW : w=(v+1)%10+(v+g)%10)
    (imageZ : z=(w+1)%10+(13+(w+h)/10)%10)
    (choice : z=9 ∨ z=14) : False := by
  have highSmall : v+g<10 := by omega
  have upperV : v≤9 := by omega
  rw [Nat.mod_eq_of_lt highSmall] at imageW
  by_cases nine : v=9
  · subst v
    have zero : g=0 := by omega
    subst g
    change w=0+9 at imageW
    rw [imageW] at imageZ
    change z=0+(13+(9+h)/10)%10 at imageZ
    have quotient : (9+h)/10≤1 := by omega
    have remainder : (13+(9+h)/10)%10=3+(9+h)/10 := by omega
    rw [remainder] at imageZ
    omega
  · have lowSmall : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall] at imageW
    have lowerW : 15≤w := by omega
    have upperW : w≤18 := by omega
    have quotient : (w+h)/10=1 := by omega
    have remainder : (w+1)%10=w-9 := by omega
    rw [quotient,remainder] at imageZ
    change z=w-9+4 at imageZ
    omega

#print axioms row70_three
#print axioms row71_three
#print axioms row72_three
#print axioms shifted70_lower
#print axioms image72
#print axioms image73
#print axioms tail_excluded
end W20ScalarT240.Terminal69FourteenThirteenNineThreeClosed
