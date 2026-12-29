import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightIncoming
open Terminal76Boundary Terminal56SixSixteenSixteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem selected_seventh54 (y a B t p c : Nat) (ha : a≤1) (hB : B≤1)
    (selected : OuterEleven y a B t p c ∨
      OuterSixteen y a B t p c ∨ Middle y a B t p c)
    (pEight : p=8) : t=5 ∨ t=14 := by
  unfold OuterEleven OuterSixteen Middle at selected
  omega

theorem previous_high_lower (t b : Nat) (ht : t=5 ∨ t=14) (hb : b≤1) :
    4≤(t+b)%10 := by
  rcases ht with rfl | rfl <;> omega

theorem coordinate55 (x a : Nat) :
    ((step 55 [7,6,3,5,8,8,8,x] a).take 8).getD 7 0=
      x%10+(x+a)%10 := by rfl
theorem coordinate56 (y b : Nat) :
    ((step 56 [14,12,6,10,16,16,16,y] b).take 7).getD 6 0=
      (y+1)%10+(16+(y+b)/10)%10 := by rfl
theorem coordinate57 (z c : Nat) :
    ((step 57 [8,9,7,8,14,14,z] c).take 7).getD 6 0=
      (z+1)%10+(z+c)%10 := by rfl
theorem coordinate58 (u d : Nat) :
    ((step 58 [16,18,14,17,9,9,u] d).take 7).getD 6 0=
      (u+1)%10+(9+(u+d)/10)%10 := by rfl
theorem coordinate59 (v e : Nat) :
    ((step 59 [15,16,14,13,7,9,v] e).take 7).getD 6 0=
      v%10+(v+e)%10 := by rfl
theorem coordinate60 (w f : Nat) :
    ((step 60 [11,14,10,7,15,9,w] f).take 6).getD 5 0=
      (w+1)%10+(9+(w+f)/10)%10 := by rfl

theorem seventh57_lower (y b z : Nat) (hy : y≤18) (hb : b≤1)
    (image : z=(y+1)%10+(16+(y+b)/10)%10) : 6≤z := by
  have qb : (y+b)/10≤1 := by omega
  have high : (16+(y+b)/10)%10=6+(y+b)/10 := by omega
  rw [high] at image
  omega

theorem two_zero_cuts (z c u d : Nat) (lower : 6≤z)
    (hc : c≤1) (hd : d≤1) (cut57 : (z+c)/10=0)
    (image : u=(z+1)%10+(z+c)%10)
    (cut58 : (u+d)/10=0) :
    z=9 ∧ c=0 ∧ u=9 ∧ d=0 := by
  have upper : z≤9 := by omega
  have rc : (z+c)%10=z+c := Nat.mod_eq_of_lt (by omega)
  by_cases small : z≤8
  · have rl : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [rl,rc] at image
    omega
  · have zNine : z=9 := by omega
    have cZero : c=0 := by omega
    have uNine : u=9 := by simpa only [zNine,cZero] using image
    exact ⟨zNine,cZero,uNine,by omega⟩

theorem source55_eighth_five (x a y b : Nat)
    (lower : 4≤x) (ha : a≤1) (hb : b≤1) (hy : y≤18)
    (cut55 : (x+a)/10=0)
    (image55 : y=x%10+(x+a)%10)
    (image56 : 9=(y+1)%10+(16+(y+b)/10)%10) :
    x=5 ∧ a=1 ∧ y=11 := by
  have rx : x%10=x := Nat.mod_eq_of_lt (by omega)
  have rxa : (x+a)%10=x+a := Nat.mod_eq_of_lt (by omega)
  rw [rx,rxa] at image55
  have yl : 8≤y := by omega
  by_cases small : y≤8
  · have yEight : y=8 := by omega
    have q : (8+b)/10=0 := by omega
    rw [yEight,q] at image56
    omega
  · by_cases nine : y=9
    · have q : (9+b)/10≤1 := by omega
      have high : (16+(9+b)/10)%10=6+(9+b)/10 := by omega
      rw [nine,high] at image56
      omega
    · have yTen : 10≤y := by omega
      have q : (y+b)/10=1 := by omega
      have qNext : (y+1)/10=1 := by omega
      have rem := Nat.mod_add_div (y+1) 10
      rw [qNext] at rem
      rw [q] at image56
      have yEleven : y=11 := by omega
      exact ⟨by omega,by omega,yEleven⟩

theorem last_pair : ∀ f : Fin 2,
    (5+(9+f.val)/10,
      (9+1)%10+(9+(9+f.val)/10)%10)∈[(5,9),(6,0)] := by
  decide +kernel

#print axioms selected_seventh54
#print axioms previous_high_lower
#print axioms coordinate55
#print axioms coordinate56
#print axioms coordinate57
#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms seventh57_lower
#print axioms two_zero_cuts
#print axioms source55_eighth_five
#print axioms last_pair
end W20ScalarT240.Terminal56SixSixteenSixteenEightIncoming
