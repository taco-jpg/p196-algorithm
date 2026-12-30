import P196.W20ScalarT240.Terminal65SeventeenSevenEdgeFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturn
open Terminal76Boundary Terminal57FiveFifteenFourteenNext
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fixed_low_rows : ∀ b : Fin 2,
    low62 (1 : Fin 2)=[15,17,5,4,4] ∧
    low63 (1 : Fin 2) b=[7,14,13,9,8] ∧
    low64 (1 : Fin 2) b (0 : Fin 2)=[15,9,7,9,17] := by
  decide +kernel

theorem sixth62_image (y a : Nat) :
    (step 61 [7,8,12,11,11,y] a).getD 5 0=
      (y+1)%10+(y+a)%10 := by
  rfl

theorem sixth63_image (t b : Nat) :
    (step 62 [15,17,5,4,4,t] b).getD 5 0=
      t%10+(4+(t+b)/10)%10 := by
  rfl

theorem sixth64_image (z c : Nat) :
    (step 63 [7,14,13,9,8,z] c).getD 5 0=
      z%10+(z+c)%10 := by
  rfl

theorem fifth65_image (w d : Nat) :
    (step 64 [15,9,7,9,17,w] d).getD 4 0=
      (w+1)%10+(17+(w+d)/10)%10 := by
  rfl

theorem first_small_bound (y a : Nat) (hy : y≤12) (ha : a≤1)
    (source : (y+a)/10=1) :
    (y+1)%10+(y+a)%10≤6 := by
  have values : y=9 ∨ y=10 ∨ y=11 ∨ y=12 := by omega
  have bits : a=0 ∨ a=1 := by omega
  rcases values with rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

theorem second_small_bound (t b : Nat) (ht : t≤6) (hb : b≤1) :
    (t+b)/10=0 ∧ t%10+(4+(t+b)/10)%10=t+4 := by
  have quotient : (t+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have reduced : t%10=t := Nat.mod_eq_of_lt (by omega)
  exact ⟨quotient,by simp only [quotient,reduced]⟩

theorem third_small_bound (z c : Nat) (lower : 4≤z) (hc : c≤1)
    (middle : (z+c)/10=0) :
    8≤z%10+(z+c)%10 ∧ z%10+(z+c)%10≤18 := by
  have small : z+c<10 := by omega
  have zsmall : z<10 := by omega
  rw [Nat.mod_eq_of_lt zsmall,Nat.mod_eq_of_lt small]
  omega

theorem last_small_bound (w d : Nat) (lower : 8≤w) (upper : w≤18) (hd : d≤1) :
    7≤(w+1)%10+(17+(w+d)/10)%10 ∧
      (w+1)%10+(17+(w+d)/10)%10≤17 := by
  have quotient : (w+d)/10≤1 := by omega
  have cases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  have reduced : (17+(w+d)/10)%10=7+(w+d)/10 := by
    rcases cases with hzero | hone
    · simp only [hzero]
    · simp only [hone]
  have remainder : (w+1)%10<10 := Nat.mod_lt _ (by decide)
  rw [reduced]
  omega

theorem seventh57_image (x f : Nat) :
    (step 56 [14,12,15,9,7,18,6,x] f).getD 6 0=
      x%10+(6+(x+f)/10)%10 := by
  rfl

theorem seventh58_image (s g : Nat) :
    (step 57 [8,9,5,17,16,15,s] g).getD 6 0=
      (s+1)%10+(s+g)%10 := by
  rfl

theorem seventh59_image (u h : Nat) :
    (step 58 [16,18,11,15,14,12,u] h).getD 6 0=
      (u+1)%10+(12+(u+h)/10)%10 := by
  rfl

theorem seventh60_image (v i : Nat) :
    (step 59 [15,16,11,8,11,8,v] i).getD 6 0=
      v%10+(v+i)%10 := by
  rfl

theorem sixth61_image (w j : Nat) :
    (step 60 [11,14,3,18,2,18,w] j).getD 5 0=
      (w+1)%10+(18+(w+j)/10)%10 := by
  rfl

theorem next57_upper (x f : Nat) (hx : x≤18) (hf : f≤1) :
    x%10+(6+(x+f)/10)%10≤16 := by
  have quotient : (x+f)/10≤1 := by omega
  have reduced : (6+(x+f)/10)%10=6+(x+f)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have remainder : x%10<10 := Nat.mod_lt _ (by decide)
  rw [reduced]
  omega

theorem next58_upper (s g : Nat) (hs : s≤16) (hg : g≤1)
    (source : (s+g)/10=1) :
    (s+1)%10+(s+g)%10≤14 := by
  have lower : 9≤s := by omega
  by_cases nine : s≤9
  · have value : s=9 := by omega
    have bit : g=1 := by omega
    subst s
    subst g
    decide
  · have quotient : (s+1)/10=1 := by omega
    have first := Nat.mod_add_div (s+1) 10
    have second := Nat.mod_add_div (s+g) 10
    rw [quotient] at first
    rw [source] at second
    omega

theorem next59_upper (u h : Nat) (hu : u≤14) (hh : h≤1) :
    (u+1)%10+(12+(u+h)/10)%10≤11 := by
  by_cases small : u≤8
  · have quotient : (u+h)/10=0 := Nat.div_eq_of_lt (by omega)
    have reduced : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rw [quotient,reduced]
    omega
  · by_cases nine : u=9
    · subst u
      have bits : h=0 ∨ h=1 := by omega
      rcases bits with rfl | rfl <;> decide
    · have quotient : (u+h)/10=1 := by omega
      have quotientNext : (u+1)/10=1 := by omega
      have divided := Nat.mod_add_div (u+1) 10
      rw [quotientNext] at divided
      rw [quotient]
      omega

theorem next61_upper (v i j : Nat) (hv : v≤11) (hi : i≤1) (hj : j≤1)
    (source : (v+i)/10=1) :
    let w := v%10+(v+i)%10
    (w+1)%10+(18+(w+j)/10)%10≤12 := by
  have values : v=9 ∨ v=10 ∨ v=11 := by omega
  have ibits : i=0 ∨ i=1 := by omega
  have jbits : j=0 ∨ j=1 := by omega
  rcases values with rfl | rfl | rfl <;>
    rcases ibits with rfl | rfl <;>
    rcases jbits with rfl | rfl <;> dsimp only <;> omega

#print axioms fixed_low_rows
#print axioms sixth62_image
#print axioms sixth63_image
#print axioms sixth64_image
#print axioms fifth65_image
#print axioms first_small_bound
#print axioms second_small_bound
#print axioms third_small_bound
#print axioms last_small_bound
#print axioms seventh57_image
#print axioms seventh58_image
#print axioms seventh59_image
#print axioms seventh60_image
#print axioms sixth61_image
#print axioms next57_upper
#print axioms next58_upper
#print axioms next59_upper
#print axioms next61_upper
end W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturn
