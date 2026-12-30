import P196.W20ScalarT240.Terminal57FiveSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSeventh
open Terminal76Boundary ColumnNormalization Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low6 (j : Fin 3) (x p y : Nat) : Nat :=
  (y+(p+(x+low3 j)/10)/10)/10

theorem seventh_image (j : Fin 3) (x p y r eta : Nat) :
    (step 54 (source54 j x p y ++ [r]) eta).getD 6 0=
      (r+low6 j x p y)%10+(y+(r+eta)/10)%10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with hj | hj | hj
  · have same : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have same : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have same : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem delayed_offset (j : Fin 3) (x p y a z : Nat)
    (hx : x=8 ∨ x=17) (hp : p=5 ∨ p=14)
    (hy : y≤18) (ha : a≤1) (lower : 5≤z) (upper : z≤9)
    (image : (image55 j x p y a).getD 5 0=z) :
    (y+a)%10+5=z := by
  have coords := image55_coordinates j x p y a
  have scalar := coords.2.2.symm.trans image
  have hL : low3 j≤1 := by
    have values := low3_bound j
    omega
  have cut4 : (x+low3 j)/10≤1 := by
    rcases hx with rfl | rfl <;> omega
  rcases hp with rfl | rfl
  · have low : (5+(x+low3 j)/10)/10=0 := by omega
    have high : (5+a)%10=5+a := Nat.mod_eq_of_lt (by omega)
    simp only [low,Nat.add_zero,high] at scalar
    have amod : a%10=a := Nat.mod_eq_of_lt (by omega)
    have small : y%10+a<10 := by omega
    have add := Nat.add_mod y a 10
    have reflected : (y+a)%10=y%10+a := by
      simpa only [amod,Nat.mod_eq_of_lt small] using add
    rw [reflected]
    omega
  · have low : (14+(x+low3 j)/10)/10=1 := by omega
    have high : (14+a)%10=4+a := by omega
    simp only [low,high] at scalar
    have bits : a=0 ∨ a=1 := by omega
    rcases bits with rfl | rfl
    · have notNine : y≠9 := by
        intro eq
        subst y
        omega
      have ranges : y≤8 ∨ 10≤y := by omega
      rcases ranges with small | large
      · have h0 : y%10=y := Nat.mod_eq_of_lt (by omega)
        have h1 : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
        simp only [Nat.add_zero,h0,h1] at scalar ⊢ <;> omega
      · have h0 : y%10=y-10 := by omega
        have h1 : (y+1)%10=y-9 := by omega
        simp only [Nat.add_zero,h0,h1] at scalar ⊢ <;> omega
    · omega

theorem adjacent_bounds (j : Fin 3) (x p y a R eta z r : Nat)
    (offset : (y+a)%10+5=z)
    (same : (R+eta)/10=a)
    (image : r=(R+low6 j x p y)%10+(y+(R+eta)/10)%10) :
    z≤r+5 ∧ r≤z+4 := by
  have digit : (R+low6 j x p y)%10<10 := Nat.mod_lt _ (by decide)
  rw [same] at image
  omega

theorem twelve_forces_nine (z a r alpha : Nat)
    (lower : 5≤z) (upper : z≤9) (ab : a≤1) (alphab : alpha≤1)
    (old5 : (z+a)/10=0)
    (u12 : Terminal55SevenSixth.sixth56 z a=12)
    (old6 : (r+alpha)/10=a)
    (incoming : r≤z+4) :
    z=5 ∧ a=1 ∧ r=9 ∧ alpha=1 ∧
      Terminal55SevenSeventh.seventh56 z r alpha=9 := by
  have small : z+a<10 := by omega
  have high : (z+a)%10=z+a := Nat.mod_eq_of_lt small
  have zNotNine : z≠9 := by
    intro eq
    have azero : a=0 := by omega
    subst z
    subst a
    change 9=12 at u12
    omega
  have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
  simp only [Terminal55SevenSixth.sixth56,low,high] at u12
  have zFive : z=5 := by omega
  have aOne : a=1 := by omega
  have rNine : r=9 := by omega
  have alphaOne : alpha=1 := by omega
  refine ⟨zFive,aOne,rNine,alphaOne,?_⟩
  simpa only [zFive,rNine,alphaOne] using
    (show Terminal55SevenSeventh.seventh56 5 9 1=9 from rfl)

theorem fifth_projection (u b : Nat) (bb : b≤1)
    (range : u=9 ∨ (11≤u ∧ u≤18)) (notTwelve : u≠12) :
    9≤Terminal55SevenSixth.fifth57 7 u b ∧
    Terminal55SevenSixth.fifth57 7 u b≤17 ∧
    Terminal55SevenSixth.fifth57 7 u b≠10 := by
  rcases range with rfl | large
  · have bit : (9+b)/10≤1 := by omega
    unfold Terminal55SevenSixth.fifth57
    omega
  · have quotient : (u+b)/10=1 := by omega
    have remainder : u%10=u-10 := by omega
    simp only [Terminal55SevenSixth.fifth57,quotient,remainder]
    omega

#print axioms seventh_image
#print axioms delayed_offset
#print axioms adjacent_bounds
#print axioms twelve_forces_nine
#print axioms fifth_projection
end W20ScalarT240.Terminal57FiveSeventeenSeventh
