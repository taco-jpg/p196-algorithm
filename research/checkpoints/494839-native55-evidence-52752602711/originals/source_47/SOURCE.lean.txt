import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenSixthAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal57FiveSeventeenIncoming
open ColumnNormalization Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem nine_fourth_source (x B L : Nat)
    (hx : x≤18) (hB : B≤1) (hL : L=0 ∨ L=1)
    (image : (x+L)%10+(6+9*L+(x+B)/10)%10=9) :
    x=3 ∨ x=12 := by
  have hq : (x+B)/10=0 ∨ (x+B)/10=1 := by omega
  rcases hL with rfl | rfl <;>
    rcases hq with hq | hq <;>
    simp only [hq] at image <;> omega

theorem nine_thirteen_source (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=9)
    (fifth : (image55 j x p y a).getD 4 0=13) :
    x=3 ∧ p=9 ∧ (y+a)/10=1 := by
  have coords := image55_coordinates j x p y a
  have hC : (y+a)/10≤1 := by omega
  have hB : (p+(y+a)/10)/10≤1 := by omega
  have hL := low3_bound j
  have hLle : low3 j≤1 := by omega
  have four := nine_fourth_source x ((p+(y+a)/10)/10) (low3 j)
    hx hB hL (coords.1.symm.trans fourth)
  have five := coords.2.1.symm.trans fifth
  rcases four with rfl | rfl
  · have low : (3+low3 j)/10=0 := by omega
    have high : (3+(p+(y+a)/10)/10)%10=3+(p+(y+a)/10)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [low,Nat.add_zero,high] at five
    have rem : p%10<10 := Nat.mod_lt _ (by decide)
    have bOne : (p+(y+a)/10)/10=1 := by omega
    have pNine : p=9 := by omega
    have cOne : (y+a)/10=1 := by omega
    exact ⟨rfl,pNine,cOne⟩
  · have low : (12+low3 j)/10=1 := by omega
    have high : (12+(p+(y+a)/10)/10)%10=2+(p+(y+a)/10)/10 := by omega
    simp only [low,high] at five
    have rem : (p+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

theorem low_five (j : Fin 3) (y : Fin 19) (ell : Fin 2) :
    lowCarryAt (source54 j 3 9 y.val) ell.val 5=0 := by
  have checked : ∀ j : Fin 3, ∀ y : Fin 19, ∀ ell : Fin 2,
      lowCarryAt (source54 j 3 9 y.val) ell.val 5=0 := by
    decide +kernel
  exact checked j y ell

theorem fourteen_thirteen_source (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=13) :
    (x=8 ∨ x=17) ∧ (p=5 ∨ p=14) ∧
      4≤(image55 j x p y a).getD 5 0 ∧
      ((image55 j x p y a).getD 5 0=4 → p=14 ∧ y=9 ∧ a=0) := by
  have coords := image55_coordinates j x p y a
  have hC : (y+a)/10≤1 := by omega
  have hB : (p+(y+a)/10)/10≤1 := by omega
  have hL := low3_bound j
  have hLle : low3 j≤1 := by omega
  have four := fourth_fourteen_source x ((p+(y+a)/10)/10) (low3 j)
    hx hB hL (coords.1.symm.trans fourth)
  have five := coords.2.1.symm.trans fifth
  have pvalues : p=5 ∨ p=14 := by
    have hBcases : (p+(y+a)/10)/10=0 ∨ (p+(y+a)/10)/10=1 := by omega
    rcases four with rfl | rfl
    · have low : (8+low3 j)/10=0 := by omega
      rcases hBcases with h | h <;>
        simp only [low,h] at five <;> omega
    · have low : (17+low3 j)/10=1 := by omega
      rcases hBcases with h | h <;>
        simp only [low,h] at five <;> omega
  have reflected : 4≤(p+(y+a)/10)%10 := by
    rcases pvalues with rfl | rfl <;> omega
  have lower : 4≤(image55 j x p y a).getD 5 0 := by
    rw [coords.2.2]
    omega
  refine ⟨four,pvalues,lower,?_⟩
  intro sixth
  have image := coords.2.2.symm.trans sixth
  rcases pvalues with rfl | rfl
  · have high : (5+(y+a)/10)%10=5+(y+a)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [high] at image
    omega
  · have carry4 : (x+low3 j)/10≤1 := by omega
    have low : (14+(x+low3 j)/10)/10=1 := by omega
    have high : (14+(y+a)/10)%10=4+(y+a)/10 := by omega
    simp only [low,high] at image
    have cZero : (y+a)/10=0 := by omega
    have yNine : y=9 := by omega
    have aZero : a=0 := by omega
    exact ⟨rfl,yNine,aZero⟩

private theorem low_six_checked : ∀ j : Fin 3, ∀ ell : Fin 2,
    lowCarryAt (source54 j 8 14 9) ell.val 6=1 ∧
    lowCarryAt (source54 j 17 14 9) ell.val 6=1 := by
  decide +kernel

theorem low_six (j : Fin 3) (x : Nat) (hx : x=8 ∨ x=17) (ell : Fin 2) :
    lowCarryAt (source54 j x 14 9) ell.val 6=1 := by
  rcases hx with rfl | rfl
  · exact (low_six_checked j ell).1
  · exact (low_six_checked j ell).2

theorem four_inlet_zero (a u e : Nat) (ha : a≤1)
    (image : u=Terminal55SevenSixth.sixth56 4 a)
    (saved : Terminal55SevenSixth.SeventeenBounds u e) : a=0 := by
  have rem : (4+a)%10=4+a := Nat.mod_eq_of_lt (by omega)
  have value : u=9+a := by
    simp only [Terminal55SevenSixth.sixth56,rem] at image
    omega
  rcases saved.1 with small | large <;> omega

theorem surviving_sixth (z a : Nat) (hz : 5≤z) (hz9 : z≤9) (ha : a≤1)
    (cut : (z+a)/10=0) :
    Terminal55SevenSixth.sixth56 z a=9 ∨
      (11≤Terminal55SevenSixth.sixth56 z a ∧
        Terminal55SevenSixth.sixth56 z a≤18) := by
  have source : z+a<10 := by omega
  have high : (z+a)%10=z+a := Nat.mod_eq_of_lt source
  by_cases nine : z=9
  · have azero : a=0 := by omega
    subst z
    subst a
    exact Or.inl rfl
  · have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    simp only [Terminal55SevenSixth.sixth56,low,high]
    exact Or.inr ⟨by omega,by omega⟩

#print axioms nine_fourth_source
#print axioms nine_thirteen_source
#print axioms low_five
#print axioms fourteen_thirteen_source
#print axioms low_six
#print axioms four_inlet_zero
#print axioms surviving_sixth
end W20ScalarT240.Terminal57FiveSeventeenIncoming
