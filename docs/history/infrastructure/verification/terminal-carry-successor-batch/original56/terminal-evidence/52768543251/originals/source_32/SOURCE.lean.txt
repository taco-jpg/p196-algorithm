import P196.W20ScalarT240.Terminal57FiveSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra
import P196.W20ScalarT240.Terminal55SevenForwardJoinAlgebra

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
    (y+(y+a)/10)%10+5=z := by
  have coords := image55_coordinates j x p y a
  have scalar := coords.2.2.symm.trans image
  have hL : low3 j≤1 := by
    have values := low3_bound j
    omega
  have cut4 : (x+low3 j)/10≤1 := by
    rcases hx with rfl | rfl <;> omega
  have hb : (y+a)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have low : (5+(x+low3 j)/10)/10=0 := by omega
    have high : (5+(y+a)/10)%10=5+(y+a)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [low,Nat.add_zero,high] at scalar
    have amod : ((y+a)/10)%10=(y+a)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have small : y%10+(y+a)/10<10 := by omega
    have add := Nat.add_mod y ((y+a)/10) 10
    have reflected : (y+(y+a)/10)%10=y%10+(y+a)/10 := by
      simpa only [amod,Nat.mod_eq_of_lt small] using add
    rw [reflected]
    omega
  · have low : (14+(x+low3 j)/10)/10=1 := by omega
    have high : (14+(y+a)/10)%10=4+(y+a)/10 := by omega
    simp only [low,high] at scalar
    have bits : (y+a)/10=0 ∨ (y+a)/10=1 := by omega
    rcases bits with zero | one
    · rw [zero] at scalar ⊢
      have notNine : y≠9 := by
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
    · rw [one] at scalar ⊢
      omega

/-- Conditional legacy lemma; the actual producer now uses
`adjacent_actual_bounds` with its separate inlet and quotient. -/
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
    rw [azero] at u12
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


/-- Concrete negative control for the retired inlet/quotient identification.
This is a scalar counterexample, not an actual caps witness. -/
theorem withdrawn_delayed_offset_counterexample :
    (image55 (0 : Fin 3) 8 5 4 1).getD 5 0=9 ∧
      ¬ ((4+1)%10+5=9) := by
  decide +kernel

private theorem reflected_quotient (y a : Nat) (hy : y≤18) (ha : a≤1) :
    (y+(y+a)/10)/10=(y+a)/10 := by
  have hcases : (y+a)/10=0 ∨ (y+a)/10=1 := by omega
  rcases hcases with zero | one
  · rw [zero]
    omega
  · rw [one]
    omega

theorem offset_balance (y a z : Nat) (hy : y≤18) (ha : a≤1)
    (offset : (y+(y+a)/10)%10+5=z) :
    (y+a)%10+5+(y+a)/10=z+a := by
  have aligned := reflected_quotient y a hy ha
  have first := Nat.mod_add_div (y+a) 10
  have second := Nat.mod_add_div (y+(y+a)/10) 10
  rw [aligned] at second
  omega

private theorem low6_large (j : Fin 3) (x p y : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (lower : 10≤y) :
    low6 j x p y=1 := by
  have bound : low3 j≤1 := by
    have hcases := low3_bound j
    omega
  unfold low6
  omega

private theorem low6_small (j : Fin 3) (x p y : Nat)
    (hx : x≤18) (hp : p≤18) (upper : y≤8) :
    low6 j x p y=0 := by
  have bound : low3 j≤1 := by
    have hcases := low3_bound j
    omega
  unfold low6
  omega

theorem adjacent_balance (j : Fin 3) (x p y a R eta z r : Nat)
    (hy : y≤18) (ha : a≤1)
    (offset : (y+(y+a)/10)%10+5=z)
    (same : (R+eta)/10=a)
    (image : r=(R+low6 j x p y)%10+(y+(R+eta)/10)%10) :
    r+5+(y+a)/10=z+a+(R+low6 j x p y)%10 := by
  have balance := offset_balance y a z hy ha offset
  rw [same] at image
  omega

theorem adjacent_actual_bounds (j : Fin 3) (x p y a R eta z r : Nat)
    (hy : y≤18) (ha : a≤1)
    (offset : (y+(y+a)/10)%10+5=z)
    (same : (R+eta)/10=a)
    (image : r=(R+low6 j x p y)%10+(y+(R+eta)/10)%10) :
    z≤r+6 ∧ r≤z+5 := by
  have balance := adjacent_balance j x p y a R eta z r hy ha offset same image
  have digit : (R+low6 j x p y)%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (y+a)/10≤1 := by omega
  omega

theorem lower_boundary (j : Fin 3) (x p y a R eta z r : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18)
    (ha : a≤1) (hR : R≤18) (heta : eta≤1)
    (offset : (y+(y+a)/10)%10+5=z)
    (same : (R+eta)/10=a)
    (image : r=(R+low6 j x p y)%10+(y+(R+eta)/10)%10)
    (equality : z=r+6) :
    a=0 ∧ R=9 ∧ eta=0 ∧ low6 j x p y=1 := by
  have balance := adjacent_balance j x p y a R eta z r hy ha offset same image
  have digit : (R+low6 j x p y)%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (y+a)/10≤1 := by omega
  have aZero : a=0 := by omega
  have high : (y+a)/10=1 := by omega
  have zero : (R+low6 j x p y)%10=0 := by omega
  have yLower : 10≤y := by omega
  have low := low6_large j x p y hx hp hy yLower
  rw [low] at zero
  have Rnine : R=9 := by omega
  have etaZero : eta=0 := by omega
  exact ⟨aZero,Rnine,etaZero,low⟩

theorem upper_boundary (j : Fin 3) (x p y a R eta z r : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18)
    (ha : a≤1) (hR : R≤18) (heta : eta≤1)
    (offset : (y+(y+a)/10)%10+5=z)
    (same : (R+eta)/10=a)
    (image : r=(R+low6 j x p y)%10+(y+(R+eta)/10)%10)
    (equality : r=z+5) :
    a=1 ∧ R=9 ∧ eta=1 ∧ low6 j x p y=0 := by
  have balance := adjacent_balance j x p y a R eta z r hy ha offset same image
  have digit : (R+low6 j x p y)%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (y+a)/10≤1 := by omega
  have aOne : a=1 := by omega
  have high : (y+a)/10=0 := by omega
  have nine : (R+low6 j x p y)%10=9 := by omega
  have yUpper : y≤8 := by omega
  have low := low6_small j x p y hx hp yUpper
  rw [low,Nat.add_zero] at nine
  have Rnine : R=9 := by omega
  have etaOne : eta=1 := by omega
  exact ⟨aOne,Rnine,etaOne,low⟩

theorem low7_image (j : Fin 3) (x p y R : Nat) (ell : Fin 2) :
    lowCarryAt (source54 j x p y ++ [R]) ell.val 7=
      (R+low6 j x p y)/10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with zero | one | two
  · have same : j=(0 : Fin 3) := Fin.ext zero
    subst j
    have he : ell.val=0 ∨ ell.val=1 := by omega
    rcases he with zero | one
    · have same : ell=(0 : Fin 2) := Fin.ext zero
      subst ell
      rfl
    · have same : ell=(1 : Fin 2) := Fin.ext one
      subst ell
      rfl
  · have same : j=(1 : Fin 3) := Fin.ext one
    subst j
    have he : ell.val=0 ∨ ell.val=1 := by omega
    rcases he with zero | one
    · have same : ell=(0 : Fin 2) := Fin.ext zero
      subst ell
      rfl
    · have same : ell=(1 : Fin 2) := Fin.ext one
      subst ell
      rfl
  · have same : j=(2 : Fin 3) := Fin.ext two
    subst j
    have he : ell.val=0 ∨ ell.val=1 := by omega
    rcases he with zero | one
    · have same : ell=(0 : Fin 2) := Fin.ext zero
      subst ell
      rfl
    · have same : ell=(1 : Fin 2) := Fin.ext one
      subst ell
      rfl

theorem twelve_source (z a : Nat)
    (lower : 5≤z) (upper : z≤9) (ha : a≤1)
    (old5 : (z+a)/10=0)
    (u12 : Terminal55SevenSixth.sixth56 z a=12) :
    z=5 ∧ a=1 := by
  have small : z+a<10 := by omega
  have high : (z+a)%10=z+a := Nat.mod_eq_of_lt small
  have notNine : z≠9 := by
    intro eq
    have azero : a=0 := by omega
    subst z
    subst a
    change 9=12 at u12
    omega
  have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
  simp only [Terminal55SevenSixth.sixth56,low,high] at u12
  omega

theorem twelve_zero_join_excluded :
    ¬ Terminal55SevenForwardJoin.Joint 7 12 0 := by
  simp [Terminal55SevenForwardJoin.Joint,Terminal55SevenForwardJoin.table7]

#print axioms withdrawn_delayed_offset_counterexample
#print axioms offset_balance
#print axioms adjacent_actual_bounds
#print axioms lower_boundary
#print axioms upper_boundary
#print axioms low7_image
#print axioms twelve_source
#print axioms twelve_zero_join_excluded

theorem nine_eight_join_excluded :
    ¬ Terminal55SevenForwardJoin.Joint 7 9 8 := by
  simp [Terminal55SevenForwardJoin.Joint,Terminal55SevenForwardJoin.table7]

#print axioms nine_eight_join_excluded

end W20ScalarT240.Terminal57FiveSeventeenSeventh
