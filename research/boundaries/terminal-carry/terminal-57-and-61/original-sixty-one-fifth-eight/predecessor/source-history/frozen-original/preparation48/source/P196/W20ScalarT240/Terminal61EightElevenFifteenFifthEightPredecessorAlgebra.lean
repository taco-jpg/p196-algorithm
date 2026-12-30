import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessor
open Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourceCases (m z a u : Nat) : Prop :=
  (m=9 ∧ z=10 ∧ a=1 ∧ u=2) ∨
  (m=9 ∧ z=15 ∧ a=0 ∧ u=11) ∨
  (m=14 ∧ z=5 ∧ a=0 ∧ u=11)

def Selected (m z a u r alpha s b k : Nat) : Prop :=
  (m=9 ∧ z=10 ∧ a=1 ∧ u=2 ∧ r=11 ∧ alpha=1 ∧ s=4 ∧ b=0 ∧ k=6) ∨
  (m=9 ∧ z=15 ∧ a=0 ∧ u=11 ∧ r=9 ∧ alpha=0 ∧ s=9 ∧ b=0 ∧ k=1) ∨
  (m=14 ∧ z=5 ∧ a=0 ∧ u=11 ∧ r=4 ∧ alpha=1 ∧ s=9 ∧ b=0 ∧ k=1) ∨
  (m=14 ∧ z=5 ∧ a=0 ∧ u=11 ∧ r=2 ∧ alpha=0 ∧ s=4 ∧ b=0 ∧ k=6) ∨
  (m=14 ∧ z=5 ∧ a=0 ∧ u=11 ∧ r=6 ∧ alpha=1 ∧ s=13 ∧ b=1 ∧ k=6)

theorem sixth_small_inverse (z a u : Nat) (hz : z≤18) (ha : a≤1)
    (image : u=(z+1)%10+(z+a)%10) (target : u=2 ∨ u=11) :
    (z=0 ∧ a=1 ∧ u=2) ∨ (z=5 ∧ a=0 ∧ u=11) ∨
    (z=10 ∧ a=1 ∧ u=2) ∨ (z=15 ∧ a=0 ∧ u=11) := by
  by_cases small : z<9
  · have za : z+a<10 := by omega
    have zp : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt zp,Nat.mod_eq_of_lt za] at image
    omega
  · have cases : z=9 ∨ 10≤z := by omega
    rcases cases with rfl | large
    · have acases : a=0 ∨ a=1 := by omega
      rcases acases with rfl | rfl <;> omega
    · have first : (z+1)%10=z+1-10 := by omega
      have second : (z+a)%10=z+a-10 := by omega
      rw [first,second] at image
      omega

theorem source_cases (m A z a u : Nat) (hz : z≤18) (ha : a≤1)
    (family : (m=9 ∧ A=1) ∨ (m=14 ∧ A=0))
    (same_cut : (z+a)/10=A)
    (image : u=(z+1)%10+(z+a)%10) (target : u=2 ∨ u=11)
    (fourteen_lower : m=14 → 2≤z) : SourceCases m z a u := by
  have raw := sixth_small_inverse z a u hz ha image target
  rcases family with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases raw with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp only [SourceCases] <;> omega

theorem fourth_nine_source (x B L : Nat)
    (hx : x≤18) (hB : B≤1) (hL : L=0 ∨ L=1)
    (image : (x+L)%10+(6+9*L+(x+B)/10)%10=9) :
    x=3 ∨ x=12 := by
  have hq : (x+B)/10=0 ∨ (x+B)/10=1 := by omega
  rcases hL with rfl | rfl <;>
    rcases hq with hq | hq <;>
    simp only [hq] at image <;> omega

theorem fifth_eleven_nine (x p C L : Nat)
    (hx : x=3 ∨ x=12) (hp : p≤18) (hC : C≤1) (hL : L≤1)
    (image : (p+(x+L)/10)%10+(x+(p+C)/10)%10=11) :
    p=8 ∨ p=17 := by
  have hB : (p+C)/10=0 ∨ (p+C)/10=1 := by omega
  rcases hx with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    rcases hB with hB | hB <;> simp only [low,hB] at image <;> omega
  · have low : (12+L)/10=1 := by omega
    rcases hB with hB | hB <;> simp only [low,hB] at image <;> omega

theorem fifth_eleven_fourteen (x p C L : Nat)
    (hx : x=8 ∨ x=17) (hp : p≤18) (hC : C≤1) (hL : L≤1)
    (image : (p+(x+L)/10)%10+(x+(p+C)/10)%10=11) :
    p=3 ∨ p=12 := by
  have hB : (p+C)/10=0 ∨ (p+C)/10=1 := by omega
  rcases hx with rfl | rfl
  · have low : (8+L)/10=0 := by omega
    rcases hB with hB | hB <;> simp only [low,hB] at image <;> omega
  · have low : (17+L)/10=1 := by omega
    rcases hB with hB | hB <;> simp only [low,hB] at image <;> omega

theorem incoming54_fibers (j : Fin 3) (x p y K m : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (hK : K≤1)
    (family : m=9 ∨ m=14)
    (fourth : (image55 j x p y K).getD 3 0=m)
    (fifth : (image55 j x p y K).getD 4 0=11) :
    (m=9 ∧ (x=3 ∨ x=12) ∧ (p=8 ∨ p=17)) ∨
    (m=14 ∧ (x=8 ∨ x=17) ∧ (p=3 ∨ p=12)) := by
  have coords := image55_coordinates j x p y K
  have boundK : (y+K)/10≤1 := by omega
  have boundB : (p+(y+K)/10)/10≤1 := by omega
  have low := low3_bound j
  have lowLe : low3 j≤1 := by omega
  rcases family with rfl | rfl
  · have four := fourth_nine_source x ((p+(y+K)/10)/10) (low3 j)
      hx boundB low (coords.1.symm.trans fourth)
    have five := fifth_eleven_nine x p ((y+K)/10) (low3 j)
      four hp boundK lowLe (coords.2.1.symm.trans fifth)
    exact Or.inl ⟨rfl,four,five⟩
  · have four := fourth_fourteen_source x ((p+(y+K)/10)/10) (low3 j)
      hx boundB low (coords.1.symm.trans fourth)
    have five := fifth_eleven_fourteen x p ((y+K)/10) (low3 j)
      four hp boundK lowLe (coords.2.1.symm.trans fifth)
    exact Or.inr ⟨rfl,four,five⟩

theorem fourteen_sixth_lower (j : Fin 3) (x p y K : Nat)
    (hp : p=3 ∨ p=12) (hy : y≤18) (hK : K≤1) :
    2≤(image55 j x p y K).getD 5 0 := by
  have quotient : (y+K)/10≤1 := by omega
  have reflected : 2≤(p+(y+K)/10)%10 := by
    rcases hp with rfl | rfl <;> omega
  rw [(image55_coordinates j x p y K).2.2]
  omega

theorem earlier_sixth_nine (y K p L z : Nat)
    (hy : y≤18) (hK : K≤1) (hL : L≤1)
    (hp : p=8 ∨ p=17) (hz : z=10 ∨ z=15)
    (image : (y+(p+L)/10)%10+(p+(y+K)/10)%10=z) :
    (z=10 ∧ (y=2 ∨ y=11)) ∨ (z=15 ∧ (y=7 ∨ y=16)) := by
  have qcases : (y+K)/10=0 ∨ (y+K)/10=1 := by omega
  rcases hp with rfl | rfl
  · have low : (8+L)/10=0 := by omega
    rcases hz with rfl | rfl <;>
      rcases qcases with q | q <;> simp only [low,q] at image <;> omega
  · have low : (17+L)/10=1 := by omega
    rcases hz with rfl | rfl <;>
      rcases qcases with q | q <;> simp only [low,q] at image <;> omega

theorem earlier_sixth_fourteen (y K p L : Nat)
    (hy : y≤18) (hK : K≤1) (hL : L≤1) (hp : p=3 ∨ p=12)
    (image : (y+(p+L)/10)%10+(p+(y+K)/10)%10=5) :
    y=2 ∨ y=11 := by
  have qcases : (y+K)/10=0 ∨ (y+K)/10=1 := by omega
  rcases hp with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    rcases qcases with q | q <;> simp only [low,q] at image <;> omega
  · have low : (12+L)/10=1 := by omega
    rcases qcases with q | q <;> simp only [low,q] at image <;> omega

theorem seventh54_image (j : Fin 3) (x p y R eta : Nat) :
    ((step 54 (source54 j x p y ++ [R]) eta).take 7).getD 6 0=
      (R+(y+(p+(x+low3 j)/10)/10)/10)%10+(y+(R+eta)/10)%10 := by
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases cases with hj | hj | hj
  · have equal : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have equal : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have equal : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem next_upper (y K R L r : Nat)
    (hy : y=2 ∨ y=11) (hK : K≤1)
    (image : r=(R+(y+L)/10)%10+(y+K)%10) : r≤12 := by
  have low : (R+(y+L)/10)%10<10 := Nat.mod_lt _ (by decide)
  have high : (y+K)%10≤3 := by rcases hy with rfl | rfl <;> omega
  omega

theorem next_lower (y K R L r : Nat)
    (hy : y=7 ∨ y=16) (hK : K≤1)
    (image : r=(R+(y+L)/10)%10+(y+K)%10) : 6≤r := by
  have high : 6≤(y+K)%10 := by rcases hy with rfl | rfl <;> omega
  omega

theorem lower_equal_corner (y K R eta L : Nat)
    (hy : y=7 ∨ y=16) (hK : K≤1) (hR : R≤18)
    (heta : eta≤1) (hL : L≤1)
    (same_cut : K=(R+eta)/10)
    (image : 6=(R+(y+L)/10)%10+(y+K)%10) :
    y=16 ∧ K=0 ∧ R=9 ∧ eta=0 := by
  have cases : K=0 ∨ K=1 := by omega
  rcases hy with rfl | rfl <;> rcases cases with rfl | rfl
  · have low : (7+L)/10=0 := by omega
    rw [low] at image
    omega
  · have low : (7+L)/10=0 := by omega
    rw [low] at image
    omega
  · have low : (16+L)/10=1 := by omega
    rw [low] at image
    omega
  · have low : (16+L)/10=1 := by omega
    rw [low] at image
    omega

theorem fifteen_six_alpha (s alpha : Nat) (ha : alpha≤1)
    (image : s=7+(6+alpha)%10) (values : s=4 ∨ s=9 ∨ s=13) :
    alpha=0 := by
  have small : 6+alpha<10 := by omega
  rw [Nat.mod_eq_of_lt small] at image
  omega

theorem refined_cases (m z a u r alpha s b k : Nat)
    (hr : r≤18) (halpha : alpha≤1)
    (source : SourceCases m z a u)
    (same_cut : (r+alpha)/10=a)
    (image : s=(r+(z+1)/10)%10+(r+alpha)%10)
    (target : (k=1 ∧ u=11 ∧ s=9 ∧ b=0) ∨
      (k=6 ∧ ((s=4 ∧ b=0) ∨ (s=13 ∧ b=1))))
    (ten_upper : z=10 → r≤12)
    (fifteen_lower : z=15 → 6≤r)
    (fifteen_corner : z=15 → r≠6) :
    Selected m z a u r alpha s b k := by
  rcases source with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases target with ⟨hk,hu,hs,hb⟩ | ⟨hk,⟨hs,hb⟩ | ⟨hs,hb⟩⟩ <;>
    simp only [Selected] <;> omega

#print axioms sixth_small_inverse
#print axioms source_cases
#print axioms fourth_nine_source
#print axioms fifth_eleven_nine
#print axioms fifth_eleven_fourteen
#print axioms incoming54_fibers
#print axioms fourteen_sixth_lower
#print axioms earlier_sixth_nine
#print axioms earlier_sixth_fourteen
#print axioms seventh54_image
#print axioms next_upper
#print axioms next_lower
#print axioms lower_equal_corner
#print axioms fifteen_six_alpha
#print axioms refined_cases
end W20ScalarT240.Terminal61EightElevenFifteenFifthEightPredecessor
