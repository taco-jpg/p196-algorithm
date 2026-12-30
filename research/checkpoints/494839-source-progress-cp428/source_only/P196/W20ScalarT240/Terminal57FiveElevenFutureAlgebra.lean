import P196.W20ScalarT240.Terminal57FiveElevenIncomingAlgebra
import P196.W20ScalarT240.Terminal61EightFourthAlgebra

namespace W20ScalarT240.Terminal57FiveElevenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def reflected56 (u y d : Nat) : List Nat :=
  (step 56 [14,12,15,9,1,u,y] d).take 6

theorem reflected56_sixth (u y d : Nat) :
    (reflected56 u y d).getD 5 0=
      (y+u/10)%10+(u+(y+d)/10)%10 := by
  rfl

theorem reflected56_upper (u y d : Nat)
    (hu : u=3 ∨ u=12) (hy : y≤18) (hd : d≤1) :
    (reflected56 u y d).getD 5 0≤13 := by
  rw [reflected56_sixth]
  have quotient : (y+d)/10≤1 := by omega
  have low : (y+u/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hu with rfl | rfl
  · have high : (3+(y+d)/10)%10≤4 :=
      Nat.le_trans (Nat.mod_le _ _) (by omega)
    omega
  · have quotient_cases : (y+d)/10=0 ∨ (y+d)/10=1 := by omega
    rcases quotient_cases with zero | one
    · rw [zero]
      change (y+1)%10+2≤13
      omega
    · rw [one]
      change (y+1)%10+3≤13
      omega

def sixth58 (x a : Nat) : Nat := x%10+(x+a)%10
def row58 (x a : Nat) : List Nat :=
  (step 57 [8,9,5,11,4,x] a).take 6
def row59 (u b : Nat) : List Nat :=
  (step 58 [16,18,11,2,10,u] b).take 6

/-- The depth5 source carry is linked to the independent depth6 inlet. -/
theorem row58_shape (x a : Nat) (cut : (x+a)/10=1) :
    row58 x a=[16,18,11,2,10,sixth58 x a] := by
  change [
    8+(8+(9+(5+(11+(4+(x+a)/10)/10)/10)/10)/10)%10,
    9+(9+(5+(11+(4+(x+a)/10)/10)/10)/10)%10,
    5+(5+(11+(4+(x+a)/10)/10)/10)%10,
    1+(11+(4+(x+a)/10)/10)%10,
    5+(4+(x+a)/10)%10,
    sixth58 x a]=_
  rw [cut]

theorem row59_sixth (u b : Nat) :
    (row59 u b).getD 5 0=(u+1)%10+(10+(u+b)/10)%10 := by
  rfl

theorem sixth58_cases (x a : Nat)
    (hx : x≤13) (ha : a≤1) (cut : (x+a)/10=1) :
    sixth58 x a≤7 ∨ sixth58 x a=9 := by
  unfold sixth58
  omega

theorem row59_upper (x a b : Nat)
    (hx : x≤13) (ha : a≤1) (hb : b≤1) (cut : (x+a)/10=1) :
    (row59 (sixth58 x a) b).getD 5 0≤8 := by
  rw [row59_sixth]
  rcases sixth58_cases x a hx ha cut with small | nine
  · have carry : (sixth58 x a+b)/10=0 := by omega
    rw [carry]
    omega
  · rw [nine]
    have cases : b=0 ∨ b=1 := by omega
    rcases cases with rfl | rfl <;> decide

theorem return_fifteen (w x a b c r : Nat)
    (h : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=11) (hc : c=0) : r=15 := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at h
  omega

theorem fifteen_ports (w a c d r : Nat)
    (h : Terminal61EightFourth.Selection 12 w a c d r)
    (hw : w=15) : a=1 ∧ c=1 ∧ r=16 := by
  simp only [Terminal61EightFourth.Selection,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at h
  omega

#print axioms reflected56_sixth
#print axioms reflected56_upper
#print axioms row58_shape
#print axioms row59_sixth
#print axioms sixth58_cases
#print axioms row59_upper
#print axioms return_fifteen
#print axioms fifteen_ports
end W20ScalarT240.Terminal57FiveElevenFuture
