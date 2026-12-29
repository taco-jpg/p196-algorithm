import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal61EightFourthAlgebra

namespace W20ScalarT240.Terminal57FiveElevenFourteenClosed
open Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Project the existing incoming54 coordinates at the new sixth55=5 entry. -/
theorem incoming_five (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=10)
    (sixth : (image55 j x p y a).getD 5 0=5) :
    (p=2 ∨ p=11) ∧ (y=3 ∨ y=12) := by
  have bounds := incoming_fifth_bounds j x p y a 10 hx hp hy ha
    (Or.inr rfl) fourth fifth
  have pvalues : p=2 ∨ p=11 := by
    simpa only [Nat.reduceSub,Nat.reduceAdd] using bounds.2.1
  have hL : low3 j≤1 := by
    rcases low3_bound j with h | h <;> omega
  have hC : (y+a)/10≤1 := by omega
  have hR : (x+low3 j)/10≤1 := by omega
  have coords := image55_coordinates j x p y a
  have expression := coords.2.2.symm.trans sixth
  refine ⟨pvalues,?_⟩
  rcases pvalues with p2 | p11
  · have low5 : (p+(x+low3 j)/10)/10=0 := by omega
    have reflected : (p+(y+a)/10)%10=2+(y+a)/10 := by omega
    rw [low5,reflected,Nat.add_zero] at expression
    omega
  · have low5 : (p+(x+low3 j)/10)/10=1 := by omega
    have reflected : (p+(y+a)/10)%10=1+(y+a)/10 := by omega
    rw [low5,reflected] at expression
    omega

theorem reflected_upper (y a : Nat) (hy : y=3 ∨ y=12) (ha : a≤1) :
    (y+a)%10≤4 := by
  rcases hy with rfl | rfl <;> omega

theorem incoming_saturation (y a low : Nat)
    (hy : y=3 ∨ y=12) (ha : a≤1) (hlow : low≤9)
    (image : 13=low+(y+a)%10) :
    y=3 ∧ a=1 ∧ low=9 := by
  rcases hy with rfl | rfl <;> omega

/-- These inlets belong to actual55 cut7, actual56 cut7 and actual57 cut6. -/
theorem seventh_forced (r a b c u v : Nat)
    (hr : r≤13) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (source : (r+a)/10=1)
    (image55 : u=r%10+(r+a)%10)
    (image56 : v=(u+1)%10+(12+(u+b)/10)%10)
    (target : (v+c)/10=1) : r=13 := by
  have lower : 9≤r := by omega
  by_cases r9 : r=9
  · have a1 : a=1 := by omega
    have u9 : u=9 := by
      simpa only [r9,a1,Nat.reduceAdd,Nat.reduceMod] using image55
    have quotient : (9+b)/10≤1 := by omega
    have reflected : (12+(9+b)/10)%10=2+(9+b)/10 := by omega
    have h := image56
    simp only [u9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at h
    rw [reflected] at h
    omega
  · have r10 : 10≤r := by omega
    have uform : u+20=2*r+a := by omega
    have ubound : u≤7 := by omega
    have quotient : (u+b)/10=0 := by omega
    have low : (u+1)%10=u+1 := by omega
    rw [quotient,low] at image56
    simp only [Nat.add_zero,Nat.reduceMod] at image56
    omega

theorem source56_literal :
    (step 55 [7,6,7,14,10,5] 1).take 6=[14,12,15,9,1,12] := by
  rfl

def row58 : List Nat := (step 57 [8,9,5,11,4,9] 1).take 6
def row59 (b : Fin 2) : List Nat := (step 58 row58 b.val).take 6
def row60 (b c : Fin 2) : List Nat := (step 59 (row59 b) c.val).take 6
def row61 (b c d : Fin 2) : List Nat := (step 60 (row60 b c) d.val).take 5

/-- Eight new literal cases; actual60's independent inlet remains quantified. -/
theorem future_rows : ∀ b c d : Fin 2,
    row58=[16,18,11,2,10,9] ∧
    row59 b=[15,16,11,4,3,b.val] ∧
    row60 b c=[11,14,3,9,6,2*b.val+c.val] ∧
    row61 b c d=[7,8,12,15,6+2*b.val+c.val] := by
  decide +kernel

/-- Project the accepted61 selection without replaying its classifier. -/
theorem selected_fifteen_cut_one (a c d r : Nat)
    (selected : Terminal61EightFourth.Selection 12 15 a c d r) : a=1 := by
  simp only [Terminal61EightFourth.Selection,Terminal61EightFourth.Eleven,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at selected
  omega

theorem late_cuts (b c e : Nat) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (source : (6+2*b+c+e)/10=1) : b=1 ∧ c=1 := by
  omega

#print axioms incoming_five
#print axioms reflected_upper
#print axioms incoming_saturation
#print axioms seventh_forced
#print axioms source56_literal
#print axioms future_rows
#print axioms selected_fifteen_cut_one
#print axioms late_cuts
end W20ScalarT240.Terminal57FiveElevenFourteenClosed
