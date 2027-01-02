import Std

/-! Exact local arithmetic for contact, zero birth inverse and the selected
one-cell rebirth's recontact. See contact-rebirth.md for the physical
adapter and finite integer family. No all-time claim. -/
namespace Opp9ContactRebirth
set_option autoImplicit false

def bit (x : Int) : Prop := 0≤x ∧ x≤1
def raw (x : Int) : Prop := 0≤x ∧ x≤18

theorem incomingDifference (q : Int) (hq : raw q) :
    (q=9 → (q+1)%10-q%10= -9 ∧ (q+1)/10-q/10=1) ∧
    (q≠9 → (q+1)%10-q%10=1 ∧ (q+1)/10=q/10) := by
  unfold raw at hq
  omega

def wrap (q b : Int) : Int := if q=9 ∧ b=1 then 1 else 0

theorem residueIncrement (q b : Int) (hq : raw q) (hb : bit b) :
    (q+b)%10=q%10+b-10*wrap q b := by
  unfold raw at hq
  unfold bit at hb
  unfold wrap
  split <;> omega

/-- The growing contact merges the two separated edge residues with the
two exact wrap corrections. -/
theorem growthContact (x y c d : Int)
    (hx : raw x) (hy : raw y) (hc : bit c) (hd : bit d) :
    (y+c)%10+(x+d)%10 =
      (c+x%10)+(y%10+d)-10*wrap x d-10*wrap y c := by
  rw [residueIncrement y c hy hc, residueIncrement x d hx hd]
  omega

theorem growthContactZero (x y l r : Int)
    (hx : 1≤x ∧ x≤18) (hy : 1≤y ∧ y≤18)
    (hl : bit l) (hr : bit r) :
    ((y+(x+l)/10)%10+(x+(y+r)/10)%10=0) ↔
    (x=9 ∧ y=10 ∧ l=0) ∨
    (x=10 ∧ y=9 ∧ r=0) ∨
    (x=9 ∧ y=9 ∧ l=1 ∧ r=1) := by
  unfold bit at hl hr
  have hl' : l=0 ∨ l=1 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  rcases hl' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
    by_cases hx' : x < 10 <;> by_cases hy' : y < 10 <;> omega

/-- Two adjacent old positions emitting zero on both streams force
a homogeneous zero-00 or nine-11 pair. For F these are adjacent
zero output coefficients; for G they follow from three consecutive
zero output coefficients by using the two internal old positions. -/
theorem pairedZeroInverse (x y l L LL h H HH : Int)
    (hx : raw x) (hy : raw y)
    (hl : bit l) (hL : bit L) (hLL : bit LL)
    (hh : bit h) (hH : bit H) (hHH : bit HH)
    (a : x+l=10*L) (b : x+H=10*h)
    (c : y+L=10*LL) (d : y+HH=10*H) :
    (x=0 ∧ y=0 ∧ l=0 ∧ L=0 ∧ LL=0 ∧ h=0 ∧ H=0 ∧ HH=0) ∨
    (x=9 ∧ y=9 ∧ l=1 ∧ L=1 ∧ LL=1 ∧ h=1 ∧ H=1 ∧ HH=1) := by
  unfold raw at hx hy
  unfold bit at hl hL hLL hh hH hHH
  have hl' : l=0 ∨ l=1 := by omega
  have hL' : L=0 ∨ L=1 := by omega
  have hLL' : LL=0 ∨ LL=1 := by omega
  have hh' : h=0 ∨ h=1 := by omega
  have hH' : H=0 ∨ H=1 := by omega
  have hHH' : HH=0 ∨ HH=1 := by omega
  rcases hl' with rfl | rfl <;> rcases hL' with rfl | rfl <;>
    rcases hLL' with rfl | rfl <;> rcases hh' with rfl | rfl <;>
    rcases hH' with rfl | rfl <;> rcases hHH' with rfl | rfl <;> omega

theorem selectedFlatBirth : (13+1)%10+(13+1)%10=8 ∧
    (9+1)%10+(9+1)%10=0 := by decide

theorem selectedFlatEdges : (8+1)/10=0 ∧ (8+0)/10=0 ∧
    (8+1)%10+8%10=17 ∧ 8%10+(8+0)%10=16 := by decide

theorem selectedGrowingRecontact (l r : Int)
    (hl : bit l) (hr : bit r) :
    (17+l)/10+17%10=8 ∧ 16%10+(16+r)/10=7 := by
  unfold bit at hl hr
  omega

#print axioms incomingDifference
#print axioms residueIncrement
#print axioms growthContact
#print axioms growthContactZero
#print axioms pairedZeroInverse
#print axioms selectedFlatBirth
#print axioms selectedFlatEdges
#print axioms selectedGrowingRecontact
end Opp9ContactRebirth
