import Lean

/-! SOURCE_ONLY_UNCOMPILED.
Finite necessary prefix model for the SAME seven-step100 history followed by
the selected original687 caller. The scalar lemma below isolates the newly
excluded sixth13 propagation. Physical actual-history attachment is pending.
-/
namespace Direct196Overflow.SelectedCallerSixthResearch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def carryScan : List Nat → Nat → List Nat
  | [], c => [c]
  | a :: as, c => c :: carryScan as ((a+c)/10)

def forwardPrefix (p : List Nat) (growth last : Nat) : Option (List Nat) :=
  let low := carryScan p 0
  let far := (carryScan p.reverse last).reverse
  if far.getD 0 0 = growth then
    some ((List.range p.length).map fun i =>
      if growth = 0 then
        (p.getD i 0 + low.getD i 0)%10 +
        (p.getD i 0 + far.getD (i+1) 0)%10
      else if i = 0 then 1 + p.getD 0 0%10
      else
        (p.getD i 0 + low.getD i 0)%10 +
        (p.getD (i-1) 0 + far.getD i 0)%10)
  else none

def selectedGrowths : List Nat := [0,1,1,0,0,0,0,1,0,1]
def selectedHeads : List (List Nat) :=
  [[9,9,10,12,3],[10,9,0,4,6],[1,0,10,4,10],
   [2,1,0,10],[4,2,1,0],[8,4,2,0],[16,8,4,0],
   [7,15,12,4],[15,11,5,9],[6,8,7,15]]

/-- Pure scalar consequence of the actual fifth/sixth emission cells.
The binding to the original Canonical rows is a separate pending obligation. -/
theorem selected_sixth_thirteen_scalar
    (wx vx ux r3x r2x r34 r24 r14 final4 : Nat)
    (xf6 wf6 vf6 uf6 r3f6 r2f6 r1f5 : Nat)
    (xf6bit : xf6≤1) (wf6bit : wf6≤1) (vf6bit : vf6≤1)
    (uf6bit : uf6≤1) (r3f6bit : r3f6≤1)
    (r2f6bit : r2f6≤1) (r1f5bit : r1f5≤1)
    (xw : wx = (13+1)%10 + (13+xf6)%10)
    (wv : vx = wx%10 + (3+(wx+wf6)/10)%10)
    (vu : ux = vx%10 + (6+(vx+vf6)/10)%10)
    (ur3f : r34 = 10%10 + (10+(ux+uf6)/10)%10)
    (ur3s : r3x = (ux+1)%10 + (ux+uf6)%10)
    (r3r2f : r24 = (r34+1)%10 + (r34+(r3x+r3f6)/10)%10)
    (r3r2s : r2x = (r3x+(r34+1)/10)%10 + (r3x+r3f6)%10)
    (r2r1f : r14 = r24%10 + (r24+(r2x+r2f6)/10)%10)
    (r1df : final4 = r14%10 + (r14+r1f5)%10) :
    7≤wx ∧ wx≤8 ∧ 10≤vx ∧ vx≤11 ∧
    7≤ux ∧ ux≤8 ∧ r34=0 ∧ 15≤r3x ∧ r3x≤18 ∧
    r24=2 ∧ 10≤r2x ∧ r2x≤17 ∧ r14=5 ∧
    (final4=10 ∨ final4=11) := by
  have wxBounds : 7≤wx ∧ wx≤8 := by omega
  have vxBounds : 10≤vx ∧ vx≤11 := by omega
  have uxBounds : 7≤ux ∧ ux≤8 := by omega
  have r34Value : r34=0 := by omega
  have r3xBounds : 15≤r3x ∧ r3x≤18 := by omega
  have r24Value : r24=2 := by omega
  have r2xBounds : 10≤r2x ∧ r2x≤17 := by omega
  have r14Value : r14=5 := by omega
  omega

#print axioms selected_sixth_thirteen_scalar
end Direct196Overflow.SelectedCallerSixthResearch
