import P196.Direct196Overflow.SelectedCallerSixthResearch
namespace Direct196Overflow.SelectedCallerSixthResearchAudit
set_option autoImplicit false
set_option Elab.async false
example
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
    (final4=10 ∨ final4=11) :=
  _root_.Direct196Overflow.SelectedCallerSixthResearch.selected_sixth_thirteen_scalar
    wx vx ux r3x r2x r34 r24 r14 final4 xf6 wf6 vf6 uf6 r3f6 r2f6 r1f5 xf6bit wf6bit vf6bit uf6bit r3f6bit r2f6bit r1f5bit xw wv vu ur3f ur3s r3r2f r3r2s r2r1f r1df
#print axioms _root_.Direct196Overflow.SelectedCallerSixthResearch.selected_sixth_thirteen_scalar
end Direct196Overflow.SelectedCallerSixthResearchAudit
