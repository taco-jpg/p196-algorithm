import P196.Direct196Nongrowth.Q1127161716NineTailStep
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.Q1127161716NineTailScalar

theorem nine_tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (ha : a ≤ 18) (hb : b ≤ 18)
    (hqB : 0 = (v+eta)/10) (hqL : c = (v+1)/10)
    (hg : a+10*c = v+10)
    (hsB : 1 = (a+beta)/10) (hsL : d = a/10)
    (hng : b+10*(d+1) = 2*a+beta)
    (hzB : 0 = (b+gamma)/10) (hzL : e = (b+1)/10)
    (hw : r+10*e = 2*b+1+gamma) (hr : r ≤ 9) :
    (v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9) ∧
    (v=2 → beta=0 ∧ gamma=0) ∧
    (v=4 → beta=1 ∧ gamma=0) ∧
    (v=9 → eta=0 ∧ beta=1 ∧ gamma=0 ∧ a=9 ∧ b=9 ∧ r=9 ∧
      c=1 ∧ d=0 ∧ e=1) := by
  exact _root_._private.P196.Direct196Nongrowth.Q1127161716NineTailStep.0.P196.Direct196Nongrowth.Q1127161716NineTailStep.tail_scalar v eta beta gamma c a d b e r heta hbeta hgamma hv ha hb hqB hqL hg hsB hsL hng hzB hzL hw hr

end P196.Direct196Nongrowth.Q1127161716NineTailScalar

#print axioms P196.Direct196Nongrowth.Q1127161716NineTailScalar.nine_tail_scalar
