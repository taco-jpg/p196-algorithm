import P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (x t r q eta theta phi dt dr s z w xi beta zeta ds dz bz : Nat)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (ht : t=2*x+eta) (htback : t+theta≤9)
    (hdt : dt=(t+1)/10)
    (hr : r+10*dt=2*t+1+theta)
    (hrback : 10≤r+phi) (hrbound : r≤18)
    (hdr : dr=r/10)
    (hq : q+10*(dr+1)=2*r+phi)
    (hxi : xi≤1)
    (hs : s=q%10+5+(q+xi)/10)
    (hslo : 9≤s) (hshi : s≤15)
    (hbeta : beta≤1) (hzeta : zeta≤1)
    (hds : ds=(s+1)/10)
    (hz : z+10*(ds+1)=2*s+1+beta)
    (hdz : dz=z/10) (hbz : bz=(z+zeta)/10)
    (hw : w+10*(dz+bz)=2*z+zeta) (hsmall : w≤9) :
    (x=2 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=2 ∧ t=5 ∧ r=12 ∧ q=4 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=2 ∧ t=5 ∧ r=12 ∧ q=5 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=6 ∧ r=13 ∧ q=6 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=3 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=16 ∧ q=13 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=4 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=4 ∧ t=8 ∧ r=17 ∧ q=15 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar.NineRows] using
    P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar.following_nine_rows
      x t r q eta theta phi dt dr s z w xi beta zeta ds dz bz
      hx heta htheta hphi ht htback hdt hr hrback hrbound hdr hq hxi hs hslo hshi
      hbeta hzeta hds hz hdz hbz hw hsmall

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar.following_nine_rows
