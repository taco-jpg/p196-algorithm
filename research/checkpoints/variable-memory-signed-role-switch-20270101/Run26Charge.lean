import Lean

namespace Run26Charge

-- Source-only analytic charge reduction. Integer representatives of residues
-- may differ by arbitrary multiples of 11, including negative multiples.
def charge (p a b : Int) : Int := p - 10*a + b

theorem localCharge (p a b r c d v : Int)
    (hg : r+a+p+d = v+10*(b+c)) :
    charge p a b + charge r c d = v+11*(b-a) := by
  unfold charge
  omega

-- sA and sB are even-minus-odd sums of the even-length exterior.
-- h,t0,k are high, initial, and reflected pump port charges.
-- l,o,z are end of the reflected cap, beginning of third traversal,
-- and end of the third traversal respectively.
theorem combinedCharge (sA sB a0 h t0 k l o z b0 bn lam i j m n : Int)
    (hh : h+t0 = a0-sA+11*i)
    (hl : l = k+sB+11*j)
    (ho : o = l-9+3*lam+b0+11*m)
    (hz : z = o-sA+sB-b0+bn+11*n) :
    z-h = k+2*sB-9+3*lam+bn+t0-a0+11*(j+m+n-i) := by
  omega

theorem lambda5Gate (sB q : Int)
    (h : 0 = 2*sB+10+11*q) :
    (sB-6) % 11 = 0 := by
  omega

#print axioms localCharge
#print axioms combinedCharge
#print axioms lambda5Gate

end Run26Charge
