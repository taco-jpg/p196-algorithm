import Std

namespace PeriodicCapReturn.LeftFiveHeadArithmetic
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Necessary first-head arithmetic from the first four complete physical edges.
The four binary inlets remain the actual suffix exits when this lemma is used. -/
theorem head_root_cases (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0≤18) (hb0 : b0≤1) (hb1 : b1≤1) (hb2 : b2≤1) (hb3 : b3≤1)
    (h0 : a1=(a0+1)%10+3+(a0+b0)/10)
    (h1 : (a1+b1)/10=1)
    (h2 : a2=(a1+1)%10+(a1+b1)%10)
    (h3 : a3=a2%10+4+(a2+b2)/10)
    (h4 : (a3+b3)/10=1) : a0=8 ∨ a0=17 ∨ a0=18 := by
  have ha1lo : 9≤a1 := by omega
  have ha1hi : a1≤13 := by omega
  have hdiv1 : (a1+1)/10=1 := by omega
  have ha2hi : a2≤8 := by omega
  have hdiv2 : a2/10=0 := by omega
  have hcarry2 : (a2+b2)/10=0 := by omega
  have ha1strong : 12≤a1 := by omega
  by_cases hs : a0≤8
  · omega
  · by_cases hn : a0=9
    · subst a0
      omega
    · omega

#print axioms head_root_cases
end PeriodicCapReturn.LeftFiveHeadArithmetic
