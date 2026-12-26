import Std

namespace N228SpatialThreeBulk.RootPinArithmetic
def rootFirst (s : Nat) : Nat := [6,8,4].getD (s%3) 0
def nextFirst (s : Nat) : Nat := [10,14,12].getD (s%3) 0
def rootLast (s : Nat) : Nat := [4,6,8].getD (s%3) 0

theorem actual_two_edge_pin (s a b x : Nat) (hs : s<3)
    (ha : a≤1) (hb : b≤1)
    (hprev : x=(11+s+a)%10+(11+s+1)%10)
    (hroot : (rootFirst s+(x+b)/10)%10+x%10=nextFirst s) :
    x=rootLast s ∧ a=1 ∧ (x+b)/10=0 := by
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  have hacases : a=0 ∨ a=1 := by omega
  have hbcases : b=0 ∨ b=1 := by omega
  rcases hcases with rfl|rfl|rfl <;>
    rcases hacases with rfl|rfl <;>
    rcases hbcases with rfl|rfl <;>
    simp_all [rootFirst,nextFirst,rootLast]

#print axioms actual_two_edge_pin
end N228SpatialThreeBulk.RootPinArithmetic
