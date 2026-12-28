import FourRows49Isolated
open P196.Research.FourRows49Isolated
set_option autoImplicit false

theorem literal_four_rows (u t r q a b c : Nat)
    (ht : t≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=6 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=8 ∧ t=18 ∧ r=17 ∧ q=15 ∧ a=1 ∧ b=0 ∧ c=1) :=
  four_rows u t r q a b c ht ha hb hc uh th rh et er eq qs
#print axioms literal_four_rows
