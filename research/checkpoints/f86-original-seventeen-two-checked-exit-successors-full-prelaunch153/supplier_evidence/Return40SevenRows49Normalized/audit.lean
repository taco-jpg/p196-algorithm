import Return40SevenRows49Normalized
open P196.Research.Return40SevenRows49Scalars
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

theorem literal_three_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (qs : q=1 ∨ q=6 ∨ q=10 ∨ q=15) :
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) :=
  three_rows u t r q a b c hu ha hb hc uh th rh et er eq qs
#print axioms literal_three_rows

theorem literal_incoming_cases (p prev u k d : Nat)
    (hp : p≤13) (hprev : prev=5 ∨ prev=6) (hu : u≤11)
    (hd : d≤1) (ek : k=(p+d)/10) (eu : u=p%10+prev+k) :
    (p≤8 ∧ k=0 ∧ u=p+prev) ∨ (10≤p ∧ k=1 ∧ u+10=p+prev+1) :=
  incoming_cases p prev u k d hp hprev hu hd ek eu
#print axioms literal_incoming_cases
