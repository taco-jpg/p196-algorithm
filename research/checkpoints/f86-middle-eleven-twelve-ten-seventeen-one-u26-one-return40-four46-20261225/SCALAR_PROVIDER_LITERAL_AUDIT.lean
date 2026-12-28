import Return40Four46PortScalars
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.Return40Four46PortScalars
set_option autoImplicit false
set_option Elab.async false

theorem literal_incoming_eleven_small (p u b d : Nat)
    (hp : p≤18) (hlo : 3≤p) (hb : b≤1) (hd : d≤1)
    (he : b=(p+d)/10) (hu : u=(p+1)%10+(11+b)%10) (hs : u≤2) :
    p=9 ∧ ((u=1 ∧ b=0 ∧ d=0) ∨ (u=2 ∧ b=1 ∧ d=1)) :=
  incoming_eleven_small p u b d hp hlo hb hd he hu hs

#print axioms literal_incoming_eleven_small

theorem literal_three_rows_scalar (u t r q a b c : Nat)
    (hu : u=1 ∨ u=2) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hrh : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10)
    (hr : r=t%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10)
    (mirror : u=1 → a=1)
    (hn9 : q≠9) (hn13 : q≠13) (hn14 : q≠14) (hn18 : q≠18) :
    (u=1 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=1 ∧ b=1 ∧ c=0) ∨
    (u=1 ∧ t=3 ∧ r=7 ∧ q=16 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=2 ∧ t=4 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=0 ∧ c=0) :=
  three_rows_scalar u t r q a b c hu ha hb hc hrh ht hr hq mirror hn9 hn13 hn14 hn18

#print axioms literal_three_rows_scalar

