import Return40SixPortScalars
namespace P196.Research.Return40SixPortScalarsAudit
set_option autoImplicit false
set_option Elab.async false

theorem literal_incoming_two_eleven (z p low back delta u : Nat)
    (hz : z ≤ 18) (hp : p = 2 ∨ p = 11)
    (hb : back ≤ 1) (hd : delta ≤ 1)
    (hl : low = p / 10)
    (eh : back = (z + delta) / 10)
    (hu : u = 10 ∨ u = 11)
    (e : u = (z + low) % 10 + (p + back) % 10) :
    (u = 10 ∧ (z = 8 ∨ z = 17)) ∨
    (u = 11 ∧ ((p = 2 ∧ z = 9 ∧ low = 0 ∧ back = 0) ∨ z = 18)) :=
  P196.Research.Return40SixPortScalars.incoming_two_eleven
    z p low back delta u hz hp hb hd hl eh hu e
#print axioms literal_incoming_two_eleven

theorem literal_triple_000_small (u t r a b c : Nat)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : u≤1 :=
  P196.Research.Return40SixPortScalars.triple_000_small
    u t r a b c uh th rh et er
#print axioms literal_triple_000_small

theorem literal_low_ut_future_support_bound (u t r q a b c : Nat)
    (hc : c ≤ 1)
    (uh : (u + a) / 10 = 0) (th : (t + b) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10)
    (hs : q = 1 ∨ q = 6 ∨ q = 10 ∨ q = 15) : u ≤ 7 :=
  P196.Research.Return40SixPortScalars.low_ut_future_support_bound
    u t r q a b c hc uh th et er eq hs
#print axioms literal_low_ut_future_support_bound

theorem literal_tail_eight_seventeen_eighteen_lower (p low z back u : Nat)
    (hz : z = 8 ∨ z = 17 ∨ z = 18) (hb : back ≤ 1)
    (e : u = (p + low) % 10 + (z + back) % 10) : 7 ≤ u :=
  P196.Research.Return40SixPortScalars.tail_eight_seventeen_eighteen_lower
    p low z back u hz hb e
#print axioms literal_tail_eight_seventeen_eighteen_lower

theorem literal_eighteen_tail_eight (p low back u : Nat)
    (hb : back ≤ 1)
    (e : u = (p + low) % 10 + (18 + back) % 10) : 8 ≤ u :=
  P196.Research.Return40SixPortScalars.eighteen_tail_eight
    p low back u hb e
#print axioms literal_eighteen_tail_eight

end P196.Research.Return40SixPortScalarsAudit
