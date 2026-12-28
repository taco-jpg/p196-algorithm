import Return40TwelveRows50
namespace P196.Research.Return40TwelveRows50ScalarsAudit
set_option autoImplicit false
set_option Elab.async false
theorem literal_six_next_two_rows
    (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1)
    (hT : (t + b) / 10 = 0)
    (hR : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (hvalues : q = 3 ∨ q = 12) :
    (u = 10 ∧ t = 0 ∧ r = 1 ∧ q = 3 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 11 ∧ t = 2 ∧ r = 5 ∧ q = 12 ∧ a = 0 ∧ b = 0 ∧ c = 1) :=
  P196.Research.Return40TwelveRows50Scalars.six_next_two_rows
    u t r q a b c ha hb hc hU hT hR et er eq hvalues
#print axioms literal_six_next_two_rows
end P196.Research.Return40TwelveRows50ScalarsAudit
