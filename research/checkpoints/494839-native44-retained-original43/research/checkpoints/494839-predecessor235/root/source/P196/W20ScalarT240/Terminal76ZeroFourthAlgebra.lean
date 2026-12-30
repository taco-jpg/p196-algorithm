import Std

/-! Symbolic return profiles for the bounded actual [3,2,x] phase77 prefix.
The phase78 high bit remains distinct; the x=4,d=1 branch retains it. -/
namespace W20ScalarT240.Terminal76ZeroFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def PairProfile (x d e f : Nat) : Prop :=
  (x=3 ∧ d=0 ∧ f=0) ∨
  (x=7 ∧ d=1 ∧ f=0) ∨
  (x=4 ∧ d=0 ∧ f=1) ∨
  (x=8 ∧ d=1 ∧ f=1) ∨
  (x=4 ∧ d=1 ∧ e=1 ∧ f=1)

theorem zero_pair_return (x d e f y z w : Nat)
    (hx : x≤10) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (cut77 : (x+d)/10=0)
    (ey : y=x%10+(x+d)%10)
    (ez : z=y%10+4+(y+e)/10)
    (cut79 : (z+f)/10=1)
    (ew : w=(z+1)%10+(z+f)%10)
    (next : w=1 ∨ w=6 ∨ w=10 ∨ w=15) :
    PairProfile x d e f := by
  have yb : y≤18 := by omega
  have zb : z≤14 := by omega
  have triples :
      (z=10 ∧ f=0 ∧ w=1) ∨
      (z=12 ∧ f=1 ∧ w=6) ∨
      (z=14 ∧ f=1 ∧ w=10) := by omega
  have qx : x/10=0 := by omega
  have qy : y/10=0 ∨ y/10=1 := by omega
  have qye : (y+e)/10=0 ∨ (y+e)/10=1 := by omega
  unfold PairProfile
  rcases qy with qy | qy <;> rcases qye with qye | qye <;> omega

theorem zero_fourth_cover (t a x : Nat)
    (ht : t≤18) (ha : a≤1)
    (ex : x=t%10+(t+a)/10)
    (hx : x=3 ∨ x=4 ∨ x=7 ∨ x=8) :
    t=3 ∨ t=4 ∨ t=7 ∨ t=8 ∨ t=12 ∨ t=13 ∨ t=16 ∨ t=17 := by
  have qt : t/10=0 ∨ t/10=1 := by omega
  have qta : (t+a)/10=0 ∨ (t+a)/10=1 := by omega
  rcases qt with qt | qt <;> rcases qta with qta | qta <;> omega

#print axioms zero_pair_return
#print axioms zero_fourth_cover
end W20ScalarT240.Terminal76ZeroFourth
