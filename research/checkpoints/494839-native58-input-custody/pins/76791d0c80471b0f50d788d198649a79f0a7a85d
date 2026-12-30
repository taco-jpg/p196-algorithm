import Lean
import P196.W20ScalarT240.Terminal5FourteenThirdAlgebra

namespace W20ScalarT240.Terminal5TenThird
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev u6 := Terminal5FourteenThird.u6
def v7 (u b : Nat) : Nat := u%10+(u+b)/10
abbrev w8 := Terminal5FourteenThird.w8
abbrev y9 := Terminal5FourteenThird.y9
abbrev z10 := Terminal5FourteenThird.z10
abbrev l11 := Terminal5FourteenThird.l11

elab "p196FiveTenLatePairInverse" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5FourteenThirdAlgebra
    `W20ScalarT240.Terminal5FourteenThird.late_pair_inverse)
elab "p196FiveTenMovingEightInverse" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal5FourteenThirdAlgebra
    `W20ScalarT240.Terminal5FourteenThird.moving8_inverse)
private abbrev late_pair_inverse := p196FiveTenLatePairInverse
private abbrev moving8_inverse := p196FiveTenMovingEightInverse

def Selection (n a c : Nat) : Prop :=
  (n=1 ∧ a=1 ∧ c=0) ∨ (n=3 ∧ a=1 ∧ c=1) ∨
  (n=6 ∧ a=0 ∧ c=0) ∨ (n=8 ∧ a=0 ∧ c=1)

theorem image5_pair (a : Nat) (ha : a≤1) :
    step 5 [7,10] a=[15,a] := by
  change [7+(7+(10+a)/10)%10,0+(10+a)%10]=[15,a]
  have h0 : 7+(7+(10+a)/10)%10=15 := by omega
  have h1 : (10+a)%10=a := by omega
  simp only [h0,h1,Nat.zero_add]

theorem image6_pair (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 6 [15,a] b=[10,6+a] := by
  change [10,(a+1)%10+(15+(a+b)/10)%10]=[10,6+a]
  have h1 : (a+1)%10+(15+(a+b)/10)%10=6+a := by omega
  rw [h1]

theorem image7_pair (a c : Nat) (ha : a≤1) (hc : c≤1) :
    step 7 [10,6+a] c=[1,13+2*a+c] := by
  change [1+(10+(6+a+c)/10)%10,(6+a+1)%10+(6+a+c)%10]=[1,13+2*a+c]
  have h0 : 1+(10+(6+a+c)/10)%10=1 := by omega
  have h1 : (6+a+1)%10+(6+a+c)%10=13+2*a+c := by omega
  rw [h0,h1]

theorem image8_pair_head (a c d : Nat) (ha : a≤1) (hc : c≤1) (hd : d≤1) :
    step 8 [1,13+2*a+c] d=[5+2*a+c] := by
  change [(13+2*a+c)%10+(1+(13+2*a+c+d)/10)%10]=[5+2*a+c]
  have h : (13+2*a+c)%10+(1+(13+2*a+c+d)/10)%10=5+2*a+c := by omega
  rw [h]

theorem pair_ports (a c : Nat) (head9 : 5+2*a+c=5) : a=0 ∧ c=0 := by omega

theorem image5 (n a : Nat) (cut : (n+a)/10=0) :
    step 5 [7,10,n] a=[15,0,u6 n a] := by
  change [7+(7+(10+(n+a)/10)/10)%10,
    0+(10+(n+a)/10)%10,(n+1)%10+(n+a)%10]=[15,0,u6 n a]
  simp only [cut,u6,Terminal5FourteenThird.u6]

theorem v7_bound (u b : Nat) (hu : u≤18) (hb : b≤1) : v7 u b≤10 := by
  have quotient : (u+b)/10≤1 := by omega
  unfold v7
  omega

theorem image6 (u b : Nat) (hu : u≤18) (hb : b≤1) :
    step 6 [15,0,u] b=[10,6,v7 u b] := by
  have quotient : (u+b)/10≤1 := by omega
  change [10,1+(15+(0+(u+b)/10)/10)%10,
    u%10+(0+(u+b)/10)%10]=[10,6,v7 u b]
  have h1 : 1+(15+((u+b)/10)/10)%10=6 := by omega
  have h2 : u%10+((u+b)/10)%10=v7 u b := by unfold v7; omega
  simp only [Nat.zero_add,h1,h2]

private theorem middle_inverse (u b c : Nat)
    (hu : u≤18) (hb : b≤1) (hc : c≤1)
    (cut7 : (v7 u b+c)/10=0)
    (values : w8 (v7 u b) c=8 ∨ w8 (v7 u b) c=17) :
    (u=4 ∧ c=0) ∨ (u=8 ∧ c=1) ∨
    (u=13 ∧ c=0) ∨ (u=17 ∧ c=1) := by
  have vb : v7 u b≤9 := by omega
  have linear : w8 (v7 u b) c=2*v7 u b+c := by
    dsimp only [w8,Terminal5FourteenThird.w8]
    omega
  have ports : (v7 u b=4 ∧ c=0) ∨ (v7 u b=8 ∧ c=1) := by
    rw [linear] at values
    rcases values with eight | seventeen <;> omega
  by_cases small : u≤8
  · have v : v7 u b=u := by unfold v7; omega
    rcases ports with p | p
    · exact Or.inl ⟨by omega,p.2⟩
    · exact Or.inr (Or.inl ⟨by omega,p.2⟩)
  · by_cases nine : u=9
    · have v : 9≤v7 u b := by unfold v7; omega
      rcases ports with p | p <;> omega
    · have ten : 10≤u := by omega
      have v : v7 u b=u-9 := by unfold v7; omega
      rcases ports with p | p
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,p.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,p.2⟩))

private theorem source_inverse (n a c : Nat) (ha : a≤1)
    (cut5 : (n+a)/10=0)
    (port : (u6 n a=4 ∧ c=0) ∨ (u6 n a=8 ∧ c=1) ∨
      (u6 n a=13 ∧ c=0) ∨ (u6 n a=17 ∧ c=1)) :
    Selection n a c := by
  have nb : n≤9 := by omega
  have notNine : n≠9 := by
    intro nine
    have azero : a=0 := by omega
    have value : u6 n a=9 := by
      simp only [u6,Terminal5FourteenThird.u6,nine,azero]
    rcases port with p | p | p | p <;> omega
  have small : n≤8 := by omega
  have linear : u6 n a=2*n+1+a := by
    dsimp only [u6,Terminal5FourteenThird.u6]
    omega
  unfold Selection
  rcases port with p | p | p | p <;> omega

theorem selected (n a b c d e f : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (cut5 : (n+a)/10=0)
    (cut7 : (v7 (u6 n a) b+c)/10=0)
    (cut9 : (y9 (w8 (v7 (u6 n a) b) c) d+e)/10=1)
    (seven : l11 (z10 (y9 (w8 (v7 (u6 n a) b) c) d) e) f=7) :
    Selection n a c ∧ y9 (w8 (v7 (u6 n a) b) c) d=12 ∧ e=1 := by
  have ub : u6 n a≤18 := Terminal5FourteenThird.mod_sum_bound _ _
  have wb : w8 (v7 (u6 n a) b) c≤18 := Terminal5FourteenThird.mod_sum_bound _ _
  have yb := Terminal5FourteenThird.y9_bound _ d wb hd
  have late := late_pair_inverse _ e f yb he hf cut9 seven
  have moving := moving8_inverse _ d wb hd late.1
  have middle := middle_inverse (u6 n a) b c ub hb hc cut7 moving
  exact ⟨source_inverse n a c ha cut5 middle,late⟩

theorem selected_values (n a c : Nat) (port : Selection n a c) :
    n∈[1,3,6,8] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases port with p | p | p | p <;> omega

#print axioms image5_pair
#print axioms image6_pair
#print axioms image7_pair
#print axioms image8_pair_head
#print axioms pair_ports
#print axioms image5
#print axioms v7_bound
#print axioms image6
#print axioms selected
#print axioms selected_values
end W20ScalarT240.Terminal5TenThird
