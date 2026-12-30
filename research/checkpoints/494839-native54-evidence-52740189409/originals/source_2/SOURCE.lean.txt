import P196.W20ScalarT240.Terminal5SevenSecond

/-! Symbolic phase5 [7,14,t] transport. Accepted phase11 second7 is
the terminal premise; no earlier classifier or finite table is recomputed. -/
namespace W20ScalarT240.Terminal5FourteenThird
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def u6 (n a : Nat) : Nat := (n+1)%10+(n+a)%10
def v7 (u : Nat) : Nat := (u+1)%10
def w8 (v c : Nat) : Nat := v%10+(v+c)%10
def y9 (w d : Nat) : Nat := (w+1)%10+3+(w+d)/10
def z10 (y e : Nat) : Nat := y%10+(y+e)%10
def l11 (z f : Nat) : Nat := (z+1)%10+1+(z+f)/10

def Selection (n a c : Nat) : Prop :=
  (n=16 ∧ a=0 ∧ c=0) ∨ (n=18 ∧ a=0 ∧ c=1)

theorem mod_sum_bound (x y : Nat) : x%10+y%10≤18 := by omega

theorem y9_bound (w d : Nat) (hw : w≤18) (hd : d≤1) :
    y9 w d≤13 := by
  have quotient : (w+d)/10≤1 := by omega
  unfold y9
  omega

theorem l11_bound (z f : Nat) (hz : z≤18) (hf : f≤1) :
    l11 z f≤11 := by
  have quotient : (z+f)/10≤1 := by omega
  unfold l11
  omega

theorem image5_pair (a : Nat) (ha : a≤1) :
    step 5 [7,14] a=[15,8+a] := by
  change [7+(7+(14+a)/10)%10,4+(14+a)%10]=[15,8+a]
  have h0 : 7+(7+(14+a)/10)%10=15 := by omega
  have h1 : 4+(14+a)%10=8+a := by omega
  rw [h0,h1]

theorem pair_ports (a b c d r s : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (er : r=(9+a)%10+5+(8+a+b)/10)
    (head8 : 1+(r+c)/10=1)
    (es : s=(r+1)%10+(r+c)%10)
    (head9 : s%10+1+(s+d)/10=5) :
    a=1 ∧ b=1 ∧ c=0 ∧ r=6 ∧ s=13 := by
  have cut : (r+c)/10=0 := by omega
  have aone : a=1 := by
    by_cases azero : a=0
    · have rfourteen : r=14 := by rw [azero] at er; omega
      omega
    · omega
  have rlinear : r=5+b := by rw [aone] at er; omega
  have slinear : s=11+2*b+c := by rw [rlinear] at es; omega
  have sb : 11≤s ∧ s≤14 := by omega
  have sq : (s+d)/10=1 := by omega
  have sr : s%10=s-10 := by omega
  have svalue : s=13 := by rw [sq,sr] at head9; omega
  omega

theorem image5 (n a : Nat) (cut : (n+a)/10=1) :
    step 5 [7,14,n] a=[15,9,u6 n a] := by
  change [7+(7+(14+(n+a)/10)/10)%10,
    4+(14+(n+a)/10)%10,(n+1)%10+(n+a)%10]=[15,9,u6 n a]
  simp only [cut,u6]

theorem image6 (u b : Nat) (cut : (u+b)/10=1) :
    step 6 [15,9,u] b=[10,6,v7 u] := by
  change [10,0+(15+(9+(u+b)/10)/10)%10,
    (u+1)%10+(9+(u+b)/10)%10]=[10,6,v7 u]
  simp only [cut,v7,Nat.add_zero]
  rfl

theorem image7 (v c : Nat) (cut : (v+c)/10=0) :
    step 7 [10,6,v] c=[1,13,w8 v c] := by
  change [1+(10+(6+(v+c)/10)/10)%10,
    7+(6+(v+c)/10)%10,v%10+(v+c)%10]=[1,13,w8 v c]
  simp only [cut,w8]

theorem image8 (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 8 [1,13,w] d=[5,y9 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [3+(1+(13+(w+d)/10)/10)%10,
    (w+1)%10+(13+(w+d)/10)%10]=[5,y9 w d]
  have h0 : 3+(1+(13+(w+d)/10)/10)%10=5 := by omega
  have h1 : (w+1)%10+(13+(w+d)/10)%10=y9 w d := by
    unfold y9
    omega
  rw [h0,h1]

theorem image9_raw (y e : Nat) (hy : y≤18) (he : e≤1) :
    step 9 [5,y] e=[10+(y+e)/10,z10 y e] := by
  have quotient : (y+e)/10≤1 := by omega
  change [5+(5+(y+e)/10)%10,y%10+(y+e)%10]=[10+(y+e)/10,z10 y e]
  have h0 : 5+(5+(y+e)/10)%10=10+(y+e)/10 := by omega
  simpa only [h0,z10]

theorem image9 (y e : Nat) (cut : (y+e)/10=1) :
    step 9 [5,y] e=[11,z10 y e] := by
  change [5+(5+(y+e)/10)%10,y%10+(y+e)%10]=[11,z10 y e]
  simp only [cut,z10]

theorem image10 (z f : Nat) (hz : z≤18) (hf : f≤1) :
    step 10 [11,z] f=[1,l11 z f] := by
  have quotient : (z+f)/10≤1 := by omega
  change [1,(z+1)%10+(11+(z+f)/10)%10]=[1,l11 z f]
  have h1 : (z+1)%10+(11+(z+f)/10)%10=l11 z f := by
    unfold l11
    omega
  rw [h1]

private theorem late_pair_inverse (y e f : Nat)
    (hy : y≤13) (he : e≤1) (hf : f≤1)
    (cut : (y+e)/10=1) (seven : l11 (z10 y e) f=7) :
    y=12 ∧ e=1 := by
  have lower : 9≤y := by omega
  by_cases nine : y=9
  · have eone : e=1 := by omega
    have zvalue : z10 y e=9 := by simp only [z10,nine,eone]
    rw [zvalue] at seven
    unfold l11 at seven
    omega
  · have ten : 10≤y := by omega
    have zlinear : z10 y e=2*y+e-20 := by unfold z10; omega
    have zbound : z10 y e≤7 := by omega
    have llinear : l11 (z10 y e) f=z10 y e+2 := by unfold l11; omega
    rw [llinear] at seven
    omega

private theorem moving8_inverse (w d : Nat)
    (hw : w≤18) (hd : d≤1) (image : y9 w d=12) :
    w=8 ∨ w=17 := by
  unfold y9 at image
  by_cases small : w≤8
  · have quotient : (w+d)/10=0 := by omega
    have remainder : (w+1)%10=w+1 := by omega
    rw [quotient,remainder] at image
    exact Or.inl (by omega)
  · by_cases nine : w=9
    · rw [nine] at image
      omega
    · have ten : 10≤w := by omega
      have quotient : (w+d)/10=1 := by omega
      have remainder : (w+1)%10=w-9 := by omega
      rw [quotient,remainder] at image
      exact Or.inr (by omega)

private theorem middle_inverse (u b c w : Nat)
    (hu : u≤18) (hb : b≤1) (hc : c≤1)
    (cut6 : (u+b)/10=1) (cut7 : (v7 u+c)/10=0)
    (image : w=w8 (v7 u) c) (values : w=8 ∨ w=17) :
    (u=13 ∧ c=0) ∨ (u=17 ∧ c=1) := by
  have lower : 9≤u := by omega
  have vbound : v7 u≤9 := by unfold v7; omega
  have vlinear : v7 u=u-9 := by unfold v7; omega
  have wlinear : w=2*v7 u+c := by
    rw [image]
    unfold w8
    omega
  rcases values with eight | seventeen <;> omega

private theorem source_inverse (n a c u : Nat)
    (hn : n≤18) (ha : a≤1)
    (cut5 : (n+a)/10=1) (image : u=u6 n a)
    (port : (u=13 ∧ c=0) ∨ (u=17 ∧ c=1)) :
    Selection n a c := by
  have lower : 9≤n := by omega
  have notNine : n≠9 := by
    intro nine
    have aone : a=1 := by omega
    have uzero : u=0 := by simp only [image,u6,nine,aone]
    rcases port with p | p <;> omega
  have ten : 10≤n := by omega
  have linear : u=2*n-19+a := by rw [image]; unfold u6; omega
  unfold Selection
  rcases port with p | p <;> omega

theorem selected (n a b c d e f : Nat)
    (hn : n≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (cut5 : (n+a)/10=1)
    (cut6 : (u6 n a+b)/10=1)
    (cut7 : (v7 (u6 n a)+c)/10=0)
    (cut9 : (y9 (w8 (v7 (u6 n a)) c) d+e)/10=1)
    (seven : l11 (z10 (y9 (w8 (v7 (u6 n a)) c) d) e) f=7) :
    Selection n a c ∧ y9 (w8 (v7 (u6 n a)) c) d=12 ∧ e=1 := by
  have ub : u6 n a≤18 := mod_sum_bound (n+1) (n+a)
  have wb : w8 (v7 (u6 n a)) c≤18 := mod_sum_bound _ _
  have yb := y9_bound _ d wb hd
  have late := late_pair_inverse _ e f yb he hf cut9 seven
  have middleValues := moving8_inverse _ d wb hd late.1
  have middle := middle_inverse (u6 n a) b c _ ub hb hc cut6 cut7 rfl middleValues
  exact ⟨source_inverse n a c (u6 n a) hn ha cut5 rfl middle,late⟩

theorem selected_values (n a c : Nat) (port : Selection n a c) :
    (n=16 ∨ n=18) ∧ a=0 := by
  rcases port with p | p <;> omega

#print axioms mod_sum_bound
#print axioms y9_bound
#print axioms l11_bound
#print axioms image5_pair
#print axioms pair_ports
#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9_raw
#print axioms image9
#print axioms image10
#print axioms selected
#print axioms selected_values
end W20ScalarT240.Terminal5FourteenThird
