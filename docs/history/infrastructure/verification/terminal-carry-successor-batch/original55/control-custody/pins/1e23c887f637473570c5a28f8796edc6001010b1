import P196.W20ScalarT240.Terminal5FourteenThirdAlgebra

/-! Symbolic next-column obstruction at actual phase5 [7,14,16,9].
Accepted phase11 return constraints are supplied as premises here.
No earlier finite table is recomputed. -/
namespace W20ScalarT240.Terminal5FourteenSixteenNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def w8 (b c : Nat) : Nat := 6+2*b+c
def t9 (w d : Nat) : Nat := w%10+8+(w+d)/10
def r10 (t e : Nat) : Nat := (t+1)%10+(t+e)%10
def l11 (r f : Nat) : Nat := r%10+5+(r+f)/10

theorem source_cut_zero (a : Nat) (ha : a≤1)
    (gate : (9+a)/10=0) : a=0 := by omega

theorem image5 : step 5 [7,14,16,9] 0=[15,9,13,9] := by rfl

theorem image6 (b : Nat) (hb : b≤1) :
    step 6 [15,9,13,9] b=[10,6,4,3+b] := by
  have cut : (9+b)/10=b := by omega
  change [10,0+(15+(9+(13+(9+b)/10)/10)/10)%10,
    4+(9+(13+(9+b)/10)/10)%10,
    0+(13+(9+b)/10)%10]=[10,6,4,3+b]
  rw [cut]
  have q : (13+b)/10=1 := by omega
  have r : (13+b)%10=3+b := by omega
  simp only [q,r,Nat.zero_add]

theorem image7 (b c : Nat) (hb : b≤1) (hc : c≤1) :
    step 7 [10,6,4,3+b] c=[1,13,8,w8 b c] := by
  have cut : (3+b+c)/10=0 := by omega
  have r0 : (3+b)%10=3+b := by omega
  have r1 : (3+b+c)%10=3+b+c := by omega
  change [1+(10+(6+(4+(3+b+c)/10)/10)/10)%10,
    7+(6+(4+(3+b+c)/10)/10)%10,
    4+(4+(3+b+c)/10)%10,
    (3+b)%10+(3+b+c)%10]=[1,13,8,w8 b c]
  have last : (3+b)%10+(3+b+c)%10=w8 b c := by
    rw [r0,r1]
    unfold w8
    omega
  rw [cut,last]

theorem w8_bounds (b c : Nat) (hb : b≤1) (hc : c≤1) :
    6≤w8 b c ∧ w8 b c≤9 := by unfold w8; omega

theorem image8 (w d : Nat) (hw : w≤9) (hd : d≤1) :
    step 8 [1,13,8,w] d=[5,12,t9 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [3+(1+(13+(8+(w+d)/10)/10)/10)%10,
    9+(13+(8+(w+d)/10)/10)%10,
    w%10+(8+(w+d)/10)%10]=[5,12,t9 w d]
  have h0 : 3+(1+(13+(8+(w+d)/10)/10)/10)%10=5 := by omega
  have h1 : 9+(13+(8+(w+d)/10)/10)%10=12 := by omega
  have h2 : w%10+(8+(w+d)/10)%10=t9 w d := by
    unfold t9
    omega
  rw [h0,h1,h2]

theorem t9_bounds (w d : Nat) (lower : 6≤w) (upper : w≤9) (hd : d≤1) :
    14≤t9 w d ∧ t9 w d≤18 := by unfold t9; omega

theorem image9 (t e : Nat) (lower : 14≤t) (upper : t≤18) (he : e≤1) :
    step 9 [5,12,t] e=[11,5,r10 t e] := by
  have cut : (t+e)/10=1 := by omega
  change [5+(5+(12+(t+e)/10)/10)%10,
    2+(12+(t+e)/10)%10,
    (t+1)%10+(t+e)%10]=[11,5,r10 t e]
  simp only [cut,r10]

theorem r10_linear (t e : Nat) (lower : 14≤t) (upper : t≤18) (he : e≤1) :
    r10 t e=2*t+e-19 := by unfold r10; omega

theorem r10_bounds (t e : Nat) (lower : 14≤t) (upper : t≤18) (he : e≤1) :
    9≤r10 t e ∧ r10 t e≤18 := by
  rw [r10_linear t e lower upper he]
  omega

theorem image10 (r f : Nat) (hr : r≤18) (hf : f≤1) :
    step 10 [11,5,r] f=[1,7,l11 r f] := by
  have quotient : (r+f)/10≤1 := by omega
  change [1,6+(11+(5+(r+f)/10)/10)%10,
    r%10+(5+(r+f)/10)%10]=[1,7,l11 r f]
  have h1 : 6+(11+(5+(r+f)/10)/10)%10=7 := by omega
  have h2 : r%10+(5+(r+f)/10)%10=l11 r f := by unfold l11; omega
  rw [h1,h2]

theorem third11_lower (r f : Nat) (lower : 9≤r) (upper : r≤18)
    (hf : f≤1) (late : l11 r f≤9) : 6≤l11 r f := by
  by_cases nine : r=9
  · rw [nine] at late
    unfold l11 at late
    omega
  · have ten : 10≤r := by omega
    unfold l11
    omega

private theorem six_inverse (r f : Nat) (lower : 9≤r) (upper : r≤18)
    (hf : f≤1) (six : l11 r f=6) : r=10 := by
  unfold l11 at six
  by_cases nine : r=9
  · rw [nine] at six
    omega
  · have ten : 10≤r := by omega
    have quotient : (r+f)/10=1 := by omega
    have remainder : r%10=r-10 := by omega
    rw [quotient,remainder] at six
    omega

theorem ports_from_six (b c d e f : Nat)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (six : l11 (r10 (t9 (w8 b c) d) e) f=6) :
    b=0 ∧ c=0 ∧ w8 b c=6 ∧ t9 (w8 b c) d=14 ∧ e=1 ∧
      r10 (t9 (w8 b c) d) e=10 := by
  have wb := w8_bounds b c hb hc
  have tb := t9_bounds (w8 b c) d wb.1 wb.2 hd
  have rb := r10_bounds (t9 (w8 b c) d) e tb.1 tb.2 he
  have rten := six_inverse _ f rb.1 rb.2 hf six
  have rlinear := r10_linear (t9 (w8 b c) d) e tb.1 tb.2 he
  have tport : t9 (w8 b c) d=14 ∧ e=1 := by omega
  have wvalue : w8 b c=6 := by
    have tvalue := tport.1
    have remainder : w8 b c%10=w8 b c := Nat.mod_eq_of_lt (by omega)
    unfold t9 at tvalue
    rw [remainder] at tvalue
    omega
  have wlinear : w8 b c=6+2*b+c := rfl
  have bzero : b=0 := by omega
  have czero : c=0 := by omega
  exact ⟨bzero,czero,wvalue,tport.1,tport.2,rten⟩

theorem image5_eight (a : Nat) (ha : a≤1) :
    step 5 [7,14,16,8] a=[15,9,13,17+a] := by
  have cut : (8+a)/10=0 := by omega
  change [7+(7+(14+(16+(8+a)/10)/10)/10)%10,
    4+(14+(16+(8+a)/10)/10)%10,
    7+(16+(8+a)/10)%10,9+(8+a)%10]=[15,9,13,17+a]
  have last : 9+(8+a)%10=17+a := by omega
  rw [cut,last]

theorem image6_eight (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 6 [15,9,13,17+a] b=[10,6,4,12+a] := by
  have cut : (17+a+b)/10=1 := by omega
  change [10,0+(15+(9+(13+(17+a+b)/10)/10)/10)%10,
    4+(9+(13+(17+a+b)/10)/10)%10,
    (17+a+1)%10+(13+(17+a+b)/10)%10]=[10,6,4,12+a]
  rw [cut]
  have last : (17+a+1)%10+4=12+a := by omega
  rw [last]

theorem eighth_gate_impossible (a c : Nat) (ha : a≤1) (hc : c≤1)
    (gate : (12+a+c)/10=0) : False := by omega

#print axioms image5_eight
#print axioms image6_eight
#print axioms eighth_gate_impossible
#print axioms source_cut_zero
#print axioms image5
#print axioms image6
#print axioms image7
#print axioms w8_bounds
#print axioms image8
#print axioms t9_bounds
#print axioms image9
#print axioms r10_linear
#print axioms r10_bounds
#print axioms image10
#print axioms third11_lower
#print axioms ports_from_six
end W20ScalarT240.Terminal5FourteenSixteenNineClosed
