import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenSixLowFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def u6 (y a : Nat) : Nat := 2*y+a
def v7 (u b : Nat) : Nat := (u+1)%10+(u+b)/10
def w8 (v c : Nat) : Nat := 2*v+c
def z9 (w d : Nat) : Nat := (w+1)%10+(w+d)/10
def t10 (z e : Nat) : Nat := (z+1)%10+(z+e)%10

theorem image5 (y a : Nat) (gate : (y+a)/10=0) :
    step 5 [7,10,6,5,y] a=[15,0,13,10,u6 y a] := by
  change [7+(7+(10+(6+(5+(y+a)/10)/10)/10)/10)%10,
    0+(10+(6+(5+(y+a)/10)/10)/10)%10,
    7+(6+(5+(y+a)/10)/10)%10,
    5+(5+(y+a)/10)%10,
    y%10+(y+a)%10]=[15,0,13,10,u6 y a]
  have last : y%10+(y+a)%10=u6 y a := by unfold u6; omega
  rw [gate,last]

theorem image6 (u b : Nat) (hu : u≤18) (hb : b≤1) :
    step 6 [15,0,13,10,u] b=[10,6,4,5,v7 u b] := by
  change [10,1+(15+(0+(13+(10+(u+b)/10)/10)/10)/10)%10,
    3+(0+(13+(10+(u+b)/10)/10)/10)%10,
    1+(13+(10+(u+b)/10)/10)%10,
    (u+1)%10+(10+(u+b)/10)%10]=[10,6,4,5,v7 u b]
  have quotient : (u+b)/10≤1 := by omega
  have second : 1+(15+(0+(13+(10+(u+b)/10)/10)/10)/10)%10=6 := by omega
  have third : 3+(0+(13+(10+(u+b)/10)/10)/10)%10=4 := by omega
  have fourth : 1+(13+(10+(u+b)/10)/10)%10=5 := by omega
  have last : (u+1)%10+(10+(u+b)/10)%10=v7 u b := by unfold v7; omega
  rw [second,third,fourth,last]

theorem image7 (v c : Nat) (gate : (v+c)/10=0) :
    step 7 [10,6,4,5,v] c=[1,13,8,10,w8 v c] := by
  change [1+(10+(6+(4+(5+(v+c)/10)/10)/10)/10)%10,
    7+(6+(4+(5+(v+c)/10)/10)/10)%10,
    4+(4+(5+(v+c)/10)/10)%10,
    5+(5+(v+c)/10)%10,
    v%10+(v+c)%10]=[1,13,8,10,w8 v c]
  have last : v%10+(v+c)%10=w8 v c := by unfold w8; omega
  rw [gate,last]

theorem image8 (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 8 [1,13,8,10,w] d=[5,12,9,z9 w d] := by
  change [3+(1+(13+(8+(10+(w+d)/10)/10)/10)/10)%10,
    9+(13+(8+(10+(w+d)/10)/10)/10)%10,
    0+(8+(10+(w+d)/10)/10)%10,
    (w+1)%10+(10+(w+d)/10)%10]=[5,12,9,z9 w d]
  have quotient : (w+d)/10≤1 := by omega
  have first : 3+(1+(13+(8+(10+(w+d)/10)/10)/10)/10)%10=5 := by omega
  have second : 9+(13+(8+(10+(w+d)/10)/10)/10)%10=12 := by omega
  have third : 0+(8+(10+(w+d)/10)/10)%10=9 := by omega
  have last : (w+1)%10+(10+(w+d)/10)%10=z9 w d := by unfold z9; omega
  rw [first,second,third,last]

theorem image9 (z e : Nat) (gate : (z+e)/10=1) :
    step 9 [5,12,9,z] e=[11,5,0,t10 z e] := by
  change [5+(5+(12+(9+(z+e)/10)/10)/10)%10,
    2+(12+(9+(z+e)/10)/10)%10,
    0+(9+(z+e)/10)%10,
    (z+1)%10+(z+e)%10]=[11,5,0,t10 z e]
  simp only [gate,t10]

theorem image10 (t f : Nat) (ht : t≤2) (hf : f≤1) :
    step 10 [11,5,0,t] f=[1,7,5,t] := by
  change [1,6+(11+(5+(0+(t+f)/10)/10)/10)%10,
    0+(5+(0+(t+f)/10)/10)%10,
    t%10+(0+(t+f)/10)%10]=[1,7,5,t]
  have quotient : (t+f)/10=0 := by omega
  have second : 6+(11+(5+(0+(t+f)/10)/10)/10)%10=7 := by omega
  have third : 0+(5+(0+(t+f)/10)/10)%10=5 := by omega
  have last : t%10+(0+(t+f)/10)%10=t := by omega
  rw [second,third,last]

theorem bounds (y a b c d e : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (gate5 : (y+a)/10=0)
    (gate7 : (v7 (u6 y a) b+c)/10=0)
    (gate9 : (z9 (w8 (v7 (u6 y a) b) c) d+e)/10=1) :
    u6 y a≤18 ∧ v7 (u6 y a) b≤9 ∧
    w8 (v7 (u6 y a) b) c≤18 ∧
    z9 (w8 (v7 (u6 y a) b) c) d≤10 ∧
    t10 (z9 (w8 (v7 (u6 y a) b) c) d) e≤2 := by
  have hu : u6 y a≤18 := by unfold u6; omega
  have hv : v7 (u6 y a) b≤9 := by omega
  have hw : w8 (v7 (u6 y a) b) c≤18 := by unfold w8; omega
  have quotient : (w8 (v7 (u6 y a) b) c+d)/10≤1 := by omega
  have hz : z9 (w8 (v7 (u6 y a) b) c) d≤10 := by unfold z9; omega
  have ht : t10 (z9 (w8 (v7 (u6 y a) b) c) d) e≤2 := by unfold t10; omega
  exact ⟨hu,hv,hw,hz,ht⟩

def SourcePort (y a : Nat) : Prop :=
  (y=4 ∧ a=0) ∨ (y=8 ∧ a=1)

theorem selected (y a b c d e f : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (gate5 : (y+a)/10=0)
    (gate7 : (v7 (u6 y a) b+c)/10=0)
    (gate9 : (z9 (w8 (v7 (u6 y a) b) c) d+e)/10=1)
    (terminal : t10 (z9 (w8 (v7 (u6 y a) b) c) d) e=2) :
    SourcePort y a ∧ c=0 ∧ e=1 ∧
    v7 (u6 y a) b=9 ∧ w8 (v7 (u6 y a) b) c=18 ∧
    z9 (w8 (v7 (u6 y a) b) c) d=10 ∧
    (w8 (v7 (u6 y a) b) c+d)/10=1 ∧
    (t10 (z9 (w8 (v7 (u6 y a) b) c) d) e+f)/10=0 := by
  obtain ⟨hu,hv,hw,hz,_ht⟩ := bounds y a b c d e ha hb hc hd he gate5 gate7 gate9
  have late : z9 (w8 (v7 (u6 y a) b) c) d=10 ∧ e=1 := by
    unfold t10 at terminal
    omega
  have middle : w8 (v7 (u6 y a) b) c=18 := by
    have table : ∀ (w : Fin 19) (d : Fin 2),
        z9 w.val d.val=10 → w.val=18 := by
      decide +kernel
    exact table ⟨w8 (v7 (u6 y a) b) c,by omega⟩ ⟨d,by omega⟩ late.1
  have earlier : v7 (u6 y a) b=9 ∧ c=0 := by
    unfold w8 at middle
    omega
  have source : SourcePort y a := by
    have table : ∀ (y : Fin 10) (a b : Fin 2),
        (y.val+a.val)/10=0 → v7 (u6 y.val a.val) b.val=9 →
        SourcePort y.val a.val := by
      unfold SourcePort
      decide +kernel
    exact table ⟨y,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ gate5 earlier.1
  exact ⟨source,earlier.2,late.2,earlier.1,middle,late.1,by omega,by omega⟩

#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9
#print axioms image10
#print axioms bounds
#print axioms selected
end W20ScalarT240.Terminal5TenSixLowFifth
