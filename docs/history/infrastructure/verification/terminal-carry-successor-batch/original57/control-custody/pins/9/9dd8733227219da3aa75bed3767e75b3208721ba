import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenSixEightSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def u6 (t e : Nat) : Nat := t%10+(t+e)%10
def v7 (u f : Nat) : Nat := (u+1)%10+7+(u+f)/10
def w8 (v g : Nat) : Nat := 2*v+g
def y9 (w h : Nat) : Nat := (w+1)%10+(18+(w+h)/10)%10
def z10 (y i : Nat) : Nat := (y+1)%10+(y+i)%10
def r11 (z j : Nat) : Nat := z%10+2+(z+j)/10

theorem image5 (t e : Nat) (gate : (t+e)/10=1) :
    step 5 [7,10,6,5,8,t] e=[15,0,13,10,17,u6 t e] := by
  change [7+(7+(10+(6+(5+(8+(t+e)/10)/10)/10)/10)/10)%10,
    0+(10+(6+(5+(8+(t+e)/10)/10)/10)/10)%10,
    7+(6+(5+(8+(t+e)/10)/10)/10)%10,
    5+(5+(8+(t+e)/10)/10)%10,
    8+(8+(t+e)/10)%10,
    t%10+(t+e)%10]=[15,0,13,10,17,u6 t e]
  simp only [gate,u6]

theorem image6 (u f : Nat) (hu : u≤18) (hf : f≤1) :
    step 6 [15,0,13,10,17,u] f=[10,6,4,5,9,v7 u f] := by
  change [10,1+(15+(0+(13+(10+(17+(u+f)/10)/10)/10)/10)/10)%10,
    3+(0+(13+(10+(17+(u+f)/10)/10)/10)/10)%10,
    1+(13+(10+(17+(u+f)/10)/10)/10)%10,
    8+(10+(17+(u+f)/10)/10)%10,
    (u+1)%10+(17+(u+f)/10)%10]=[10,6,4,5,9,v7 u f]
  have quotient : (u+f)/10≤1 := by omega
  have second : 1+(15+(0+(13+(10+(17+(u+f)/10)/10)/10)/10)/10)%10=6 := by omega
  have third : 3+(0+(13+(10+(17+(u+f)/10)/10)/10)/10)%10=4 := by omega
  have fourth : 1+(13+(10+(17+(u+f)/10)/10)/10)%10=5 := by omega
  have fifth : 8+(10+(17+(u+f)/10)/10)%10=9 := by omega
  have last : (u+1)%10+(17+(u+f)/10)%10=v7 u f := by unfold v7; omega
  rw [second,third,fourth,fifth,last]

theorem image7 (v g : Nat) (gate : (v+g)/10=0) :
    step 7 [10,6,4,5,9,v] g=[1,13,8,10,18,w8 v g] := by
  change [1+(10+(6+(4+(5+(9+(v+g)/10)/10)/10)/10)/10)%10,
    7+(6+(4+(5+(9+(v+g)/10)/10)/10)/10)%10,
    4+(4+(5+(9+(v+g)/10)/10)/10)%10,
    5+(5+(9+(v+g)/10)/10)%10,
    9+(9+(v+g)/10)%10,
    v%10+(v+g)%10]=[1,13,8,10,18,w8 v g]
  have last : v%10+(v+g)%10=w8 v g := by unfold w8; omega
  rw [gate,last]

theorem image8 (w h : Nat) (hw : w≤18) (hh : h≤1) :
    step 8 [1,13,8,10,18,w] h=[5,12,9,10,y9 w h] := by
  change [3+(1+(13+(8+(10+(18+(w+h)/10)/10)/10)/10)/10)%10,
    9+(13+(8+(10+(18+(w+h)/10)/10)/10)/10)%10,
    0+(8+(10+(18+(w+h)/10)/10)/10)%10,
    9+(10+(18+(w+h)/10)/10)%10,
    (w+1)%10+(18+(w+h)/10)%10]=[5,12,9,10,y9 w h]
  have quotient : (w+h)/10≤1 := by omega
  have first : 3+(1+(13+(8+(10+(18+(w+h)/10)/10)/10)/10)/10)%10=5 := by omega
  have second : 9+(13+(8+(10+(18+(w+h)/10)/10)/10)/10)%10=12 := by omega
  have third : 0+(8+(10+(18+(w+h)/10)/10)/10)%10=9 := by omega
  have fourth : 9+(10+(18+(w+h)/10)/10)%10=10 := by omega
  simpa only [first,second,third,fourth,y9]

theorem image9 (y i : Nat) (gate : (y+i)/10=1) :
    step 9 [5,12,9,10,y] i=[11,5,0,2,z10 y i] := by
  change [5+(5+(12+(9+(10+(y+i)/10)/10)/10)/10)%10,
    2+(12+(9+(10+(y+i)/10)/10)/10)%10,
    0+(9+(10+(y+i)/10)/10)%10,
    1+(10+(y+i)/10)%10,
    (y+1)%10+(y+i)%10]=[11,5,0,2,z10 y i]
  simp only [gate,z10]

theorem image10 (z j : Nat) (hz : z≤18) (hj : j≤1) :
    step 10 [11,5,0,2,z] j=[1,7,5,2,r11 z j] := by
  change [1,6+(11+(5+(0+(2+(z+j)/10)/10)/10)/10)%10,
    0+(5+(0+(2+(z+j)/10)/10)/10)%10,
    2+(0+(2+(z+j)/10)/10)%10,
    z%10+(2+(z+j)/10)%10]=[1,7,5,2,r11 z j]
  have quotient : (z+j)/10≤1 := by omega
  have second : 6+(11+(5+(0+(2+(z+j)/10)/10)/10)/10)%10=7 := by omega
  have third : 0+(5+(0+(2+(z+j)/10)/10)/10)%10=5 := by omega
  have fourth : 2+(0+(2+(z+j)/10)/10)%10=2 := by omega
  have last : z%10+(2+(z+j)/10)%10=r11 z j := by unfold r11; omega
  rw [second,third,fourth,last]

def SourcePort (t e : Nat) : Prop :=
  (t=10 ∧ e=1) ∨ (t=15 ∧ e=0)

def BadPort (t e f g h i j : Nat) : Prop :=
  (t=9 ∨ t=14) ∧ e=1 ∧ f=0 ∧ g=0 ∧ i=0 ∧ j=0 ∧
  u6 t e=9 ∧ v7 (u6 t e) f=7 ∧
  w8 (v7 (u6 t e) f) g=14 ∧
  y9 (w8 (v7 (u6 t e) f) g) h=14 ∧
  z10 (y9 (w8 (v7 (u6 t e) f) g) h) i=9

def GoodPort (t e f g h i j : Nat) : Prop :=
  SourcePort t e ∧ g=0 ∧ i=1 ∧
  v7 (u6 t e) f=9 ∧ w8 (v7 (u6 t e) f) g=18 ∧
  y9 (w8 (v7 (u6 t e) f) g) h=18 ∧
  z10 (y9 (w8 (v7 (u6 t e) f) g) h) i=18 ∧
  r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j=11

theorem bounds (t e f g h i j : Nat)
    (ht : t≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hh : h≤1) (hi : i≤1) (hj : j≤1)
    (source : (t+e)/10=1)
    (middle : (v7 (u6 t e) f+g)/10=0) :
    u6 t e≤18 ∧
    7≤v7 (u6 t e) f ∧ v7 (u6 t e) f≤9 ∧
    14≤w8 (v7 (u6 t e) f) g ∧ w8 (v7 (u6 t e) f) g≤18 ∧
    y9 (w8 (v7 (u6 t e) f) g) h=w8 (v7 (u6 t e) f) g ∧
    9≤z10 (y9 (w8 (v7 (u6 t e) f) g) h) i ∧
    z10 (y9 (w8 (v7 (u6 t e) f) g) h) i≤18 ∧
    r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j≤12 := by
  have ub : u6 t e≤18 := by unfold u6; omega
  have vl : 7≤v7 (u6 t e) f := by unfold v7; omega
  have vu : v7 (u6 t e) f≤9 := by omega
  have wl : 14≤w8 (v7 (u6 t e) f) g := by unfold w8; omega
  have wu : w8 (v7 (u6 t e) f) g≤18 := by unfold w8; omega
  have wy : y9 (w8 (v7 (u6 t e) f) g) h=w8 (v7 (u6 t e) f) g := by
    unfold y9
    omega
  have zl : 9≤z10 (y9 (w8 (v7 (u6 t e) f) g) h) i := by
    unfold z10
    rw [wy]
    omega
  have zu : z10 (y9 (w8 (v7 (u6 t e) f) g) h) i≤18 := by
    unfold z10
    rw [wy]
    omega
  have ru : r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j≤12 := by
    unfold r11
    omega
  exact ⟨ub,vl,vu,wl,wu,wy,zl,zu,ru⟩

/-- The extra Z10=9 arm is retained here; only an actual shifted6 trap removes it. -/
theorem selected (t e f g h i j : Nat)
    (ht : t≤18) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hh : h≤1) (hi : i≤1) (hj : j≤1)
    (source : (t+e)/10=1)
    (middle : (v7 (u6 t e) f+g)/10=0)
    (later : (y9 (w8 (v7 (u6 t e) f) g) h+i)/10=1)
    (terminal : r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j=11 ∨
      r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j=16) :
    BadPort t e f g h i j ∨ GoodPort t e f g h i j := by
  obtain ⟨ub,vl,vu,wl,wu,wy,zl,zu,ru⟩ :=
    bounds t e f g h i j ht he hf hg hh hi hj source middle
  have rvalue : r11 (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i) j=11 := by
    rcases terminal with h11 | h16
    · exact h11
    · omega
  have zcases : (z10 (y9 (w8 (v7 (u6 t e) f) g) h) i=9 ∧ j=0) ∨
      z10 (y9 (w8 (v7 (u6 t e) f) g) h) i=18 := by
    have inverse : ∀ Z J : Nat, 9≤Z → Z≤18 → J≤1 →
        Z%10+2+(Z+J)/10=11 → ((Z=9 ∧ J=0) ∨ Z=18) := by
      intro Z J lower upper jb value
      have quotient : (Z+J)/10=0 ∨ (Z+J)/10=1 := by omega
      rcases quotient with q0 | q1
      · have nine : Z=9 := by omega
        exact Or.inl ⟨nine,by omega⟩
      · have remainder : Z%10=8 := by omega
        exact Or.inr (by omega)
    exact inverse _ j zl zu hj (by simpa only [r11] using rvalue)
  rcases zcases with bad | good
  · have yi : y9 (w8 (v7 (u6 t e) f) g) h=14 ∧ i=0 := by
      have hz := bad.1
      unfold z10 at hz
      omega
    have wvalue : w8 (v7 (u6 t e) f) g=14 := wy.symm.trans yi.1
    have vg : v7 (u6 t e) f=7 ∧ g=0 := by
      unfold w8 at wvalue
      omega
    have uf : u6 t e=9 ∧ f=0 := by
      have inverse : ∀ U F : Nat, U≤18 → F≤1 →
          (U+1)%10+7+(U+F)/10=7 → U=9 ∧ F=0 := by
        intro U F upper fb value
        have digits : (U+1)%10=0 ∧ (U+F)/10=0 := by omega
        have nine : U=9 := by omega
        exact ⟨nine,by omega⟩
      exact inverse _ f ub hf (by simpa only [v7] using vg.1)
    have te : (t=9 ∨ t=14) ∧ e=1 := by
      have hu := uf.1
      unfold u6 at hu
      omega
    exact Or.inl ⟨te.1,te.2,uf.2,vg.2,yi.2,bad.2,uf.1,vg.1,wvalue,yi.1,bad.1⟩
  · have yi : y9 (w8 (v7 (u6 t e) f) g) h=18 ∧ i=1 := by
      have hz := good
      unfold z10 at hz
      omega
    have wvalue : w8 (v7 (u6 t e) f) g=18 := wy.symm.trans yi.1
    have vg : v7 (u6 t e) f=9 ∧ g=0 := by
      unfold w8 at wvalue
      omega
    have uvalues : u6 t e=1 ∨ u6 t e=10 := by
      have inverse : ∀ U F : Nat, U≤18 → F≤1 →
          (U+1)%10+7+(U+F)/10=9 → U=1 ∨ U=10 := by
        intro U F upper fb value
        have quotient : (U+F)/10=0 ∨ (U+F)/10=1 := by omega
        rcases quotient with q0 | q1
        · have remainder : (U+1)%10=2 := by omega
          exact Or.inl (by omega)
        · have remainder : (U+1)%10=1 := by omega
          exact Or.inr (by omega)
      exact inverse _ f ub hf (by simpa only [v7] using vg.1)
    have te : SourcePort t e := by
      unfold SourcePort
      rcases uvalues with hu | hu <;> unfold u6 at hu <;> omega
    exact Or.inr ⟨te,vg.2,yi.2,vg.1,wvalue,yi.1,good,rvalue⟩

theorem bad_six_low_exit (l : Nat) (hl : l≤1) :
    (norm [15,0,13,10,17,9] l).2=1 := by
  change (9+(17+(10+(13+(0+(15+l)/10)/10)/10)/10)/10)/10=1
  have first : (15+l)/10=1 := by omega
  rw [first]

/-- A fixed local negative control, not a full caps realization. -/
theorem exceptional_local_control :
    (9+1)/10=1 ∧ (v7 (u6 9 1) 0+0)/10=0 ∧
    (y9 (w8 (v7 (u6 9 1) 0) 0) 0+0)/10=1 ∧
    z10 (y9 (w8 (v7 (u6 9 1) 0) 0) 0) 0=9 ∧
    r11 (z10 (y9 (w8 (v7 (u6 9 1) 0) 0) 0) 0) 0=11 := by
  decide

#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9
#print axioms image10
#print axioms bounds
#print axioms selected
#print axioms bad_six_low_exit
#print axioms exceptional_local_control
end W20ScalarT240.Terminal5TenSixEightSixth
