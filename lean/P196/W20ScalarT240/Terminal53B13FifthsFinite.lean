import P196.W20ScalarT240.Terminal53B13BackFinite

/-!
Fifth-cell bindings in the same original B13 history.
Private coordinate helpers are exact attributed copies from C4BackFinite
961c0745 (itself crediting FourteenBack and TwelveBack).
No state census, free carry substitution, or full-cap realization is used.
SOURCE ONLY: compilation, replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53B13Fifths
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates51 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 51 [6,a,z,x,y] dst c = true) :
    dst.getD 1 0 = a%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 51 [6,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem coordinates50 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 50 [0,a,z,x,y] dst c = true) :
    dst.getD 2 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 50 [0,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem coordinates49 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 49 [10,a,z,x,y] dst c=true) :
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 49 [10,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

/-- The same B13 source fifth fixes the previous51 fifth and inward bit. -/
theorem phase51_fifth (Y y c : Nat)
    (hY : Y=8 ∨ Y=17 ∨ Y=18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 51 [6,8,11,6,y] [13,17,2,13,Y] c=true) :
    (Y=8 ∧ y=4 ∧ c=0) ∨ (Y=17 ∧ y=8 ∧ c=1) ∨
      (Y=18 ∧ y=9 ∧ c=0) := by
  have hin : (y+c)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 11 6 y c [13,17,2,13,Y] he
  change 13=(6+(11+8/10)/10)%10+(6+(y+c)/10)%10 at e3
  change Y=(y+(6+(11+8/10)/10)/10)%10+(y+c)%10 at e4
  omega

/-- Both earlier50 fourth choices give the same correlated fifth pairs. -/
theorem phase50_fifth (x Y y c : Nat)
    (hx : x=3 ∨ x=12) (hY : Y=4 ∨ Y=8 ∨ Y=9)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 50 [0,17,12,x,y] [6,8,11,6,Y] c=true) :
    (Y=4 ∧ (y=1 ∨ y=10)) ∨
      (Y=8 ∧ (y=5 ∨ y=14)) ∨ (Y=9 ∧ (y=6 ∨ y=15)) := by
  have hin : (y+c)/10≤1 := by omega
  obtain ⟨e2,e3,e4⟩ := coordinates50 17 12 x y c [6,8,11,6,Y] he
  change 6=(x+(12+17/10)/10)%10+(12+(x+(y+c)/10)/10)%10 at e3
  change Y=(y+(x+(12+17/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases hx with rfl | rfl <;>
    rcases hbits with hbit | hbit <;>
    simp [hbit] at e3 e4 <;> omega

/-- The phase49 fourth1 branch has fifth at least10; equality fixes its
same original depth-five high inlet to1. -/
theorem phase49_fifth_one (Y y c : Nat)
    (hY : Y=1 ∨ Y=10 ∨ Y=5 ∨ Y=14 ∨ Y=6 ∨ Y=15)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 49 [10,8,6,1,y] [0,17,12,3,Y] c=true) :
    (y=10 ∨ y=12 ∨ y=13 ∨ y=15 ∨ y=17) ∧ (y=10 → c=1) := by
  have hin : (y+c)/10≤1 := by omega
  obtain ⟨e2,e3,e4⟩ := coordinates49 8 6 1 y c [0,17,12,3,Y] he
  change 3=(1+(6+(8+1)/10)/10)%10+(1+(y+c)/10)%10 at e3
  change Y=(y+(1+(6+(8+1)/10)/10)/10)%10+(y+c)%10 at e4
  constructor <;> omega

/-- The phase49 fourth6 branch retains its five possible fifths and the
same actual inlet0 in its fifth5 subcase. -/
theorem phase49_fifth_six (Y y c : Nat)
    (hY : Y=1 ∨ Y=10 ∨ Y=5 ∨ Y=14 ∨ Y=6 ∨ Y=15)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 49 [10,8,6,6,y] [0,17,12,12,Y] c=true) :
    (y=0 ∨ y=2 ∨ y=3 ∨ y=5 ∨ y=7) ∧ (y=5 → c=0) := by
  have hin : (y+c)/10≤1 := by omega
  obtain ⟨e2,e3,e4⟩ := coordinates49 8 6 6 y c [0,17,12,12,Y] he
  change 12=(6+(6+(8+1)/10)/10)%10+(6+(y+c)/10)%10 at e3
  change Y=(y+(6+(6+(8+1)/10)/10)/10)%10+(y+c)%10 at e4
  constructor <;> omega

#print axioms phase51_fifth
#print axioms phase50_fifth
#print axioms phase49_fifth_one
#print axioms phase49_fifth_six
end W20ScalarT240.Terminal53B13Fifths
