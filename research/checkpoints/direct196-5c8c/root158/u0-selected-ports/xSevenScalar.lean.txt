import Lean

/-! SOURCE_ONLY_UNCOMPILED. SAME NG/G/G propagation from the X sixth15,
seventh7 and eighth>=7 row. The reflected-seventh implication is retained. -/
namespace Direct196Overflow.SelectedXSeventhSevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem three_steps_x_fifteen_seven_scalar
    (x8 w6 w7 w8 v6 v7 v8 u6 u7 u8 : Nat)
    (xf7 xf8 wf6 wf7 wf8 vf6 vf7 vf8 uf7 uf8 : Nat)
    (xLower : 7≤x8)
    (bx7 : xf7≤1) (bx8 : xf8≤1)
    (bw6 : wf6≤1) (bw7 : wf7≤1) (bw8 : wf8≤1)
    (bv6 : vf6≤1) (bv7 : vf7≤1) (bv8 : vf8≤1)
    (bu7 : uf7≤1) (bu8 : uf8≤1)
    (xReverse : xf7=(x8+xf8)/10)
    (xw6 : w6=(15+1)%10+(15+0)%10)
    (xw7 : w7=(7+1)%10+(7+xf7)%10)
    (xw8 : w8=x8%10+(x8+xf8)%10)
    (wReverse6 : wf6=(w7+wf7)/10)
    (wReverse7 : wf7=(w8+wf8)/10)
    (wv6 : v6=w6%10+(3+(w6+wf6)/10)%10)
    (wv7 : v7=(w7+w6/10)%10+(w6+wf6)%10)
    (wv8 : v8=(w8+(w7+w6/10)/10)%10+(w7+wf7)%10)
    (vReverse6 : vf6=(v7+vf7)/10)
    (vReverse7 : vf7=(v8+vf8)/10)
    (vu6 : u6=v6%10+(6+(v6+vf6)/10)%10)
    (vu7 : u7=(v7+v6/10)%10+(v6+vf6)%10)
    (vu8 : u8=(v8+(v7+v6/10)/10)%10+(v7+vf7)%10)
    (uReverse7 : uf7=(u8+uf8)/10) :
    u6=11 ∧ 13≤u7 ∧ u7≤15 ∧ (u7≤14 → uf7=1) := by
  have wValues : w6=11 ∧ w7=15+xf7 ∧ w8≤18 := by omega
  have wCarry : wf6=1 := by omega
  have vValues : v6=5 ∧ v7=8+xf7 := by omega
  have uValues : u6=11 ∧ u7=13+xf7+vf6 := by omega
  have uPort : u7≤14 → uf7=1 := by
    intro low
    by_cases xZero : xf7=0
    · have xBounds : 7≤x8 ∧ x8≤9 := by omega
      have wEighth : 14≤w8 ∧ w8≤18 := by omega
      have wSevenCarry : wf7=1 := by omega
      have vEighth : 11≤v8 ∧ v8≤15 := by omega
      have vSevenCarry : vf7=1 := by omega
      have uEighth : 10≤u8 ∧ u8≤14 := by omega
      omega
    · have xOne : xf7=1 := by omega
      have vZero : vf6=0 ∧ vf7=0 := by omega
      have vEighth : 6≤v8 ∧ v8≤9 := by omega
      have uEighth : 15≤u8 ∧ u8≤18 := by omega
      omega
  exact ⟨uValues.1,by omega,by omega,uPort⟩

#print axioms three_steps_x_fifteen_seven_scalar
end Direct196Overflow.SelectedXSeventhSevenScalar
