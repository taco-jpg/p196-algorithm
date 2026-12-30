import P196.Boundaries.UniformCaps.UniformLeftTemporal.PhysicalDomains

/-! A necessary third-cell restriction in the root last-pair (2,2)
branch of an original rotation-zero LEFT cap.  The proof uses the
shared physical opening edges 0-to1-to2-to3 and their actual carries. -/
namespace N76UniformLeftRootThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal N76UniformLeftTailDomains N76UniformLeftTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem root_two_opening_arithmetic
    (w k z1 x1 a1 x2 b2 : Nat)
    (hw : w≤18) (hk : k≤1)
    (hz1 : z1≤18) (ha1 : a1≤1) (hb2 : b2≤1)
    (hx1 : x1=(2+(2+(w+k)/10)/10)%10+2)
    (hz1eq : z1=(2+(w+k)/10)%10+w%10)
    (hx2 : x2=(x1+(z1+a1)/10)%10+x1%10)
    (hc2 : 16=(8+(x2+b2)/10)%10+x2%10) :
    w≤7 ∨ (10≤w ∧ w≤16) := by
  have ha0 : (w+k)/10≤1 := by omega
  have hb0 : (2+(w+k)/10)/10=0 := by omega
  have hx1four : x1=4 := by
    simpa only [hb0] using hx1
  have hb1 : (z1+a1)/10≤1 := by omega
  have hx2eq : x2=8+(z1+a1)/10 := by omega
  have hx2bounds : 8≤x2 ∧ x2≤9 := by omega
  have hx2eight : x2=8 := by omega
  have hb1zero : (z1+a1)/10=0 := by omega
  have hz1small : z1≤9 := by omega
  omega

/-- The three actual opening edges exclude four third-cell values when
the original root's last two free coefficients are both two. -/
theorem root_two_third_of_opening_edges
    (w0 k0 z1 x1 w1 k1 z2 x2 w2 k2 z3 x3 : Nat)
    (h0 : TwoTailStep true false 2 2 2 w0 k0 z1 x1)
    (h1 : TwoTailStep false false 4 z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false 8 z2 x2 w2 k2 z3 x3) :
    w0≤7 ∨ (10≤w0 ∧ w0≤16) := by
  rcases h0 with ⟨_,_,_,hw0,hk0,hz1,_,_,hf0,hs0⟩
  rcases h1 with ⟨_,_,_,hw1,hk1,_,_,_,hf1,_⟩
  rcases h2 with ⟨_,hz2,_,hw2,hk2,_,_,hc2,_,_⟩
  have hx1 := hf0 rfl
  have hx2 := hf1 rfl
  simp only [Bool.false_eq_true,↓reduceIte] at hx1 hx2 hs0 hc2
  change x1=(2+(2+(w0+k0)/10)/10)%10+2 at hx1
  change z1=(2+(w0+k0)/10)%10+w0%10 at hs0
  change x2=(x1+(z1+(w1+k1)/10)/10)%10+x1%10 at hx2
  change 16=(8+(x2+(z2+(w2+k2)/10)/10)/10)%10+x2%10 at hc2
  have ha1 : (w1+k1)/10≤1 := by omega
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (z2+(w2+k2)/10)/10≤1 := by omega
  exact root_two_opening_arithmetic w0 k0 z1 x1 ((w1+k1)/10) x2
    ((z2+(w2+k2)/10)/10) hw0 hk0 hz1 ha1 hb2 hx1 hs0 hx2 hc2

/-- A joint original-cap consequence: under root penultimate two, the
actual third coefficient lies in [0,7] or [10,16].  Other root-pair
branches are not restricted by this statement. -/
theorem returning_left_rotation_zero_root_two_third
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 3≤(Q 0).length) (hz : tail1 (Q 0)=2) :
    tail2 (Q 0)≤7 ∨ (10≤tail2 (Q 0) ∧ tail2 (Q 0)≤16) := by
  have hd := returning_left_root_domain ⟨0,by decide⟩ Q h hw
  have hx0 : tail0 (Q 0)=2 := hd.1
  have h0 := returning_left_two_tail 0 Q h hw 0 (by decide)
  have h1 := returning_left_two_tail 0 Q h hw 1 (by decide)
  have h2 := returning_left_two_tail 0 Q h hw 2 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 0)) (tail0 (Q 0)) (tail2 (Q 0))
    (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at h0
  change TwoTailStep false false 4 (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at h1
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at h2
  rw [hz,hx0] at h0
  exact root_two_third_of_opening_edges
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) h0 h1 h2

/-- The complete original row checker supplies the same conditional
restriction; no weakened acceptance predicate is introduced. -/
theorem checked_left_rotation_zero_root_two_third
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 3≤(rowFn rows 0).length) (hz : tail1 (rowFn rows 0)=2) :
    tail2 (rowFn rows 0)≤7 ∨
      (10≤tail2 (rowFn rows 0) ∧ tail2 (rowFn rows 0)≤16) := by
  exact returning_left_rotation_zero_root_two_third (rowFn rows)
    (returning_left_of_checked 0 rows h) hw hz

#print axioms root_two_opening_arithmetic
#print axioms root_two_third_of_opening_edges
#print axioms returning_left_rotation_zero_root_two_third
#print axioms checked_left_rotation_zero_root_two_third
end N76UniformLeftRootThird
