import P196.Boundaries.UniformCaps.UniformLeftTemporal.LapDomains

/-! A third-cell restriction at the actual middle lap of an original
rotation-zero returning LEFT cap.  The three opening edges are physical
76-to77-to78-to79 edges.  The root-pair theorem retains the complete return
cycle, and no equality between the three lap-root words is assumed. -/
namespace N76UniformLeftRootThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal N76UniformLeftTailDomains N76UniformLeftTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem middle_opening_arithmetic
    (z w k z1 x1 a1 x2 b2 : Nat)
    (hz : z=5 ∨ z=14) (hw : w≤18) (hk : k≤1)
    (hz1 : z1≤18) (ha1 : a1≤1) (hb2 : b2≤1)
    (hx1 : x1=(14+(z+(w+k)/10)/10)%10+(z+1)%10)
    (hz1eq : z1=(z+(w+k)/10)%10+(w+(z+1)/10)%10)
    (hx2 : x2=(x1+(z1+a1)/10)%10+(x1+1)%10)
    (hc2 : 4=(2+(x2+b2)/10)%10+x2%10) :
    (4≤w ∧ w≤9) ∨ (13≤w ∧ w≤18) := by
  have ha0 : (w+k)/10≤1 := by omega
  have hx1ten : x1=10 := by
    rcases hz with rfl | rfl
    · have hb : (5+(w+k)/10)/10=0 := by omega
      simpa only [hb] using hx1
    · have hb : (14+(w+k)/10)/10=1 := by omega
      simpa only [hb] using hx1
  have hb1 : (z1+a1)/10≤1 := by omega
  have hx2eq : x2=1+(z1+a1)/10 := by omega
  have hx2bounds : 1≤x2 ∧ x2≤2 := by omega
  have hq2 : (x2+b2)/10=0 := by omega
  have hx2two : x2=2 := by omega
  have hb1one : (z1+a1)/10=1 := by omega
  have hz1large : 9≤z1 := by omega
  rcases hz with rfl | rfl <;> omega

/-- The source's third cell is restricted by three shared opening edges
at scalar rotation four.  Carries remain actual when the adapter below
instantiates this relation. -/
theorem middle_third_of_opening_edges
    (z0 w0 k0 z1 x1 w1 k1 z2 x2 w2 k2 z3 x3 : Nat)
    (hz0 : z0=5 ∨ z0=14)
    (h0 : TwoTailStep true false 14 z0 14 w0 k0 z1 x1)
    (h1 : TwoTailStep false false 10 z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false 2 z2 x2 w2 k2 z3 x3) :
    (4≤w0 ∧ w0≤9) ∨ (13≤w0 ∧ w0≤18) := by
  rcases h0 with ⟨_,_,_,hw0,hk0,hz1,_,_,hf0,hs0⟩
  rcases h1 with ⟨_,_,_,hw1,hk1,_,_,_,hf1,_⟩
  rcases h2 with ⟨_,hz2,_,hw2,hk2,_,_,hc2,_,_⟩
  have hx1 := hf0 rfl
  have hx2 := hf1 rfl
  simp only [Bool.false_eq_true,↓reduceIte] at hx1 hx2 hs0 hc2
  change x1=(14+(z0+(w0+k0)/10)/10)%10+(z0+1)%10 at hx1
  change z1=(z0+(w0+k0)/10)%10+(w0+(z0+1)/10)%10 at hs0
  change x2=(x1+(z1+(w1+k1)/10)/10)%10+(x1+1)%10 at hx2
  change 4=(2+(x2+(z2+(w2+k2)/10)/10)/10)%10+x2%10 at hc2
  have ha1 : (w1+k1)/10≤1 := by omega
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (z2+(w2+k2)/10)/10≤1 := by omega
  exact middle_opening_arithmetic z0 w0 k0 z1 x1 ((w1+k1)/10) x2
    ((z2+(w2+k2)/10)/10) hz0 hw0 hk0 hz1 ha1 hb2 hx1 hs0 hx2 hc2

/-- At the independent phase76 lap root of an original rotation-zero
returning LEFT cap, the third-from-last coefficient lies in [4,9] or
[13,18].  Width at least three is the only extra structural hypothesis. -/
theorem returning_left_rotation_zero_middle_third
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 3≤(Q 0).length) :
    (4≤tail2 (Q 76) ∧ tail2 (Q 76)≤9) ∨
      (13≤tail2 (Q 76) ∧ tail2 (Q 76)≤18) := by
  have hd := returning_left_lap_root_domain 0 Q h hw ⟨1,by decide⟩
  change RootDomain 4 (tail1 (Q 76)) (tail0 (Q 76)) at hd
  have hx0 : tail0 (Q 76)=14 := hd.1
  have hz0 : tail1 (Q 76)=5 ∨ tail1 (Q 76)=14 := by
    simpa [rootColumns] using hd.2
  have h0 := returning_left_two_tail 0 Q h hw 76 (by decide)
  have h1 := returning_left_two_tail 0 Q h hw 77 (by decide)
  have h2 := returning_left_two_tail 0 Q h hw 78 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 76)) (tail0 (Q 76)) (tail2 (Q 76))
    (exitCarry (prefix3 (Q 76)) (tableFrame 0).lowIn)
    (tail1 (Q 77)) (tail0 (Q 77)) at h0
  change TwoTailStep false false 10 (tail1 (Q 77)) (tail0 (Q 77)) (tail2 (Q 77))
    (exitCarry (prefix3 (Q 77)) (tableFrame 1).lowIn)
    (tail1 (Q 78)) (tail0 (Q 78)) at h1
  change TwoTailStep true false 2 (tail1 (Q 78)) (tail0 (Q 78)) (tail2 (Q 78))
    (exitCarry (prefix3 (Q 78)) (tableFrame 2).lowIn)
    (tail1 (Q 79)) (tail0 (Q 79)) at h2
  rw [hx0] at h0
  exact middle_third_of_opening_edges
    (tail1 (Q 76)) (tail2 (Q 76)) (exitCarry (prefix3 (Q 76)) (tableFrame 0).lowIn)
    (tail1 (Q 77)) (tail0 (Q 77)) (tail2 (Q 77))
    (exitCarry (prefix3 (Q 77)) (tableFrame 1).lowIn)
    (tail1 (Q 78)) (tail0 (Q 78)) (tail2 (Q 78))
    (exitCarry (prefix3 (Q 78)) (tableFrame 2).lowIn)
    (tail1 (Q 79)) (tail0 (Q 79)) hz0 h0 h1 h2

/-- The original complete checker supplies the returning-cap premise. -/
theorem checked_left_rotation_zero_middle_third
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 3≤(rowFn rows 0).length) :
    (4≤tail2 (rowFn rows 76) ∧ tail2 (rowFn rows 76)≤9) ∨
      (13≤tail2 (rowFn rows 76) ∧ tail2 (rowFn rows 76)≤18) := by
  exact returning_left_rotation_zero_middle_third (rowFn rows)
    (returning_left_of_checked 0 rows h) hw

#print axioms middle_opening_arithmetic
#print axioms middle_third_of_opening_edges
#print axioms returning_left_rotation_zero_middle_third
#print axioms checked_left_rotation_zero_middle_third
end N76UniformLeftRootThird
