import P196.Boundaries.UniformCaps.UniformLeftTemporal.PhysicalDomains

/-! A necessary third-from-last root restriction for
the original rotation-one returning LEFT cap. It combines the existing
root pair classification with three actual opening edges. No cap row,
prefix exit, or target coefficient is replaced by freely chosen data.
The imported root classification retains the genuine 227-to-0 edge. -/
namespace N76UniformLeftRootThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal N76UniformLeftTailDomains N76UniformLeftTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem opening_arithmetic
    (z w k z1 x1 a1 x2 b2 : Nat)
    (hz : z=4 ∨ z=13) (hw : w≤18) (hk : k≤1)
    (hz1 : z1≤18) (ha1 : a1≤1) (hb2 : b2≤1)
    (hx1 : x1=(4+(z+(w+k)/10)/10)%10+z%10)
    (hz1eq : z1=(z+(w+k)/10)%10+(w+z/10)%10)
    (hx2 : x2=(x1+(z1+a1)/10)%10+x1%10)
    (hc2 : 14=(16+(x2+b2)/10)%10+(x2+1)%10) :
    w≤5 ∨ (9≤w ∧ w≤14) := by
  have ha0 : (w+k)/10≤1 := by omega
  have hx1eight : x1=8 := by
    rcases hz with rfl | rfl
    · have hb : (4+(w+k)/10)/10=0 := by omega
      simpa only [hb] using hx1
    · have hb : (13+(w+k)/10)/10=1 := by omega
      simpa only [hb] using hx1
  have hb1 : (z1+a1)/10≤1 := by omega
  have hx2eq : x2=16+(z1+a1)/10 := by omega
  have hx2bounds : 16≤x2 ∧ x2≤17 := by omega
  have hq2 : (x2+b2)/10=1 := by omega
  have hx2sixteen : x2=16 := by omega
  have hb1zero : (z1+a1)/10=0 := by omega
  have hz1small : z1≤9 := by omega
  rcases hz with rfl | rfl <;> omega

/-- The same actual target pair from edge zero is used by edge one.
Only the existing two-tail equations are consumed; all input carries
remain the actual ones when this lemma is applied below. -/
theorem root_third_of_opening_edges
    (z0 w0 k0 z1 x1 w1 k1 z2 x2 w2 k2 z3 x3 : Nat)
    (hz0 : z0=4 ∨ z0=13)
    (h0 : TwoTailStep true false 4 z0 4 w0 k0 z1 x1)
    (h1 : TwoTailStep false false 8 z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false 16 z2 x2 w2 k2 z3 x3) :
    w0≤5 ∨ (9≤w0 ∧ w0≤14) := by
  rcases h0 with ⟨_,_,_,hw0,hk0,hz1,_,_,hf0,hs0⟩
  rcases h1 with ⟨_,_,_,hw1,hk1,_,_,_,hf1,_⟩
  rcases h2 with ⟨_,hz2,_,hw2,hk2,_,_,hc2,_,_⟩
  have hx1 := hf0 rfl
  have hx2 := hf1 rfl
  simp only [Bool.false_eq_true,↓reduceIte] at hx1 hx2 hs0 hc2
  change x1=(4+(z0+(w0+k0)/10)/10)%10+z0%10 at hx1
  change z1=(z0+(w0+k0)/10)%10+(w0+z0/10)%10 at hs0
  change x2=(x1+(z1+(w1+k1)/10)/10)%10+x1%10 at hx2
  change 14=(16+(x2+(z2+(w2+k2)/10)/10)/10)%10+(x2+1)%10 at hc2
  have ha1 : (w1+k1)/10≤1 := by omega
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (z2+(w2+k2)/10)/10≤1 := by omega
  exact opening_arithmetic z0 w0 k0 z1 x1 ((w1+k1)/10) x2
    ((z2+(w2+k2)/10)/10) hz0 hw0 hk0 hz1 ha1 hb2 hx1 hs0 hx2 hc2

/-- Every original returning rotation-one LEFT cap of width at least three
has a root third coefficient in [0,5] or [9,14]. In particular this applies
to LEFT17 without any chosen root suffix or extra prefix-carry premise. -/
theorem returning_left_rotation_one_root_third
    (Q : Nat → List Nat) (h : ReturningLeftCap 1 Q)
    (hw : 3≤(Q 0).length) :
    tail2 (Q 0)≤5 ∨ (9≤tail2 (Q 0) ∧ tail2 (Q 0)≤14) := by
  have hd := returning_left_root_domain ⟨1,by decide⟩ Q h hw
  have hx0 : tail0 (Q 0)=4 := hd.1
  have hz0 : tail1 (Q 0)=4 ∨ tail1 (Q 0)=13 := by
    simpa [rootColumns] using hd.2
  have h0 := returning_left_two_tail 1 Q h hw 0 (by decide)
  have h1 := returning_left_two_tail 1 Q h hw 1 (by decide)
  have h2 := returning_left_two_tail 1 Q h hw 2 (by decide)
  change TwoTailStep true false 4 (tail1 (Q 0)) (tail0 (Q 0)) (tail2 (Q 0))
    (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at h0
  change TwoTailStep false false 8 (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at h1
  change TwoTailStep true false 16 (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at h2
  rw [hx0] at h0
  exact root_third_of_opening_edges
    (tail1 (Q 0)) (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) hz0 h0 h1 h2

/-- The complete canonical checker supplies the original returning-cap
premise. This adds no weakened acceptance predicate. -/
theorem checked_left_rotation_one_root_third
    (rows : List (List Nat)) (h : leftRowsB 1 rows=true)
    (hw : 3≤(rowFn rows 0).length) :
    tail2 (rowFn rows 0)≤5 ∨
      (9≤tail2 (rowFn rows 0) ∧ tail2 (rowFn rows 0)≤14) := by
  exact returning_left_rotation_one_root_third (rowFn rows)
    (returning_left_of_checked 1 rows h) hw

#print axioms opening_arithmetic
#print axioms root_third_of_opening_edges
#print axioms returning_left_rotation_one_root_third
#print axioms checked_left_rotation_one_root_third
end N76UniformLeftRootThird
