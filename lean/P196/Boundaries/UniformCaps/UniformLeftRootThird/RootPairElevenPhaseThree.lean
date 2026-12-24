import P196.Boundaries.UniformCaps.UniformLeftTemporal.PhysicalDomains
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! Necessary third-coefficient domain in the actual root last-pair (11,2)
branch. Reuse the checked phase-three last domain and all three physical
opening edges with their actual prefix carries. No survivor is asserted
realizable, and no equality of independently indexed lap roots is used. -/
namespace N76UniformLeftRootThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal N76UniformLeftTailDomains N76UniformLeftTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem root_eleven_phase_three_arithmetic
    (w k p a z b x : Nat)
    (hw : w≤18)
    (hk : k≤1) (ha : a≤1) (hb : b≤1)
    (hp : p=1+(w+k)/10+(w+1)%10)
    (hcarry : (p+a)/10=0)
    (hz : z=(p+a)%10+p%10)
    (hx : x=8+(z+b)/10+z%10)
    (hdom : x=12 ∨ x=16) :
    w=0 ∨ w=2 ∨ w=4 ∨ w=6 ∨ w=9 ∨ w=11 ∨ w=13 ∨ w=15 := by
  have hp9 : p≤9 := by omega
  have hzlin : z=2*p+a := by omega
  have hz18 : z≤18 := by omega
  have hq : (z+b)/10≤1 := by omega
  have hzdom : z=4 ∨ z=8 ∨ z=13 ∨ z=17 := by
    by_cases hz8 : z≤8
    · have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
      have hd : (z+b)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hd,hm] at hx
      rcases hdom with h12 | h16 <;> omega
    · by_cases hz9 : z=9
      · subst z
        rcases hdom with h12 | h16 <;> omega
      · have hz10 : 10≤z := by omega
        have hd : (z+b)/10=1 := by omega
        have hqz : z/10=1 := by omega
        have hm : z%10=z-10 := by omega
        rw [hd,hm] at hx
        rcases hdom with h12 | h16 <;> omega
  have hpdom : (p=2 ∧ a=0) ∨ (p=4 ∧ a=0) ∨
      (p=6 ∧ a=1) ∨ (p=8 ∧ a=1) := by omega
  by_cases hsmall : w≤8
  · have hd : (w+k)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hp
    rcases hpdom with ⟨hp2,_⟩ | ⟨hp4,_⟩ | ⟨hp6,_⟩ | ⟨hp8,_⟩ <;> omega
  · by_cases hnine : w=9
    · subst w
      decide
    · have hw10 : 10≤w := by omega
      have hd : (w+k)/10=1 := by omega
      have hqw : (w+1)/10=1 := by omega
      have hm : (w+1)%10=w-9 := by omega
      rw [hd,hm] at hp
      rcases hpdom with ⟨hp2,_⟩ | ⟨hp4,_⟩ | ⟨hp6,_⟩ | ⟨hp8,_⟩ <;> omega

/-- The already checked last-cell domain at actual phase three refines
the root's third coefficient in the last-pair (11,2) branch. -/
theorem root_eleven_third_of_phase_three_domain
    (w0 k0 z1 x1 w1 k1 z2 x2 w2 k2 z3 x3 : Nat)
    (h0 : TwoTailStep true false 2 11 2 w0 k0 z1 x1)
    (h1 : TwoTailStep false false 4 z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false 8 z2 x2 w2 k2 z3 x3)
    (hdom : x3=12 ∨ x3=16) :
    w0∈([0,2,4,6,9,11,13,15] : List Nat) := by
  rcases h0 with ⟨_,_,_,hw0,hk0,hz1,_,_,hf0,hs0⟩
  rcases h1 with ⟨_,_,_,hw1,hk1,hz2,_,_,hf1,hs1⟩
  rcases h2 with ⟨_,_,_,hw2,hk2,_,_,hc2,hf2,_⟩
  have hx1 := hf0 rfl
  have hx2 := hf1 rfl
  have hx3 := hf2 rfl
  simp only [Bool.false_eq_true,↓reduceIte] at hx1 hx2 hx3 hs0 hs1 hc2
  change x1=(2+(11+(w0+k0)/10)/10)%10+1 at hx1
  change z1=(11+(w0+k0)/10)%10+(w0+1)%10 at hs0
  change x2=(x1+(z1+(w1+k1)/10)/10)%10+x1%10 at hx2
  change 16=(8+(x2+(z2+(w2+k2)/10)/10)/10)%10+x2%10 at hc2
  have ha0 : (w0+k0)/10≤1 := by omega
  have hb0 : (11+(w0+k0)/10)/10=1 := by omega
  have hx1four : x1=4 := by simpa only [hb0] using hx1
  have ha1 : (w1+k1)/10≤1 := by omega
  have hb1 : (z1+(w1+k1)/10)/10≤1 := by omega
  have ha2 : (w2+k2)/10≤1 := by omega
  have hb2 : (z2+(w2+k2)/10)/10≤1 := by omega
  have hx2eq : x2=8+(z1+(w1+k1)/10)/10 := by omega
  have hx2bounds : 8≤x2 ∧ x2≤9 := by omega
  have he2 : (x2+(z2+(w2+k2)/10)/10)/10≤1 := by omega
  have hx2eight : x2=8 := by omega
  have hb1zero : (z1+(w1+k1)/10)/10=0 := by omega
  have hz1eq : z1=1+(w0+k0)/10+(w0+1)%10 := by omega
  rw [hx1four] at hs1
  change z2=(z1+(w1+k1)/10)%10+z1%10 at hs1
  rw [hx2eight] at hx3
  change x3=(8+(z2+(w2+k2)/10)/10)%10+z2%10 at hx3
  have hx3eq : x3=8+(z2+(w2+k2)/10)/10+z2%10 := by omega
  have hr := root_eleven_phase_three_arithmetic
    w0 k0 z1 ((w1+k1)/10) z2 ((w2+k2)/10) x3
    hw0 hk0 ha1 ha2 hz1eq hb1zero hs1 hx3eq hdom
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hr

/-- Necessary eight-value domain for the third coefficient of an actual
rotation-zero returning cap whose root penultimate coefficient is eleven. -/
theorem returning_left_rotation_zero_root_eleven_third_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 3≤(Q 0).length) (hz : tail1 (Q 0)=11) :
    tail2 (Q 0)∈([0,2,4,6,9,11,13,15] : List Nat) := by
  have hd := returning_left_root_domain ⟨0,by decide⟩ Q h hw
  have hx0 : tail0 (Q 0)=2 := hd.1
  have hd3 := UniformCapLeftTailDomains.returning_left_domain
    ⟨0,by decide⟩ Q h ⟨3,by decide⟩
  have hdata : UniformCapLeftTailDomains.admissibleLast 0 3=[12,16] := by
    decide +kernel
  change (Q 3).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 3 at hd3
  rw [hdata] at hd3
  have hx3 : tail0 (Q 3)=12 ∨ tail0 (Q 3)=16 := by
    simpa only [tail0,List.mem_cons,List.mem_nil_iff,or_false] using hd3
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
  exact root_eleven_third_of_phase_three_domain
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) h0 h1 h2 hx3

/-- The complete original row checker supplies the same conditional
restriction; no weakened acceptance predicate is introduced. -/
theorem checked_left_rotation_zero_root_eleven_third_domain
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 3≤(rowFn rows 0).length) (hz : tail1 (rowFn rows 0)=11) :
    tail2 (rowFn rows 0)∈([0,2,4,6,9,11,13,15] : List Nat) := by
  exact returning_left_rotation_zero_root_eleven_third_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) hw hz

#print axioms root_eleven_phase_three_arithmetic
#print axioms root_eleven_third_of_phase_three_domain
#print axioms returning_left_rotation_zero_root_eleven_third_domain
#print axioms checked_left_rotation_zero_root_eleven_third_domain
end N76UniformLeftRootThird
