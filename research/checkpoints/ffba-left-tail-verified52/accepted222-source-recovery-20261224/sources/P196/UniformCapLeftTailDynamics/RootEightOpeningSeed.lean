import P196.UniformCapLeftTailDynamics.RootEightSmallWidths
import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! The root-eight opening fixes the actual phase-one inward carry.
The retained rows are the original Q1 through Q5; the phase-five
domain is reused from its already checked full-return certificate. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem seed_phase4_last_arithmetic (k a z b x : Nat)
    (hk : k≤1) (ha : a≤1) (hb : b≤1)
    (hz : z=13+2*k+a)
    (hx : x=(14+(z+b)/10)%10+(z+1)%10) :
    x=9+2*k+a := by
  have hzlo : 13≤z := by omega
  have hzhi : z≤16 := by omega
  have hcarry : (z+b)/10=1 := by omega
  rw [hcarry] at hx
  change x=5+(z+1)%10 at hx
  omega

/-- The real Q1 prefix3 exit is zero. The forced downstream cells and
the real Q3 third-cell outlet are retained for the inward argument. -/
theorem returning_left_root_eight_opening_seed
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn=0 ∧
    tail2 (Q 2)=17 ∧ tail1 (Q 2)=8 ∧ tail0 (Q 2)=17 ∧
    tail1 (Q 3)=16 ∧ tail0 (Q 3)=16 ∧
    (tail2 (Q 3)+exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)/10=1 ∧
    tail1 (Q 4)=14 ∧ tail0 (Q 4)=14 ∧ tail0 (Q 5)=10 := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨_,R,_,_,h1⟩ := hshape.2
  have ht1 := opening_append_tails R 8 14 8
  have hw1v : tail2 (Q 1)=8 := by rw [h1]; exact ht1.2.1
  have hz1v : tail1 (Q 1)=14 := by rw [h1]; exact ht1.2.2.1
  have hx1v : tail0 (Q 1)=8 := by rw [h1]; exact ht1.2.2.2
  let k1 := exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn
  let w2 := tail2 (Q 2)
  let z2 := tail1 (Q 2)
  let x2 := tail0 (Q 2)
  let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
  let w3 := tail2 (Q 3)
  let z3 := tail1 (Q 3)
  let x3 := tail0 (Q 3)
  let k3 := exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn
  let a3 := (w3+k3)/10
  let z4 := tail1 (Q 4)
  let x4 := tail0 (Q 4)
  let x5 := tail0 (Q 5)
  have hQ1width : 4≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    omega
  have hthree1 := returning_three_tail 0 Q h hwidth 1 (by decide)
  change ThreeTailStep false false 4
    (tail3 (Q 1)) (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn) w2 z2 x2 at hthree1
  rw [hw1v,hz1v,hx1v] at hthree1
  dsimp only [ThreeTailStep] at hthree1
  rw [←prefix3_exit (Q 1) hQ1width (tableFrame 1).lowIn] at hthree1
  rcases hthree1 with ⟨_,_,_,hp1,hw2eq⟩
  dsimp only [TwoTailStep] at hp1
  rcases hp1 with ⟨_,_,_,_,hk1,_,_,_,hx2eq,hz2eq⟩
  change w2=(8+k1)%10+9 at hw2eq
  have ha1 : (8+k1)/10=0 := by omega
  have hx2eq' := hx2eq rfl
  change x2=(8+(14+(8+k1)/10)/10)%10+8 at hx2eq'
  change z2=(14+(8+k1)/10)%10+4 at hz2eq
  have hw2form : w2=17+k1 := by omega
  have hx2v : x2=17 := by omega
  have hz2v : z2=8 := by omega
  have hp2 := returning_left_two_tail 0 Q h (by omega) 2 (by decide)
  change TwoTailStep true false 8 z2 x2 w2 k2 z3 x3 at hp2
  rw [hz2v,hx2v] at hp2
  dsimp only [TwoTailStep] at hp2
  rcases hp2 with ⟨_,_,_,_,hk2,_,_,_,hx3eq,hz3eq⟩
  have ha2 : (w2+k2)/10=1 := by omega
  have hx3eq' := hx3eq rfl
  change x3=(17+(8+(w2+k2)/10)/10)%10+9 at hx3eq'
  change z3=(8+(w2+k2)/10)%10+w2%10 at hz3eq
  have hx3v : x3=16 := by omega
  have hz3form : z3=16+k1 := by omega
  have hp3 := returning_left_two_tail 0 Q h (by omega) 3 (by decide)
  change TwoTailStep false false 16 z3 x3 w3 k3 z4 x4 at hp3
  rw [hx3v] at hp3
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,_,_,hw3,hk3,_,_,_,hx4eq,hz4eq⟩
  have ha3 : a3≤1 := by dsimp [a3]; omega
  have hb3 : (z3+a3)/10=1 := by omega
  have hx4eq' := hx4eq rfl
  change x4=(16+(z3+a3)/10)%10+7 at hx4eq'
  change z4=(z3+a3)%10+(z3+1)%10 at hz4eq
  have hx4v : x4=14 := by omega
  have hz4form : z4=13+2*k1+a3 := by omega
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 z4 x4 (tail2 (Q 4))
    (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) x5 at hp4
  rw [hx4v] at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,hw4,hk4,_,_,_,hx5eq,_⟩
  have ha4 : (tail2 (Q 4)+
      exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)/10≤1 := by omega
  have hx5eq' := hx5eq rfl
  change x5=(14+(z4+(tail2 (Q 4)+
    exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)/10)/10)%10+
    (z4+1)%10 at hx5eq'
  have hx5form : x5=9+2*k1+a3 :=
    seed_phase4_last_arithmetic k1 a3 z4
      ((tail2 (Q 4)+exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)/10)
      x5 hk1 ha3 ha4 hz4form hx5eq'
  have hD := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨5,by decide⟩ : Fin 228)
  change x5∈UniformCapLeftTailDomains.admissibleLast 0 5 at hD
  have hDv : UniformCapLeftTailDomains.admissibleLast 0 5=[10,15] := by
    decide +kernel
  rw [hDv] at hD
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD
  have hk10 : k1=0 := by omega
  have ha31 : a3=1 := by omega
  exact ⟨hk10,by omega,hz2v,hx2v,by omega,hx3v,ha31,by omega,hx4v,by omega⟩

#print axioms returning_left_root_eight_opening_seed
end UniformCapLeftTailDynamics
