import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.DomainCertificate
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveArithmetic

/-! The actual phase-four pair determines later outlets in the same return.
This module retains the existing generic proof without the root-eight seed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal OpeningSixthInternal RootEightPhaseFiveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The phase-five third outlet is forced by the same actual rows.
The phase-seven carry in the tuple is computed from its own two
preceding coefficients and actual prefix3 exit. -/
theorem returning_phase4_fourteen_phase5
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 3≤(Q 0).length)
    (hz4 : tail1 (Q 4)=14) (hx4 : tail0 (Q 4)=14) :
    (tail2 (Q 5)+exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)/10=1 ∧
    PhaseFiveTuple (tail1 (Q 5)) (tail1 (Q 6)) (tail0 (Q 7))
      ((tail1 (Q 7)+(tail2 (Q 7)+
        exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn)/10)/10) := by
  let w4 := tail2 (Q 4)
  let k4 := exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn
  let z5 := tail1 (Q 5)
  let x5 := tail0 (Q 5)
  let w5 := tail2 (Q 5)
  let k5 := exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn
  let a5 := (w5+k5)/10
  let z6 := tail1 (Q 6)
  let x6 := tail0 (Q 6)
  let w6 := tail2 (Q 6)
  let k6 := exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn
  let a6 := (w6+k6)/10
  let z7 := tail1 (Q 7)
  let x7 := tail0 (Q 7)
  let w7 := tail2 (Q 7)
  let k7 := exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn
  let a7 := (w7+k7)/10
  let b7 := (z7+a7)/10
  let z8 := tail1 (Q 8)
  let x8 := tail0 (Q 8)
  let w8 := tail2 (Q 8)
  let k8 := exitCarry (prefix3 (Q 8)) (tableFrame 8).lowIn
  let a8 := (w8+k8)/10
  let z9 := tail1 (Q 9)
  let x9 := tail0 (Q 9)
  have hp4 := returning_left_two_tail 0 Q h hwidth 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4))
    w4 k4 z5 x5 at hp4
  rw [hz4,hx4] at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,hw4,hk4,_,_,_,hx5,hz5⟩
  have ha4 : (w4+k4)/10≤1 := by omega
  have hx5' := hx5 rfl
  change x5=(14+(14+(w4+k4)/10)/10)%10+5 at hx5'
  change z5=(14+(w4+k4)/10)%10+(w4+1)%10 at hz5
  have hq4 : (14+(w4+k4)/10)/10=1 := by omega
  have hx510 : x5=10 := by
    rw [hq4] at hx5'
    exact hx5'
  have hz5le : z5≤14 := by
    have hleft : (14+(w4+k4)/10)%10≤5 := by omega
    have hright : (w4+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    rw [hz5]
    exact Nat.add_le_add hleft hright
  have hp5 := returning_left_two_tail 0 Q h hwidth 5 (by decide)
  change TwoTailStep false false 10 z5 x5 w5 k5 z6 x6 at hp5
  rw [hx510] at hp5
  dsimp only [TwoTailStep] at hp5
  rcases hp5 with ⟨_,hz5B,_,hw5,hk5,_,_,_,hx6,hz6⟩
  have ha5 : a5≤1 := by dsimp [a5]; omega
  have hb5 : (z5+a5)/10≤1 := by omega
  have hx6' := hx6 rfl
  change x6=(10+(z5+a5)/10)%10+1 at hx6'
  change z6=(z5+a5)%10+(z5+1)%10 at hz6
  have hd6 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨6,by decide⟩ : Fin 228)
  change x6∈UniformCapLeftTailDomains.admissibleLast 0 6 at hd6
  have hD6 : UniformCapLeftTailDomains.admissibleLast 0 6=[2,11] := by decide +kernel
  rw [hD6] at hd6
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd6
  have hx62 : x6=2 := by omega
  have h5out : (z5+a5)/10=1 := by omega
  have hp6 := returning_left_two_tail 0 Q h hwidth 6 (by decide)
  change TwoTailStep true false 2 z6 x6 w6 k6 z7 x7 at hp6
  rw [hx62] at hp6
  dsimp only [TwoTailStep] at hp6
  rcases hp6 with ⟨_,_,_,hw6,hk6,_,_,_,hx7,_⟩
  have ha6 : a6≤1 := by dsimp [a6]; omega
  have hx7' := hx7 rfl
  change x7=(2+(z6+a6)/10)%10+z6%10 at hx7'
  have hp7 := returning_left_two_tail 0 Q h hwidth 7 (by decide)
  change TwoTailStep false true 4 z7 x7 w7 k7 z8 x8 at hp7
  dsimp only [TwoTailStep] at hp7
  rcases hp7 with ⟨_,hz7B,hx7B,hw7,hk7,_,_,hx8,_,hz8⟩
  have ha7 : a7≤1 := by dsimp [a7]; omega
  have hb7 : b7≤1 := by dsimp [b7]; omega
  have he7 : (x7+b7)/10≤1 := by omega
  change x8=(4+(x7+b7)/10)%10+4 at hx8
  change z8=(x7+b7)%10+x7%10 at hz8
  have hd8 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨8,by decide⟩ : Fin 228)
  change x8∈UniformCapLeftTailDomains.admissibleLast 0 8 at hd8
  have hD8 : UniformCapLeftTailDomains.admissibleLast 0 8=[8] := by decide +kernel
  rw [hD8] at hd8
  have hx88 : x8=8 := by simpa only [List.mem_singleton] using hd8
  have h7out : (x7+b7)/10=0 := by omega
  have hp8 := returning_left_two_tail 0 Q h hwidth 8 (by decide)
  change TwoTailStep true false 8 z8 x8 w8 k8 z9 x9 at hp8
  rw [hx88] at hp8
  dsimp only [TwoTailStep] at hp8
  rcases hp8 with ⟨_,_,_,hw8,hk8,_,_,_,hx9,_⟩
  have ha8 : a8≤1 := by dsimp [a8]; omega
  have hx9' := hx9 rfl
  change x9=(8+(z8+a8)/10)%10+z8%10 at hx9'
  have hd9 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  change x9∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd9
  have hD9 : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  rw [hD9] at hd9
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd9
  change a5=1 ∧ PhaseFiveTuple z5 z6 x7 b7
  exact phase5_outlet_and_tuple z5 a5 a6 b7 a8 z6 x7 z8 x9
    hz5le ha5 ha6 hb7 ha8 h5out hz6 hx7' h7out hz8 hx9' hd9

#print axioms returning_phase4_fourteen_phase5
end UniformCapLeftTailDynamics
