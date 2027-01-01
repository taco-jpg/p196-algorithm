import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixArithmetic

/-! Two incompatible ports belong to the same actual phase-six source
and phase-seven target. The actual phase-ten high carry is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningThirdInternal OpeningSixthInternal
open RootEightPhaseSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase6_nine_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length) (P : List Nat) (z : Nat)
    (hz : z≤8) (hrow : Q 6=P++[9,z,2]) :
    exitCarry P 0=1 ∧
    exitCarry (prefix3 (Q 7)++[tail2 (Q 7)]) 0=1 ∧
    Q 7=(prefix3 (Q 7)++[tail2 (Q 7)])++[z+10,z+2] := by
  let k6 := exitCarry P 0
  let w7 := tail2 (Q 7)
  let z7 := tail1 (Q 7)
  let x7 := tail0 (Q 7)
  let k7 := exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn
  let a7 := (w7+k7)/10
  let w8 := tail2 (Q 8)
  let z8 := tail1 (Q 8)
  let x8 := tail0 (Q 8)
  let k8 := exitCarry (prefix3 (Q 8)) (tableFrame 8).lowIn
  let z9 := tail1 (Q 9)
  let x9 := tail0 (Q 9)
  let a9 := (tail2 (Q 9)+
    exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn)/10
  let z10 := tail1 (Q 10)
  let x10 := tail0 (Q 10)
  let a10 := (tail2 (Q 10)+
    exitCarry (prefix3 (Q 10)) (tableFrame 10).lowIn)/10
  let x11 := tail0 (Q 11)
  have hw3 : 3≤(Q 0).length := by omega
  have hQ7 : 5≤(Q 7).length := by
    rw [returning_left_constant_width 0 Q h 7 (by decide)]
    exact hwidth
  have ht6 : prefix3 (Q 6)=P ∧ tail2 (Q 6)=9 ∧
      tail1 (Q 6)=z ∧ tail0 (Q 6)=2 := by
    rw [hrow]
    exact opening_append_tails P 9 z 2
  have hp6 := returning_left_two_tail 0 Q h hw3 6 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 6)) (tail0 (Q 6))
    (tail2 (Q 6)) (exitCarry (prefix3 (Q 6)) 0) z7 x7 at hp6
  rw [ht6.1,ht6.2.1,ht6.2.2.1,ht6.2.2.2] at hp6
  dsimp only [TwoTailStep] at hp6
  rcases hp6 with ⟨_,_,_,_,hk6,_,_,_,hx7,hz7⟩
  have hx7' := hx7 rfl
  change x7=(2+(z+(9+k6)/10)/10)%10+z%10 at hx7'
  change z7=(z+(9+k6)/10)%10+(9+z/10)%10 at hz7
  have hz0 : z/10=0 := by omega
  rw [hz0] at hz7
  change z7=(z+(9+k6)/10)%10+9 at hz7
  have hcarry6 : (9+k6)/10=k6 := by omega
  have hz7form : z7=z+k6+9 := by omega
  have hx7form : x7=z+2 := by omega
  have ht7 := returning_three_tail 0 Q h hwidth 7 (by decide)
  change ThreeTailStep false true 4 (tail3 (Q 7)) w7 z7 x7
    (exitCarry (prefix4 (Q 7)) (tableFrame 7).lowIn)
    w8 z8 x8 at ht7
  dsimp only [ThreeTailStep] at ht7
  rw [←prefix3_exit (Q 7) (Nat.le_trans (by decide : 4≤5) hQ7)
    (tableFrame 7).lowIn] at ht7
  rcases ht7 with ⟨_,_,hw8B,hp7,hw8eq⟩
  change w8=(z7+a7)%10+(z7+x7/10)%10 at hw8eq
  dsimp only [TwoTailStep] at hp7
  rcases hp7 with ⟨_,hz7B,hx7B,hw7B,hk7,_,_,hx8,_,hz8⟩
  have ha7 : a7≤1 := by dsimp [a7]; omega
  have hb7 : (z7+a7)/10≤1 := by omega
  have he7 : (x7+(z7+a7)/10)/10≤1 := by omega
  change x8=(4+(x7+(z7+a7)/10)/10)%10+4 at hx8
  change z8=(x7+(z7+a7)/10)%10+x7%10 at hz8
  have hd8 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨8,by decide⟩ : Fin 228)
  change x8∈UniformCapLeftTailDomains.admissibleLast 0 8 at hd8
  have hD8 : UniformCapLeftTailDomains.admissibleLast 0 8=[8] := by decide +kernel
  rw [hD8] at hd8
  have hx88 : x8=8 := by simpa only [List.mem_singleton] using hd8
  have h7out : (x7+(z7+a7)/10)/10=0 := by omega
  have hx7high : x7/10=0 := by omega
  have hw8form : w8=(z7+a7)%10+z7%10 := by
    simpa only [hx7high,Nat.add_zero] using hw8eq
  have hp8 := returning_left_two_tail 0 Q h hw3 8 (by decide)
  change TwoTailStep true false 8 z8 x8 w8 k8 z9 x9 at hp8
  rw [hx88] at hp8
  dsimp only [TwoTailStep] at hp8
  rcases hp8 with ⟨_,_,_,_,hk8,_,_,_,hx9,hz9⟩
  have hx9' := hx9 rfl
  change x9=(8+(z8+(w8+k8)/10)/10)%10+z8%10 at hx9'
  change z9=(z8+(w8+k8)/10)%10+(w8+z8/10)%10 at hz9
  have hp9 := returning_left_two_tail 0 Q h hw3 9 (by decide)
  change TwoTailStep false false 16 z9 x9 (tail2 (Q 9))
    (exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn) z10 x10 at hp9
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,hw9B,hk9,_,_,_,hx10,hz10⟩
  have ha9 : a9≤1 := by dsimp [a9]; omega
  have hx10' := hx10 rfl
  change x10=(x9+(z9+a9)/10)%10+(x9+1)%10 at hx10'
  change z10=(z9+a9)%10+(z9+(x9+1)/10)%10 at hz10
  have hp10 := returning_left_two_tail 0 Q h hw3 10 (by decide)
  change TwoTailStep true false 14 z10 x10 (tail2 (Q 10))
    (exitCarry (prefix3 (Q 10)) (tableFrame 10).lowIn)
    (tail1 (Q 11)) x11 at hp10
  dsimp only [TwoTailStep] at hp10
  rcases hp10 with ⟨_,_,_,hw10B,hk10,_,_,_,hx11,_⟩
  have ha10 : a10≤1 := by dsimp [a10]; omega
  have hx11' := hx11 rfl
  change x11=(x10+(z10+a10)/10)%10+
    (z10+(x10+1)/10)%10 at hx11'
  have hd9 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  change x9∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd9
  have hD9 : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  rw [hD9] at hd9
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd9
  have hd10 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨10,by decide⟩ : Fin 228)
  change x10∈UniformCapLeftTailDomains.admissibleLast 0 10 at hd10
  have hD10 : UniformCapLeftTailDomains.admissibleLast 0 10=[5,14] := by decide +kernel
  rw [hD10] at hd10
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd10
  have hd11 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨11,by decide⟩ : Fin 228)
  change x11∈UniformCapLeftTailDomains.admissibleLast 0 11 at hd11
  have hD11 : UniformCapLeftTailDomains.admissibleLast 0 11=[10,15] := by decide +kernel
  rw [hD11] at hd11
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd11
  have hports := phase6_nine_ports z k6 a7 k8 a9 a10
    z7 x7 w8 z8 x9 z9 x10 z10 x11
    hz hk6 ha7 hk8 ha9 ha10 hz7form hx7form hw8form h7out
    hz8 hx9' hz9 hx10' hz10 hx11' hd9 hd10 hd11
  have htarget : exitCarry (prefix3 (Q 7)++[tail2 (Q 7)]) 0=1 := by
    have he := hports.2
    change (tail2 (Q 7)+exitCarry (prefix3 (Q 7)) 0)/10=1 at he
    simpa only [exit_append,exitCarry] using he
  have hsource := hports.1
  have hs := opening_split_three (Q 7) (Nat.le_trans (by decide : 3≤5) hQ7)
  change Q 7=prefix3 (Q 7)++[w7,z7,x7] at hs
  have hz7exact : z7=z+10 := by omega
  rw [hz7exact,hx7form] at hs
  refine ⟨hsource,htarget,?_⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs

#print axioms returning_phase6_nine_ports
end UniformCapLeftTailDynamics
