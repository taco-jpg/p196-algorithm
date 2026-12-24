import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningSixthLateArithmetic
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! The actual phase4 suffix[18,9,9,5] cannot survive through phase10.
The moving phase7 third and second outputs share their actual inlet. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem returning_phase4_eighteen_nine_rejected (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 5≤(Q 0).length)
    (hv4 : tail3 (Q 4)=18) (hw4 : tail2 (Q 4)=9)
    (hz4 : tail1 (Q 4)=9) (hx4 : tail0 (Q 4)=5) : False := by
  let d4 := exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn
  let w5 := tail2 (Q 5)
  let z5 := tail1 (Q 5)
  let x5 := tail0 (Q 5)
  let k5 := exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn
  let w6 := tail2 (Q 6)
  let z6 := tail1 (Q 6)
  let x6 := tail0 (Q 6)
  let k6 := exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn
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
  let a9 := (tail2 (Q 9)+exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn)/10
  let x10 := tail0 (Q 10)
  have h4 := returning_three_tail 0 Q h hw 4 (by decide)
  change ThreeTailStep true false 14 (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4)) d4 w5 z5 x5 at h4
  rw [hv4,hw4,hz4,hx4] at h4
  dsimp only [ThreeTailStep] at h4
  rcases h4 with ⟨_,hd4,_,hp4,ht4⟩
  have hk4 : (18+d4)/10=1 := by omega
  change w5=(9+(18+d4)/10)%10+8 at ht4
  have hw5 : w5=8 := by omega
  dsimp only [TwoTailStep] at hp4
  rw [hk4] at hp4
  rcases hp4 with ⟨_,_,_,_,_,_,_,_,hx5,hz5⟩
  have hx5' := hx5 rfl
  change x5=15 at hx5'
  change z5=9 at hz5
  have h5 := returning_three_tail 0 Q h hw 5 (by decide)
  change ThreeTailStep false false 10 (tail3 (Q 5)) w5 z5 x5
    (exitCarry (prefix4 (Q 5)) (tableFrame 5).lowIn) w6 z6 x6 at h5
  rw [hw5,hz5,hx5'] at h5
  have hwQ5 : 4≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    omega
  have hpref5 := prefix3_exit (Q 5) hwQ5 (tableFrame 5).lowIn
  dsimp only [ThreeTailStep] at h5
  rw [←hpref5] at h5
  rcases h5 with ⟨_,_,hw6B,hp5,ht5⟩
  change w6=(8+k5)%10+9 at ht5
  dsimp only [TwoTailStep] at hp5
  rcases hp5 with ⟨_,_,_,_,hk5,_,_,_,hx6,hz6⟩
  have hw6 : w6=17+k5 := by omega
  have ha5 : (8+k5)/10=0 := by omega
  have hx6' := hx6 rfl
  change x6=(15+(9+(8+k5)/10)/10)%10+6 at hx6'
  change z6=(9+(8+k5)/10)%10+0 at hz6
  have hx6v : x6=11 := by omega
  have hz6v : z6=9 := by omega
  have h6 := returning_left_two_tail 0 Q h (by omega) 6 (by decide)
  change TwoTailStep true false 2 z6 x6 w6 k6 z7 x7 at h6
  rw [hz6v,hx6v,hw6] at h6
  dsimp only [TwoTailStep] at h6
  rcases h6 with ⟨_,_,_,_,hk6,_,_,_,hx7,hz7⟩
  have ha6 : (17+k5+k6)/10=1 := by omega
  have hx7' := hx7 rfl
  change x7=(11+(9+(17+k5+k6)/10)/10)%10+0 at hx7'
  change z7=(9+(17+k5+k6)/10)%10+(17+k5+1)%10 at hz7
  have hx7v : x7=2 := by omega
  have hz7v : z7=8+k5 := by omega
  have h7 := returning_three_tail 0 Q h hw 7 (by decide)
  change ThreeTailStep false true 4 (tail3 (Q 7)) w7 z7 x7
    (exitCarry (prefix4 (Q 7)) (tableFrame 7).lowIn) w8 z8 x8 at h7
  rw [hz7v,hx7v] at h7
  have hwQ7 : 4≤(Q 7).length := by
    rw [returning_left_constant_width 0 Q h 7 (by decide)]
    omega
  have hpref7 := prefix3_exit (Q 7) hwQ7 (tableFrame 7).lowIn
  dsimp only [ThreeTailStep] at h7
  rw [←hpref7] at h7
  rcases h7 with ⟨_,_,hw8B,hp7,ht7⟩
  change w8=(8+k5+a7)%10+(8+k5)%10 at ht7
  dsimp only [TwoTailStep] at hp7
  rcases hp7 with ⟨_,_,_,hw7B,hk7,_,_,hx8,_,hz8⟩
  have ha7 : a7≤1 := by dsimp [a7]; omega
  have hb7 : (8+k5+a7)/10≤1 := by omega
  change x8=(4+(2+(8+k5+a7)/10)/10)%10+4 at hx8
  change z8=(2+(8+k5+a7)/10)%10+2 at hz8
  have hx8v : x8=8 := by omega
  have hz8form : z8=4+(8+k5+a7)/10 := by omega
  have hz8hi : z8≤5 := by omega
  have h8 := returning_left_two_tail 0 Q h (by omega) 8 (by decide)
  change TwoTailStep true false 8 z8 x8 w8 k8 z9 x9 at h8
  rw [hx8v] at h8
  dsimp only [TwoTailStep] at h8
  rcases h8 with ⟨_,_,_,_,hk8,_,_,_,hx9,hz9⟩
  have hx9' := hx9 rfl
  change x9=(8+(z8+(w8+k8)/10)/10)%10+z8%10 at hx9'
  change z9=(z8+(w8+k8)/10)%10+(w8+z8/10)%10 at hz9
  have hsmall : z8/10=0 := by omega
  rw [hsmall,Nat.add_zero] at hz9
  have h9 := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  change TwoTailStep false false 16 z9 x9 (tail2 (Q 9))
    (exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn)
    (tail1 (Q 10)) x10 at h9
  dsimp only [TwoTailStep] at h9
  rcases h9 with ⟨_,hz9B,_,hw9B,hk9,_,_,_,hx10,_⟩
  have ha9 : a9≤1 := by dsimp [a9]; omega
  have hx10' := hx10 rfl
  change x10=(x9+(z9+a9)/10)%10+(x9+1)%10 at hx10'
  have hd9 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  have hd10 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨10,by decide⟩ : Fin 228)
  change x9∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd9
  change x10∈UniformCapLeftTailDomains.admissibleLast 0 10 at hd10
  have hD9 : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  have hD10 : UniformCapLeftTailDomains.admissibleLast 0 10=[5,14] := by decide +kernel
  rw [hD9] at hd9
  rw [hD10] at hd10
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd9 hd10
  exact eighteen_nine_late_obstruction k5 a7 k8 a9 w8 z8 z9 x9 x10
    hk5 ha7 hk8 ha9 hw8B hz9B ht7 hz8form hx9' hz9 hx10' hd9 hd10

#print axioms returning_phase4_eighteen_nine_rejected
end UniformCapLeftTailDynamics
