import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! The q=5 alternative with its actual fourth coefficient and inlet.
Local scalar calculations are isolated before the actual rows are composed.
The existing phase-six last domain supplies the contradiction. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem qfive_phase1 (n k v2 w2 z2 x2 : Nat)
    (h : FourTailStep false false 4 n 9 5 12 8 k v2 w2 z2 x2)
    (hc : (n+k)/10=0) : v2=18 ∧ w2=11 ∧ z2=4 ∧ x2=17 := by
  dsimp only [FourTailStep] at h
  rcases h with ⟨_,_,_,ht,hv⟩
  rw [hc] at ht hv
  change v2=18 at hv
  dsimp only [ThreeTailStep] at ht
  rcases ht with ⟨_,_,_,hp,hw⟩
  change w2=11 at hw
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx,hz⟩
  have hx' := hx rfl
  change x2=17 at hx'
  change z2=4 at hz
  exact ⟨hv,hw,hz,hx'⟩

private theorem qfive_phase2 (k w3 z3 x3 : Nat)
    (h : ThreeTailStep true false 8 18 11 4 17 k w3 z3 x3) :
    w3=11 ∧ z3=6 ∧ x3=12 := by
  dsimp only [ThreeTailStep] at h
  rcases h with ⟨_,hk,_,hp,hw⟩
  have hc : (18+k)/10=1 := by omega
  change w3=(11+(18+k)/10)%10+9 at hw
  rw [hc] at hw hp
  change w3=11 at hw
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx,hz⟩
  have hx' := hx rfl
  change x3=12 at hx'
  change z3=6 at hz
  exact ⟨hw,hz,hx'⟩

private theorem qfive_phase3 (v k w4 z4 x4 : Nat)
    (h : ThreeTailStep false false 16 v 11 6 12 k w4 z4 x4) :
    w4≤3 ∧ z4=14 ∧ x4=5 := by
  dsimp only [ThreeTailStep] at h
  rcases h with ⟨hv,hk,_,hp,hw⟩
  have hc : (v+k)/10≤1 := by omega
  have hc11 : (11+(v+k)/10)/10=1 := by omega
  change w4=(11+(v+k)/10)%10+1 at hw
  have hwB : w4≤3 := by omega
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx,hz⟩
  have hx' := hx rfl
  change x4=(12+(6+(11+(v+k)/10)/10)/10)%10+3 at hx'
  change z4=(6+(11+(v+k)/10)/10)%10+7 at hz
  rw [hc11] at hx' hz
  change x4=5 at hx'
  change z4=14 at hz
  exact ⟨hwB,hz,hx'⟩

private theorem qfive_phase4 (w k z5 x5 : Nat) (hw : w≤3)
    (h : TwoTailStep true false 14 14 5 w k z5 x5) : z5≤8 ∧ x5=10 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,_,_,_,hk,_,_,_,hx,hz⟩
  have hc : (w+k)/10=0 := by omega
  have hx' := hx rfl
  change x5=(5+(14+(w+k)/10)/10)%10+4 at hx'
  change z5=(14+(w+k)/10)%10+(w+1)%10 at hz
  rw [hc] at hx' hz
  change x5=10 at hx'
  exact ⟨by omega,hx'⟩

private theorem qfive_phase5 (z w k z6 x6 : Nat) (hz : z≤8)
    (h : TwoTailStep false false 10 z 10 w k z6 x6) : x6=1 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,_,_,hw,hk,_,_,_,hx,_⟩
  have hc : (w+k)/10≤1 := by omega
  have hb : (z+(w+k)/10)/10=0 := by omega
  have hx' := hx rfl
  change x6=(10+(z+(w+k)/10)/10)%10+1 at hx'
  rw [hb] at hx'
  exact hx'

/-- The actual phase-one suffix[9,5,12,8] with its earlier-prefix exit0
cannot occur in a returning cap of width at least five. -/
theorem returning_phase1_nine_five_rejected (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 5≤(Q 0).length)
    (hv1 : tail3 (Q 1)=9) (hw1 : tail2 (Q 1)=5)
    (hz1 : tail1 (Q 1)=12) (hx1 : tail0 (Q 1)=8)
    (hin1 : exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn=0) : False := by
  have hwQ1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have h1 := returning_four_tail 0 Q h hwidth 1 (by decide)
  change FourTailStep false false 4 (tail4 (Q 1)) (tail3 (Q 1))
    (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    (tail3 (Q 2)) (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at h1
  rw [hv1,hw1,hz1,hx1] at h1
  have hc1 : (tail4 (Q 1)+exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)/10=0 := by
    rw [←prefix4_exit (Q 1) hwQ1 (tableFrame 1).lowIn]
    exact hin1
  obtain ⟨hv2,hw2,hz2,hx2⟩ := qfive_phase1 _ _ _ _ _ _ h1 hc1
  have h2 := returning_three_tail 0 Q h hwidth 2 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 2)) (tail2 (Q 2))
    (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn)
    (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) at h2
  rw [hv2,hw2,hz2,hx2] at h2
  obtain ⟨hw3,hz3,hx3⟩ := qfive_phase2 _ _ _ _ h2
  have h3 := returning_three_tail 0 Q h hwidth 3 (by decide)
  change ThreeTailStep false false 16 (tail3 (Q 3)) (tail2 (Q 3))
    (tail1 (Q 3)) (tail0 (Q 3))
    (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4)) at h3
  rw [hw3,hz3,hx3] at h3
  obtain ⟨hw4,hz4,hx4⟩ := qfive_phase3 _ _ _ _ _ h3
  have h4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4))
    (tail2 (Q 4)) (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at h4
  rw [hz4,hx4] at h4
  obtain ⟨hz5,hx5⟩ := qfive_phase4 _ _ _ _ hw4 h4
  have h5 := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 5)) (tail0 (Q 5))
    (tail2 (Q 5)) (exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)
    (tail1 (Q 6)) (tail0 (Q 6)) at h5
  rw [hx5] at h5
  have hx6 := qfive_phase5 _ _ _ _ _ hz5 h5
  have hd6 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨6,by decide⟩ : Fin 228)
  change tail0 (Q 6)∈UniformCapLeftTailDomains.admissibleLast 0 6 at hd6
  have hD : UniformCapLeftTailDomains.admissibleLast 0 6=[2,11] := by decide +kernel
  rw [hD,hx6] at hd6
  simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at hd6
  omega

#print axioms returning_phase1_nine_five_rejected
end UniformCapLeftTailDynamics
