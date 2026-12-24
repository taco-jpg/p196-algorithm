import P196.UniformCapLeftTailDynamics.PhaseFourNinePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveGeneric
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixObstruction

/-! The actual phase-four fourth-nine/low-third branch retains its full
target prefix. The existing phase-five tuple and phase-six obstruction
remove two of its four possible third coefficients. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningThirdInternal OpeningSixthInternal
open RootEightPhaseFiveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem returning_phase4_nine_low_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (w : Nat) (hw : w≤8)
    (hin : exitCarry P 0=1) (hs4 : Q 4=P++[9,w,14,14]) :
    ∃ R : List Nat, Q 5=R++[w+10,w+5,10] ∧ exitCarry R 1=0 := by
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  rw [hs4] at h4
  have h4' : Accept (leftFrame (tableFrame 4) 1 5 10)
      (P++[9,w,14,14,14,14]) (Q 5++[10,10]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4
  let p := if exitCarry (P++[9,w,14,14,14,14]).reverse 1=0 then 1 else 2
  let R := ShiftedZeroPrefix.word P p
  have hs5 := phase4_nine_prefix_identity P (Q 5) w hw hin h4'
  change Q 5=R++[w+10,w+5,10] at hs5
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  have hR : ∀ x∈R, x≤18 := by
    intro x hx
    apply h5.1 x
    rw [hs5]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hout := phase4_nine_zero_target_port P R w hw hin hR
    (by simpa only [hs5] using h4')
  exact ⟨R,hs5,hout⟩

theorem returning_phase4_nine_low_third_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length)
    (P : List Nat) (w : Nat) (hw : w≤8)
    (hin : exitCarry P 0=1) (hs4 : Q 4=P++[9,w,14,14]) :
    w=5 ∨ w=7 := by
  obtain ⟨R,hs5,hR⟩ := returning_phase4_nine_low_prefix Q h P w hw hin hs4
  have hs43 : Q 4=(P++[9])++[w,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs4
  have ht4 := opening_append_tails (P++[9]) w 14 14
  have hz4 : tail1 (Q 4)=14 := by rw [hs43]; exact ht4.2.2.1
  have hx4 : tail0 (Q 4)=14 := by rw [hs43]; exact ht4.2.2.2
  have ht5 := opening_append_tails R (w+10) (w+5) 10
  have hp5 : prefix3 (Q 5)=R := by rw [hs5]; exact ht5.1
  have hw5 : tail2 (Q 5)=w+10 := by rw [hs5]; exact ht5.2.1
  have hz5 : tail1 (Q 5)=w+5 := by rw [hs5]; exact ht5.2.2.1
  have hx5 : tail0 (Q 5)=10 := by rw [hs5]; exact ht5.2.2.2
  have hk5 : exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn=0 := by
    rw [hp5]
    exact hR
  have hwQ5 : 4≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    omega
  have hthree5 := returning_three_tail 0 Q h hwidth 5 (by decide)
  change ThreeTailStep false false 10 (tail3 (Q 5))
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5))
    (exitCarry (prefix4 (Q 5)) (tableFrame 5).lowIn)
    (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at hthree5
  dsimp only [ThreeTailStep] at hthree5
  rw [←prefix3_exit (Q 5) hwQ5 (tableFrame 5).lowIn,
    hk5,hw5,hz5,hx5] at hthree5
  rcases hthree5 with ⟨_,_,_,hpair5,hw6⟩
  change tail2 (Q 6)=(w+10)%10+(w+10+(w+5+1)/10)%10 at hw6
  dsimp only [TwoTailStep] at hpair5
  rcases hpair5 with ⟨_,_,_,_,_,_,_,_,hx6,_⟩
  have hx6' := hx6 rfl
  change tail0 (Q 6)=(10+(w+5+(w+10)/10)/10)%10+1 at hx6'
  have htuple := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).2
  rw [hz5] at htuple
  simp only [PhaseFiveTuple,List.mem_cons,List.mem_nil_iff,or_false,
    Prod.mk.injEq] at htuple
  rcases htuple with h4 | h5 | h6 | h7
  · have hew : w=4 := by omega
    subst w
    change tail2 (Q 6)=9 at hw6
    change tail0 (Q 6)=2 at hx6'
    have hz60 : tail1 (Q 6)=0 := h4.2.1
    have hnot := returning_phase6_small_penultimate_third_ne_nine
      Q h hwidth (by omega) hx6'
    exact False.elim (hnot hw6)
  · exact Or.inl (by omega)
  · have hew : w=6 := by omega
    subst w
    change tail2 (Q 6)=13 at hw6
    change tail0 (Q 6)=2 at hx6'
    have hz64 : tail1 (Q 6)=4 := h6.2.1
    have hpair6 := returning_left_two_tail 0 Q h (by omega) 6 (by decide)
    change TwoTailStep true false 2 (tail1 (Q 6)) (tail0 (Q 6))
      (tail2 (Q 6)) (exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn)
      (tail1 (Q 7)) (tail0 (Q 7)) at hpair6
    rw [hw6,hz64,hx6'] at hpair6
    dsimp only [TwoTailStep] at hpair6
    rcases hpair6 with ⟨_,_,_,_,hk6,_,_,_,_,hz7⟩
    change tail1 (Q 7)=
      (4+(13+exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn)/10)%10+3 at hz7
    have hz78 : tail1 (Q 7)=8 := by omega
    have hpair7 := returning_left_two_tail 0 Q h (by omega) 7 (by decide)
    change TwoTailStep false true 4 (tail1 (Q 7)) (tail0 (Q 7))
      (tail2 (Q 7)) (exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn)
      (tail1 (Q 8)) (tail0 (Q 8)) at hpair7
    dsimp only [TwoTailStep] at hpair7
    rcases hpair7 with ⟨_,_,_,hw7,hk7,_⟩
    have ha7 : (tail2 (Q 7)+
        exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn)/10≤1 := by omega
    have hb71 := h6.2.2.2
    rw [hz78] at hb71
    omega
  · exact Or.inr (by omega)

#print axioms returning_phase4_nine_low_prefix
#print axioms returning_phase4_nine_low_third_domain
end UniformCapLeftTailDynamics
