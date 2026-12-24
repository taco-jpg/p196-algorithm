import P196.UniformCapLeftTailDynamics.OpeningElevenObstruction

/-! The actual phase-two fourth-zero branch is incompatible with the
existing phase-four restrictions. Only the two preceding physical edges
are extracted here; the phase-four-to-nine argument is reused unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningThirdInternal OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem zero_fourth_small_image (v b y : Nat)
    (hv : v≤10) (hb : b≤1) (hk : (v+b)/10=1)
    (hy : y=(v+b)%10+v%10) :
    y=0 ∨ y=1 ∨ y=9 := by
  have hcases : v=9 ∨ v=10 := by omega
  rcases hcases with rfl | rfl <;> omega

/-- The same actual prefix exits feed the phase-three fourth cell and
the phase-four third/fourth pair. No independent carry choice is made. -/
theorem returning_phase2_zero_fourth_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n : Nat)
    (hrow : Q 2=P++[n,0,14,4,17]) : False := by
  have hw2 : 5≤(Q 2).length := by rw [hrow]; simp
  have hw : 5≤(Q 0).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)] at hw2
    exact hw2
  have ht2 : tail4 (Q 2)=n ∧ tail3 (Q 2)=0 ∧
      tail2 (Q 2)=14 ∧ tail1 (Q 2)=4 ∧ tail0 (Q 2)=17 ∧
      prefix5 (Q 2)=P := by
    rw [hrow]
    simp [tail4,tail3,prefix5,prefix4,prefix3,tail2,tail1,tail0,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have h2 := returning_four_tail 0 Q h hw 2 (by decide)
  change FourTailStep true false 8
    (tail4 (Q 2)) (tail3 (Q 2)) (tail2 (Q 2))
    (tail1 (Q 2)) (tail0 (Q 2))
    (exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn)
    (tail3 (Q 3)) (tail2 (Q 3)) (tail1 (Q 3)) (tail0 (Q 3)) at h2
  rw [ht2.1,ht2.2.1,ht2.2.2.1,ht2.2.2.2.1,
    ht2.2.2.2.2.1,ht2.2.2.2.2.2] at h2
  have hthree2 := h2.2.2.2.1
  have hfour2 := h2.2.2.2.2
  dsimp only [ThreeTailStep] at hthree2
  rcases hthree2 with ⟨_,hb2,_,hp2,hw3⟩
  have hk2 : (0+(n+exitCarry P (tableFrame 2).lowIn)/10)/10=0 := by omega
  change tail3 (Q 3)=
    (0+(n+exitCarry P (tableFrame 2).lowIn)/10)%10+n%10 at hfour2
  have hv3 : tail3 (Q 3)≤10 := by omega
  change tail2 (Q 3)=
    (14+(0+(n+exitCarry P (tableFrame 2).lowIn)/10)/10)%10+1 at hw3
  rw [hk2] at hw3
  change tail2 (Q 3)=5 at hw3
  rw [hk2] at hp2
  change TwoTailStep true false 8 4 17 14 0
    (tail1 (Q 3)) (tail0 (Q 3)) at hp2
  dsimp only [TwoTailStep] at hp2
  rcases hp2 with ⟨_,_,_,_,_,_,_,_,hx3,hz3⟩
  have hx3' := hx3 rfl
  change tail0 (Q 3)=12 at hx3'
  change tail1 (Q 3)=9 at hz3
  have h3 := returning_four_tail 0 Q h hw 3 (by decide)
  change FourTailStep false false 16
    (tail4 (Q 3)) (tail3 (Q 3)) (tail2 (Q 3))
    (tail1 (Q 3)) (tail0 (Q 3))
    (exitCarry (prefix5 (Q 3)) (tableFrame 3).lowIn)
    (tail3 (Q 4)) (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4)) at h3
  rw [hw3,hz3,hx3'] at h3
  have hthree3 := h3.2.2.2.1
  have hfour3 := h3.2.2.2.2
  dsimp only [ThreeTailStep] at hthree3
  rcases hthree3 with ⟨_,hb3,_,hp3,hw4⟩
  let b := (tail4 (Q 3)+exitCarry (prefix5 (Q 3)) (tableFrame 3).lowIn)/10
  have hb : b≤1 := hb3
  let k := (tail3 (Q 3)+b)/10
  have hk : k≤1 := by dsimp [k]; omega
  change tail2 (Q 4)=(5+k)%10+6 at hw4
  have hw4form : tail2 (Q 4)=11+k := by omega
  change tail3 (Q 4)=(tail3 (Q 3)+b)%10+tail3 (Q 3)%10 at hfour3
  change TwoTailStep false false 16 9 12 5 k
    (tail1 (Q 4)) (tail0 (Q 4)) at hp3
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,_,_,_,_,_,_,_,hx4,hz4⟩
  have hx4' := hx4 rfl
  change tail0 (Q 4)=(12+(9+(5+k)/10)/10)%10+3 at hx4'
  change tail1 (Q 4)=(9+(5+k)/10)%10+0 at hz4
  have hx4v : tail0 (Q 4)=5 := by omega
  have hz4v : tail1 (Q 4)=9 := by omega
  have hn11 := returning_phase4_third_eleven_excluded Q h hw hz4v hx4v
  have hw4v : tail2 (Q 4)=12 := by omega
  have hk1 : (tail3 (Q 3)+b)/10=1 := by
    change k=1
    omega
  have hsmall := zero_fourth_small_image (tail3 (Q 3)) b (tail3 (Q 4))
    hv3 hb hk1 hfour3
  have hnsmall := (returning_phase4_inward_domain Q h hw hz4v hx4v
    (by omega) (by omega)).2.2 hw4v
  rcases hsmall with he | he | he
  · exact hnsmall.1 he
  · exact hnsmall.2.1 he
  · exact hnsmall.2.2 he

#print axioms returning_phase2_zero_fourth_rejected
end UniformCapLeftTailDynamics
