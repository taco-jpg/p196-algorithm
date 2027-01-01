import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineEarlierPositive
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtySixElevenNines

/-! The SAME retained earlier-positive history supplies all forward
hypotheses; no independent realization is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFifteenNineEarlierPositive
open PhaseSixtySixtySixElevenNines
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenElevenNines

theorem earlier_eleven_forces_forward_nine
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P : List Nat)
    (h : ThirteenFifteenNineEarlierPositiveData Q C D E F K X R A B Z T U A1 B1 N P)
    (hEleven : T.headD 0=11) :
    Z=9::Z.tail ∧
    bounded Z.tail ∧ bounded (aligned Z.tail 1 1) ∧
    exitCarry Z.tail.reverse 1=0 ∧
    exitCarry (aligned Z.tail 1 1).reverse 1=1 ∧
    Terminal16State (Z.tail++[16,16]) 9 ∧
    (Z.tail.headD 0=8 ∨ Z.tail.headD 0=9) := by
  have hNineZero : exitCarry (9::Z).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,h.forward.reverse63_following,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageR : aligned R 0 1=10::9::aligned Z 1 1 := by
    rw [h.forward.word63_tail,aligned_cons,hNineZero,aligned_cons,
      h.forward.reverse63_following] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hZI : bounded (aligned Z 1 1) := fun x hx =>
    h.forward.earlier.bounded63_image x
      (by rw [hImageR]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hx))
  have hOneZero : exitCarry (1::A1).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,h.forward.reverse65_following,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageA : aligned A 1 1=1::3::aligned A1 0 1 := by
    rw [h.forward.word65_tail,aligned_cons,hOneZero,aligned_cons,
      h.forward.reverse65_following] <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAI : bounded (aligned A1 0 1) := fun x hx =>
    h.forward.earlier.later65_69.bounded65_image x
      (by rw [hImageA]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 3 hx))
  have hRstate : Terminal16State ((9::Z)++[16,16]) 9 :=
    terminal16_normal_step ((9::Z)++[16,16]) 6 15
      (by simpa only [h.forward.word63_tail,List.cons_append]
        using h.forward.earlier.state63_tail)
      (by decide) (by decide)
  have hZstate : Terminal16State (Z++[16,16]) 0 :=
    terminal16_normal_step (Z++[16,16]) 9 9
      (by simpa only [List.cons_append] using hRstate)
      (by decide) (by decide)
  exact phase60_phase66_eleven_forces_nine T U Z A1 B1
    h.bounded59_following h.bounded61_following h.forward.bounded63_following
    h.forward.bounded65_following
    h.image59_following_bounded h.image61_following_bounded hZI hAI
    hEleven h.reverse61_following h.forward.reverse63_following
    h.forward.reverse65_following h.forward.reverse67_following
    h.forward.image63_following_positive hZstate
    h.residual60_following h.residual62_following
    h.forward.residual64_following h.forward.residual66_following

theorem earlier_eleven_forward_nine_nine
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P : List Nat)
    (h : ThirteenFifteenNineEarlierPositiveData Q C D E F K X R A B Z T U A1 B1 N P)
    (hEleven : T.headD 0=11) (hNext : Z.tail.headD 0=9) :
    Z=9::9::Z.tail.tail ∧
    bounded Z.tail.tail ∧ bounded (aligned Z.tail.tail 1 1) ∧
    exitCarry Z.tail.tail.reverse 1=0 ∧
    exitCarry (aligned Z.tail.tail 1 1).reverse 1=1 ∧
    Terminal16State (Z.tail.tail++[16,16]) 0 := by
  obtain ⟨hz,hzt,hzti,hztr,hztip,hzts,_⟩ :=
    earlier_eleven_forces_forward_nine Q C D E F K X R A B Z T U A1 B1 N P h hEleven
  obtain ⟨hzz,hztt,hztti,hzttr,hzttip,hztts⟩ :=
    state_nine_nine_tail Z.tail hzt hzti hNext hztr hztip hzts
  exact ⟨hz.trans (congrArg (List.cons 9) hzz),hztt,hztti,hzttr,hzttip,hztts⟩

#print axioms earlier_eleven_forces_forward_nine
#print axioms earlier_eleven_forward_nine_nine
end PhaseSixtyOneThirteenElevenNines
end UniformCapLeftTailDynamics
