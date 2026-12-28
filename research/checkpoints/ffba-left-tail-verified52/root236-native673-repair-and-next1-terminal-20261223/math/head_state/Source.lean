import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! Complete phase21--29 head states on the same physical words.
The phase21 head-three arm supplies its own phase23 lower bound.
The existing phase24 classifier is reused with its full hypotheses.
All three complete parent traces remain in the public conclusion.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "phase21_complete_phase24_states" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads
    `UniformCapLeftTailDynamics.phase24_correlated_head_states))

namespace PhaseTwentyOneCompleteHeadStates

/-- The terminal coefficient is retained when the source has one cell. -/
theorem phase22_six_image_head_lower
    (D Z : List Nat) (hD : bounded D) (hhead : D.headD 0=6)
    (hmap : phase22Prefix D=10::Z) : 6≤Z.headD 0 := by
  cases D with
  | nil =>
    have hz : (0 : Nat)=6 := by
      simpa only [List.headD_nil] using hhead
    exact False.elim ((by decide : (0 : Nat)≠6) hz)
  | cons a R =>
    have ha : a=6 := by simpa only [List.headD_cons] using hhead
    subst a
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem 6 hx)
    have hr : exitCarry R.reverse 1≤1 :=
      exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hm : (6+exitCarry R.reverse 1)%10=
        6+exitCarry R.reverse 1 := Nat.mod_eq_of_lt (by omega)
    have hscan : paddedScan (6::R) 0 1
        (4+exitCarry (6::R).reverse 1) 4=10::Z := hmap
    rw [padded_scan_cons] at hscan
    have hcut : paddedScan R 0 1 (6+exitCarry R.reverse 1) 4=Z := by
      simpa only [Nat.add_zero,Nat.reduceDiv,hm] using
        (List.cons.inj hscan).2
    rw [← hcut]
    cases R with
    | nil =>
      change (6 : Nat)≤11
      decide
    | cons r T =>
      rw [padded_scan_cons]
      simp only [List.headD_cons]
      omega

theorem phase21_three_forces_phase23_lower
    (Q : Nat → List Nat) (W : List Nat)
    (h20 : PhaseTwentyTwentyThreeTrace Q W)
    (h21 : (Q 21).headD 0=3) : 6≤(Q 23).headD 0 := by
  rcases h20 with ⟨_,_,_,_,h22,_,_,hD,hm22,_,hheads⟩
  have hc : exitCarry (Q 21).tail.reverse 1=0 := by
    rcases hheads with ⟨_,h0⟩|⟨h7,_⟩
    · exact h0
    · exact False.elim ((by decide : (3 : Nat)≠7) (h21.symm.trans h7))
  have hdhead : (Q 22).headD 0=6 := by
    cases he : Q 21 with
    | nil =>
      have hz : (0 : Nat)=3 := by
        simpa only [he,List.headD_nil] using h21
      exact False.elim ((by decide : (0 : Nat)≠3) hz)
    | cons a T =>
      have ha : a=3 := by simpa only [he,List.headD_cons] using h21
      have ht : exitCarry T.reverse 1=0 := by
        simpa only [he,List.tail_cons] using hc
      rw [h22,he,N152CarrySeparation.NeutralRunInverse.aligned_cons]
      simp only [List.headD_cons,ha,ht,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod]
  exact phase22_six_image_head_lower (Q 22) (Q 23) hD hdhead hm22

/-- Both actual phase21 alternatives are covered. No head-seven guard is
added, and the original complete traces remain literal conjuncts. -/
theorem phase21_twenty_nine_complete_correlated_head_states
    (Q : Nat → List Nat) (W : List Nat)
    (h20 : PhaseTwentyTwentyThreeTrace Q W)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h29 : (Q 29).headD 0≠9) :
    PhaseTwentyTwentyThreeTrace Q W ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) := by
  refine ⟨h20,h23,h27,?_⟩
  have h20data := h20
  rcases h20data with ⟨_,_,_,_,_,_,_,_,_,_,hheads⟩
  rcases hheads with ⟨h3,_⟩|⟨h7,_⟩
  · have hlo := phase21_three_forces_phase23_lower Q W h20 h3
    have hs := phase25_twenty_nine_head_states Q h23 h27
    rcases h23 with ⟨hP,_,_,hrP,_,h24,hD,hm24,_,_,_,_,_,_,_,hAne,_⟩
    exact phase21_complete_phase24_states (Q 23) (Q 24) (Q 25)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0)
      hP hD (Nat.le_trans (by decide : (5 : Nat)≤6) hlo)
      hrP h24 hm24 hAne hs h29
  · exact phase21_twenty_nine_correlated_head_states
      Q W h20 h23 h27 h7 h29

#print axioms phase22_six_image_head_lower
#print axioms phase21_three_forces_phase23_lower
#print axioms phase21_twenty_nine_complete_correlated_head_states
end PhaseTwentyOneCompleteHeadStates
end UniformCapLeftTailDynamics
