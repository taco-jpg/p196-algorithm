import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSameJ
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources

/-! The two reviewed raw terminal transports are applied to the SAME
K2 whole tails. The literal p=exitCarry J.reverse 1 and both complete
terminal16/10 equations remain in the new witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeTrailingSources PhaseFortyThreeTwoSameJ
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoTrailingSources

abbrev TwoTrailingTrace (Q : Nat → List Nat) : Prop :=
  Phase50TrailingSources (Q 49).tail (Q 50).tail ∧
    Phase52TrailingSources (Q 51).tail (Q 52).tail ∧
    ∃ (p : Nat) (R X J Y S : List Nat),
      Q 49=7::9::R ∧ Q 50=15::18::X ∧ Q 51=7::15::J ∧
      Q 52=15::(10+p)::Y ∧ Q 53=9::(7+p)::S ∧
      p=exitCarry J.reverse 1 ∧ p≤1 ∧
      ((18::X)=N152CarrySeparation.NeutralRunInverse.aligned (9::R) 0 0 ∧
        phase50SevenResidual (18::X) 15=(15::J)++[16] ∧
        exitCarry (9::R) 0=0 ∧ Phase50TrailingSources (9::R) (18::X)) ∧
      (((10+p)::Y)=N152CarrySeparation.NeutralRunInverse.aligned (15::J) 0 1 ∧
        phase52FifteenResidual ((10+p)::Y)=((7+p)::S)++[10] ∧
        exitCarry (15::J) 0=1 ∧
        Phase52TrailingSources (15::J) ((10+p)::Y))

/-- Derive the whole-tail inlets before invoking the two generic raw
lemmas. The complete old shared-suffix witness is returned unchanged. -/
theorem phase49_nine_same_j_trailing_sources
    (Q : Nat → List Nat) (hwords : TwoSameJWords Q) :
    TwoSameJWords Q ∧ TwoTrailingTrace Q := by
  have hkeep := hwords
  obtain ⟨p,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,
    hRf,hRr,hJf,hpdef,hp,hSr,hXword,hYword,
    hXlen,hJlen,hYlen,hSlen,hmap50,hdeep50,hmap52,hdeep52,
    hrows50,hrows52⟩ := hwords
  have hD : bounded (9::R) := by
    intro a ha
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      decide
    · exact hR a ha
  have hX0 : bounded (18::X) := by
    intro a ha
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      decide
    · exact hX a ha
  have hJ0 : bounded (15::J) := by
    intro a ha
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      decide
    · exact hJ a ha
  have hY0 : bounded ((10+p)::Y) := by
    intro a ha
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      omega
    · exact hY a ha
  have hDf : exitCarry (9::R) 0=0 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  have hJ0f : exitCarry (15::J) 0=1 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJf
  have hX0word :
      (18::X)=N152CarrySeparation.NeutralRunInverse.aligned (9::R) 0 0 := by
    rw [hXword]
    symm
    simpa only [hRr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 9 R 0 0
  have hY0word :
      ((10+p)::Y)=N152CarrySeparation.NeutralRunInverse.aligned (15::J) 0 1 := by
    rw [hYword]
    symm
    have hh := aligned_cons 15 J 0 1
    rw [← hpdef] at hh
    have hmod : (15+p)%10=5+p := by omega
    have hadd : 5+(5+p)=10+p := by omega
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hmod,hadd] using hh
  have hraw50 := phase50_complete_trailing_sources
    (9::R) (18::X) (15::J) hD hX0 hDf hX0word hmap50
  have hraw52 := phase52_complete_trailing_sources
    (15::J) ((10+p)::Y) ((7+p)::S) hJ0 hY0 hJ0f hY0word hmap52
  have hcut50 : Phase50TrailingSources (Q 49).tail (Q 50).tail := by
    simpa only [h49,h50,List.tail_cons] using hraw50.2.2.2
  have hcut52 : Phase52TrailingSources (Q 51).tail (Q 52).tail := by
    simpa only [h51,h52,List.tail_cons] using hraw52.2.2.2
  exact ⟨hkeep,hcut50,hcut52,p,R,X,J,Y,S,
    h49,h50,h51,h52,h53,hpdef,hp,hraw50,hraw52⟩

/-- Append actual right-boundary sources to the complete K2 producer.
No physical theorem with a K3 premise is invoked. -/
theorem returning_phase43_two_trailing_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q := by
  have hprior := returning_phase43_two_same_j Q h hsix hp hk2
  have hnew := phase49_nine_same_j_trailing_sources Q hprior.2
  exact ⟨hprior,hnew.2⟩

/-- Keep the original terminal2/second9 continuation and the entire
K2 SAME-J result before appending the same physical tail predicates. -/
theorem returning_phase12_two_second9_two_trailing_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q := by
  have hprior := returning_phase12_two_second9_two_same_j Q h P hrow12 h9 hk2
  have hnew := phase49_nine_same_j_trailing_sources Q hprior.2.2
  exact ⟨hprior.1,hprior.2,hnew.2⟩

#print axioms phase49_nine_same_j_trailing_sources
#print axioms returning_phase43_two_trailing_sources
#print axioms returning_phase12_two_second9_two_trailing_sources
end PhaseFortyThreeTwoTrailingSources
end UniformCapLeftTailDynamics
