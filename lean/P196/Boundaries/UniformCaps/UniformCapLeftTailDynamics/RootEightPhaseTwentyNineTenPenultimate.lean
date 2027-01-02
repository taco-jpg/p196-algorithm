import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTerminal
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenInterior

/-! Refine the penultimate cell of the actual phase31 row while preserving
the same head10 interior trace and the original phase29 terminal state. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open OpeningThirdInternal PhaseThirtyInterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseTwentyNineTenPenultimateState (Q : Nat → List Nat) : Prop :=
  PhaseThirtyOneInteriorEndState (exitCarry (Q 31).dropLast 0)
    ((Q 31).dropLast.getLastD 0) (exitCarry (Q 31).dropLast.dropLast 0)
    ((Q 33).getLastD 0) (exitCarry (Q 33).dropLast 0) ∧
  ((Q 29).getLastD 0=12 → (Q 31).dropLast.getLastD 0∈[12,14,16]) ∧
  ((Q 29).getLastD 0=17 →
    ((Q 31).dropLast.getLastD 0=12 ∨ (Q 31).dropLast.getLastD 0=14) ∧
      exitCarry (Q 31).dropLast.dropLast 0=0)

/-- The last-cell upper bounds use the original u from the same R/X
factorization. In particular the phase29 terminal17 arm forces a genuine
preceding-prefix inlet0 exit0 at phase31. -/
theorem phase29_ten_interior_penultimate
    (Q : Nat → List Nat)
    (ht : PhaseTwentyNineTenInteriorTrace Q)
    (hpair : PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
      (exitCarry (Q 33).dropLast 0)) :
    PhaseTwentyNineTenPenultimateState Q := by
  rcases ht with ⟨P,R,X,Y,a,b,u,z,c,hP,hPne,hrow29,hcP,hrP,hRword,hR,hrow30,
    hXword,hX,hXne,hrow31,hcX,hrX,hYword,hY,hrow32,hrow33,hcA,hrA,hs⟩
  have hc : c≤1 := by
    rw [←hcX]
    exact exit_bound X 0 (by decide) hX
  have hstate := phase32_interior_terminal_pullback X Y (Q 33) c
    hX hXne hY hc hcX hYword hrow33 hpair
  have hdrop31 : (Q 31).dropLast=X := by
    rw [hrow31,List.dropLast_concat]
  have hlast29 : (Q 29).getLastD 0=a := by
    rw [hrow29]
    change ((10::P)++[a]).getLastD 0=a
    simp only [List.getLastD_concat]
  have hRne : R≠[] := by
    intro hz
    have he := congrArg List.length hz
    have hp0 : P.length=0 := by
      simpa [hRword,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using he
    exact hPne (List.length_eq_zero_iff.mp hp0)
  have hcR := exit_bound R 0 (by decide) hR
  have hlastX := phase14_shifted_last R 0 (u/10)
    ((u+exitCarry R 0)%10) (exitCarry R.reverse (u/10)) hRne
  change (phase30Interior R u).getLastD 0=
    (u+exitCarry R 0)%10+(R.getLastD 0+u/10)%10 at hlastX
  rw [←hXword] at hlastX
  refine ⟨?_,?_,?_⟩
  · simpa only [hdrop31,hcX] using hstate
  · intro h12
    have ha12 : a=12 := by simpa only [hlast29] using h12
    obtain ⟨hu,hc1⟩ : u=6 ∧ c=1 := by
      rcases hs with ⟨ha,_,hu,_,hc'⟩|⟨ha,_,hu,_,hc'⟩|
        ⟨ha,_,hu,_,hc'⟩|⟨ha,_,hu,_,hc'⟩ <;> omega
    have hupper : X.getLastD 0≤16 := by
      have he := hlastX
      rw [hu] at he
      have hm : (6+exitCarry R 0)%10=6+exitCarry R 0 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm] at he
      have htmod := Nat.mod_lt (R.getLastD 0+6/10) (by decide : 0<10)
      omega
    have hx : X.getLastD 0=12 ∨ X.getLastD 0=14 ∨ X.getLastD 0=16 := by
      rcases hstate with ⟨_,_,⟨hx,_⟩|⟨hx,_⟩⟩|⟨_,_,⟨hx,_⟩|⟨hx,_⟩⟩ <;> omega
    rw [hdrop31]
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hx
  · intro h17
    have ha17 : a=17 := by simpa only [hlast29] using h17
    obtain ⟨hu,hc1⟩ : u=15 ∧ c=1 := by
      rcases hs with ⟨ha,_,hu,_,hc'⟩|⟨ha,_,hu,_,hc'⟩|
        ⟨ha,_,hu,_,hc'⟩|⟨ha,_,hu,_,hc'⟩ <;> omega
    have hupper : X.getLastD 0≤15 := by
      have he := hlastX
      rw [hu] at he
      have hm : (15+exitCarry R 0)%10=5+exitCarry R 0 := by omega
      rw [hm] at he
      have htmod := Nat.mod_lt (R.getLastD 0+15/10) (by decide : 0<10)
      omega
    have hx : (X.getLastD 0=12 ∨ X.getLastD 0=14) ∧
        exitCarry X.dropLast 0=0 := by
      rcases hstate with ⟨_,_,⟨hx,he⟩|⟨hx,he⟩⟩|⟨_,_,⟨hx,he⟩|⟨hx,he⟩⟩ <;>
        constructor <;> omega
    simpa only [hdrop31] using hx

/-- Every previously exposed row and head relation remains available;
the new restriction concerns only cells and carries of those same rows. -/
theorem returning_phase29_ten_interior_penultimate
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hhead29 : (Q 29).headD 0=10) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      PhaseTwentyNineTenInteriorTrace Q ∧
      PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
        (exitCarry (Q 33).dropLast 0) ∧
      PhaseTwentyNineTenPenultimateState Q := by
  obtain ⟨h27,h31,hheads,ht⟩ := returning_phase29_ten_head_terminal_interior Q h hhead29
  have hpair := (returning_phase33_terminal_pair Q h).2
  exact ⟨h27,h31,hheads,ht,hpair,phase29_ten_interior_penultimate Q ht hpair⟩

#print axioms phase29_ten_interior_penultimate
#print axioms returning_phase29_ten_interior_penultimate
end UniformCapLeftTailDynamics
