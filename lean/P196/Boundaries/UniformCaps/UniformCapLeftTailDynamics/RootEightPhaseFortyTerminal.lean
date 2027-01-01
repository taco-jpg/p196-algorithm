import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightFortyPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtySevenTailZero
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveTerminal

/-! Continue the original Q through40. Every terminal coordinate refers
to the same T/R/L words, and the head10 wrapper retains all prior traces. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDomains OpeningThirdInternal
open PhaseEightSixteenPrefix PhaseThirtyEightFortyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseThirtySevenFortyTerminalTrace (Q : Nat → List Nat) : Prop :=
  ∃ T R L,
    Q 37=8::T ∧ bounded T ∧ T≠[] ∧
    exitCarry T 0=0 ∧ exitCarry T.reverse 0=0 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
    bounded R ∧ Q 38=R++[8] ∧
    L=phase8Prefix R 8 ∧ bounded L ∧ Q 39=L ∧
    exitCarry L 0=1 ∧ exitCarry L.reverse 1=1 ∧
    Q 40=N152CarrySeparation.NeutralRunInverse.aligned L 0 1 ∧
    bounded (Q 40) ∧ exitCarry (Q 37) 1=0 ∧ exitCarry (Q 37) 0=0 ∧
    PhaseThirtyThreeTerminalPair (L.getLastD 0) (exitCarry L.dropLast 0) ∧
    PhaseThirtyEightFortyTerminalState
      (T.getLastD 0) (exitCarry T.dropLast 0)
      (L.getLastD 0) (exitCarry L.dropLast 0) ∧
    (Q 37).getLastD 0=T.getLastD 0 ∧
    exitCarry (Q 37).dropLast 0=exitCarry T.dropLast 0

/-- Both new full edges are read directly from the original returning Q.
The previously accepted all-phase domains supply only the terminal sets. -/
theorem returning_phase37_forty_terminal_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q := by
  obtain ⟨ht,hframe⟩ := returning_phase37_terminal_eight_zero_frame Q h
  rcases hframe with ⟨T,h37,hT,hT0,hTr,h38,h37one,h37zero⟩
  let R := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
  let L := phase8Prefix R 8
  have he38 := h 38 (by decide)
  change Accept (leftFrame (tableFrame 38) 0 8 16)
    (Q 38++[8,8]) (Q 39++[16,16]) at he38
  have he39 := h 39 (by decide)
  change Accept (leftFrame (tableFrame 39) 1 7 14)
    (Q 39++[16,16]) (Q 40++[14,14]) at he39
  have hQ38 : bounded (Q 38) := by
    intro x hx
    exact he38.1 x (List.mem_append_left _ hx)
  have hQ39 : bounded (Q 39) := by
    intro x hx
    exact he39.1 x (List.mem_append_left _ hx)
  have hQ40 : bounded (Q 40) := by
    have hb := (h 40 (by decide)).1
    change bounded (Q 40++[14,14]) at hb
    intro x hx
    exact hb x (List.mem_append_left _ hx)
  have hR : bounded R := by
    intro x hx
    apply hQ38 x
    rw [h38]
    exact List.mem_append_left [8] hx
  have hmap38 := phase38_eight_prefix (Q 38) (Q 39) he38
  have hrow39 : Q 39=L := by
    rw [h38] at hmap38
    change phase8Prefix (R++[8]) 8=Q 39++[16] at hmap38
    rw [phase38_terminal_eight_factor R hR] at hmap38
    exact (List.append_cancel_right hmap38).symm
  have hnext := phase39_sixteen_prefix (Q 39) (Q 40) he39
  have hL : bounded L := by simpa only [hrow39] using hQ39
  have hL0 : exitCarry L 0=1 := by simpa only [hrow39] using hnext.2.1
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [hrow39] using hnext.2.2
  have hrow40 : Q 40=N152CarrySeparation.NeutralRunInverse.aligned L 0 1 := by
    simpa only [hrow39] using hnext.1
  have hLne : L≠[] := by
    intro hz
    simp [hz,exitCarry] at hL0
  have hd39 := returning_left_domain (0 : Fin 2) Q h (39 : Fin 228)
  have hd40 := returning_left_domain (0 : Fin 2) Q h (40 : Fin 228)
  change (Q 39).getLastD 0∈admissibleLast 0 39 at hd39
  change (Q 40).getLastD 0∈admissibleLast 0 40 at hd40
  have hdom39 : admissibleLast 0 39=[12,16] := by decide
  have hdom40 : admissibleLast 0 40=[5,14] := by decide
  rw [hdom39,hrow39] at hd39
  rw [hdom40,hrow40] at hd40
  have ha : L.getLastD 0=12 ∨ L.getLastD 0=16 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd39
  have hz : (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).getLastD 0=5 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).getLastD 0=14 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd40
  have hp := phase33_aligned_terminal_pair L hL hLne ha hz
  have hs := phase38_zero_aligned_terminal_pullback T hT hR hT0 hp
  have hTne : T≠[] := hs.1
  have hword37 : Q 37=(8::T.dropLast)++[T.getLastD 0] := by
    calc
      Q 37=8::T := h37
      _ = (8::T.dropLast)++[T.getLastD 0] :=
        congrArg (List.cons 8) (opening_split_last T hTne)
  have hlast37 : (Q 37).getLastD 0=T.getLastD 0 := by
    rw [hword37,List.getLastD_concat]
  have hdrop37 : (Q 37).dropLast=8::T.dropLast := by
    rw [hword37,List.dropLast_concat]
  have hc37 : exitCarry (Q 37).dropLast 0=exitCarry T.dropLast 0 := by
    simpa only [hdrop37,exitCarry]
  exact ⟨ht,T,R,L,h37,hT,hTne,hT0,hTr,rfl,hR,h38,rfl,hL,hrow39,
    hL0,hLr,hrow40,hQ40,h37one,h37zero,hp,hs.2,hlast37,hc37⟩

/-- The original head10 P/R/X/Y trace and every prior paired terminal
condition are preserved while the SAME Q is extended through40. -/
theorem returning_phase29_ten_phase40_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hhead29 : (Q 29).headD 0=10) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      PhaseTwentyNineTenInteriorTrace Q ∧
      PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
        (exitCarry (Q 33).dropLast 0) ∧
      PhaseTwentyNineTenPenultimateState Q ∧
      PhaseThirtyFiveTerminalState ((Q 35).getLastD 0)
        (exitCarry (Q 35).dropLast 0) ((Q 36).getLastD 0) ∧
      ((Q 33).getLastD 0=16 → (Q 35).getLastD 0=10) ∧
      ((Q 35).getLastD 0=15 →
        ((Q 29).getLastD 0=12 →
          (((Q 31).dropLast.getLastD 0=12 ∧ exitCarry (Q 31).dropLast.dropLast 0=0) ∨
           ((Q 31).dropLast.getLastD 0=16 ∧ exitCarry (Q 31).dropLast.dropLast 0=1))) ∧
        ((Q 29).getLastD 0=17 →
          (Q 31).dropLast.getLastD 0=12 ∧ exitCarry (Q 31).dropLast.dropLast 0=0)) ∧
      PhaseThirtySevenFortyTerminalTrace Q := by
  obtain ⟨h27,h31,hheads,hinterior,hpair33,hpenultimate,hpair35,h16,h15⟩ :=
    returning_phase29_ten_phase35_terminal Q h hhead29
  exact ⟨h27,h31,hheads,hinterior,hpair33,hpenultimate,hpair35,h16,h15,
    (returning_phase37_forty_terminal_trace Q h).2⟩

#print axioms returning_phase37_forty_terminal_trace
#print axioms returning_phase29_ten_phase40_terminal
end UniformCapLeftTailDynamics
