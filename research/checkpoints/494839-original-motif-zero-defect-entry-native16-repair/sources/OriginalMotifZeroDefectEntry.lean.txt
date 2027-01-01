import P196.OriginalMotifGeometricValue
import P196.OriginalMotifBaseSafety

/-!
A literal actual196 entry with zero central defect and a complete outgoing
original MotifEdge. This rules out exclusion from entry or one-step closure
alone; it asserts no returning cycle, finite invariant family, or Lychrel result.
The candidate was selected by the first adjacent equal non-nine central
coefficients in an even-width actual row. All public claims below are ordinary
Lean propositions; the finite arithmetic uses kernel decide.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifZeroDefectEntry

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifBaseSafety
open P196.OriginalArithmeticGuard (V)
open P196.OriginalArithmeticGuard.CurrentBadComplement
  (noBadDFA noBadDFA_accepts)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def zeroInput : Frame := ⟨[4,4,9,17,11], [11], [], none⟩
private def zeroOutput : Frame := ⟨[8,9,9,15,4], [4], [], none⟩
private def state00 : State := ⟨0,0,0,-1,true⟩
private def state01 : State := ⟨0,0,1,-1,true⟩
private def state11 : State := ⟨0,1,1,-1,true⟩
private def entryDigits (i : Nat) : Nat :=
  ([3,1,9,8,2,9,2,9,9,0,3,1] : List Nat).getD i 0

private theorem entry_canonical :
    Canonical (Lychrel196.orbit 196 21) entryDigits 12 := by
  have hd : ∀ i : Fin 12, entryDigits i.val ≤ 9 := by decide
  exact ⟨by decide, fun i hi => hd ⟨i,hi⟩, by decide, by decide⟩

private def zeroEdge : MotifEdge zeroInput zeroOutput := by
  have h4a : Transition (initial 0) 4 state00 := by decide
  have h4b : Transition state00 4 state01 := by decide
  have h9 : Transition state01 9 state01 := by decide
  have h17 : Transition state01 17 state11 := by decide
  have h11 : Transition state11 11 state11 := by decide
  have e4a : emit (initial 0) 4 state00.high = 8 := by decide
  have e4b : emit state00 4 state01.high = 9 := by decide
  have e9 : emit state01 9 state01.high = 9 := by decide
  have e17 : emit state01 17 state11.high = 15 := by decide
  have e11 : emit state11 11 state11.high = 4 := by decide
  have hpRaw := PairPath.cons h4a (PairPath.cons h4b
    (PairPath.cons h9 (PairPath.cons h17
      (PairPath.cons h11 (PairPath.nil state11)))))
  have hp : PairPath (initial 0) [4,4,9,17,11] [8,9,9,15,4] state11 := by
    simpa only [e4a,e4b,e9,e17,e11] using hpRaw
  have hl : PairPath state11 [11] [4] state11 := by
    simpa only [e11] using PairPath.cons h11 (PairPath.nil state11)
  exact {
    overflow := 0
    port := state11
    finish := state11
    outLeft := [8,9,9,15,4]
    outMotif := [4]
    outRight := []
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := PairPath.nil state11
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

/-- Literal original-row entry, positive nonempty motifs, original all-exponent
closure and base safety do not exclude zero central defect. The finite full
phase-return hypothesis is deliberately absent. -/
theorem actual196_zero_defect_outgoing_edge :
    ∃ (a b : Frame) (e : MotifEdge a b) (d : Nat → Nat),
      a = (⟨[4,4,9,17,11], [11], [], none⟩ : Frame) ∧
      b = (⟨[8,9,9,15,4], [4], [], none⟩ : Frame) ∧
      Canonical (Lychrel196.orbit 196 21) d 12 ∧
      foldPrefix 12 (columnSum d 12) = a.word 0 ∧
      V (a.word 0) = Lychrel196.orbit 196 22 ∧
      V (a.word 0) = 450822227944 ∧
      e.overflow = 0 ∧
      e.port = (⟨0,1,1,-1,true⟩ : State) ∧
      e.finish = e.port ∧ e.added = 0 ∧
      centralDefect a = 0 ∧ centralDefect b = 0 ∧
      ∀ k : Nat,
        Ready (a.word k) ∧ ¬ FiniteBad (a.word k) ∧
        stepWord (a.word k) = b.word k ∧ ¬ FiniteBad (b.word k) := by
  refine ⟨zeroInput, zeroOutput, zeroEdge, entryDigits,
    rfl, rfl, entry_canonical, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
  have ha : ¬ FiniteBad (zeroInput.word 0) :=
    (noBadDFA_accepts (zeroInput.word 0)).mp (by
      unfold Agent107.FoldedDFA.DFA.accepts
      decide)
  have hb : ¬ FiniteBad (zeroOutput.word 0) :=
    (noBadDFA_accepts (zeroOutput.word 0)).mp (by
      unfold Agent107.FoldedDFA.DFA.accepts
      decide)
  intro k
  have h := motif_edge_sound zeroEdge k
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro bad
    exact ha ((frame_finiteBad_iff_base zeroInput k).mp bad)
  · simpa only [show zeroEdge.added = 0 from rfl, Nat.add_zero] using h.2
  · intro bad
    exact hb ((frame_finiteBad_iff_base zeroOutput k).mp bad)

#print axioms P196.OriginalMotifZeroDefectEntry.actual196_zero_defect_outgoing_edge

end P196.OriginalMotifZeroDefectEntry
