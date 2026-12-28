import P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001

/-!
# Four collision cuts from the saved length-five batch31 witness

The saved numeric witness contains 142 physical rows and four logical alias
boundaries at indices 106, 120, 133 and 138. Aliases are not physical steps.
The first 90 rows are the exact already-certified SixCollision segment0 and
are reused through its public forward/layout theorems. Only the remaining
48 forward rows and four terminal negative rows occur in the new checks.

Closed, Safe and acceptance of the supplied root word remain explicit.
The inherited seed prefix is not proved again. No numeric-to-typed DFA
correspondence, invariant existence, or P196 conclusion is asserted.
All new declarations in this packet are UNCOMPILED.
-/
namespace Agent104.DFASafety.NativeRefinements.LengthFive398FourCollisionObstruction0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rootWord : Word := Current398SixCollisionObstruction0001.rootWord

def acceptedWord (i : Fin 4) : Word :=
  match i.val with
  | 0 => ⟨[4, 6, 17, 14, 3, 14, 14, 10, 17, 9, 5, 14, 3, 4, 2, 14, 16, 14, 7, 14, 9, 4, 17, 18, 16, 6], some 0⟩
  | 1 => ⟨[17, 4, 18, 2, 17, 8, 6, 15, 9, 3, 17, 8, 7, 6, 7, 16, 17, 5, 16, 14, 14, 10, 4, 1, 15, 8, 9, 6, 16], some 12⟩
  | 2 => ⟨[8, 8, 3, 4, 7, 6, 7, 11, 9, 9, 5, 7, 8, 7, 14, 10, 8, 11, 4, 0, 7, 7, 0, 5, 8, 8, 14, 14, 6, 3, 10, 16, 16], none⟩
  | _ => ⟨[12, 11, 16, 9, 18, 11, 16, 16, 6, 8, 6, 0, 4, 6, 1, 13, 10, 12, 15, 6, 5, 6, 4, 9, 0, 9, 9, 17, 17, 9, 4, 6, 1, 9], none⟩

def incomingWord (i : Fin 4) : Word :=
  match i.val with
  | 0 => ⟨[4, 6, 12, 4, 8, 9, 6, 6, 17, 9, 5, 14, 3, 4, 2, 14, 16, 14, 7, 14, 9, 4, 17, 18, 16, 6], some 0⟩
  | 1 => ⟨[17, 4, 11, 1, 9, 6, 3, 9, 17, 8, 3, 15, 5, 13, 2, 0, 9, 5, 16, 14, 14, 10, 4, 1, 15, 8, 9, 6, 16], some 12⟩
  | 2 => ⟨[8, 8, 3, 4, 7, 6, 7, 11, 9, 9, 5, 7, 8, 7, 14, 10, 8, 11, 4, 0, 7, 7, 0, 5, 8, 8, 14, 14, 6, 6, 9, 4, 8], none⟩
  | _ => ⟨[12, 11, 17, 9], none⟩

/-- The first new segment starts after the accepted 90-edge supplier. -/
def segmentStart (i : Fin 4) : Word :=
  match i.val with
  | 0 => Current398SixCollisionObstruction0001.acceptedWord 0
  | 1 => incomingWord 0
  | 2 => incomingWord 1
  | _ => incomingWord 2

def segmentTail (i : Fin 4) : List Word :=
  match i.val with
  | 0 => [
      ⟨[16, 17, 7, 0, 10, 10, 9, 8, 2, 13, 16, 17, 14, 2, 0, 6, 3, 3, 6, 8, 10, 17, 0], some 6⟩,
      ⟨[7, 15, 15, 7, 1, 2, 0, 18, 10, 6, 11, 15, 13, 7, 2, 6, 9, 6, 9, 14, 9, 9, 8, 6], none⟩,
      ⟨[15, 11, 11, 15, 2, 4, 1, 17, 1, 14, 3, 12, 7, 15, 4, 12, 18, 13, 9, 8, 9, 9, 17, 12], none⟩,
      ⟨[6, 8, 4, 8, 8, 6, 5, 9, 9, 6, 8, 6, 10, 13, 10, 7, 12, 13, 3, 18, 18, 9, 7, 11], some 6⟩,
      ⟨[12, 16, 8, 16, 16, 12, 10, 18, 18, 12, 16, 13, 1, 8, 1, 16, 5, 7, 8, 17, 17, 9, 16, 2], some 14⟩,
      ⟨[3, 10, 15, 15, 14, 10, 4, 10, 18, 12, 10, 11, 5, 9, 9, 8, 12, 12, 15, 16, 16, 8, 7, 9, 7], none⟩,
      ⟨[7, 1, 12, 12, 10, 1, 10, 1, 18, 6, 2, 3, 11, 18, 18, 17, 5, 6, 12, 14, 13, 17, 14, 18, 14], none⟩,
      ⟨[14, 3, 5, 6, 1, 4, 0, 4, 16, 13, 4, 7, 3, 18, 18, 15, 11, 13, 5, 10, 8, 16, 10, 18, 10], none⟩,
      ⟨[5, 8, 8, 11, 7, 5, 4, 4, 11, 11, 8, 11, 10, 12, 18, 15, 8, 6, 9, 6, 9, 15, 8, 10, 10], some 2⟩,
      ⟨[10, 16, 17, 2, 15, 10, 8, 9, 3, 3, 18, 3, 2, 6, 18, 11, 17, 12, 18, 13, 9, 10, 18, 1, 1], some 6⟩,
      ⟨[1, 8, 15, 10, 8, 7, 9, 17, 12, 6, 12, 12, 5, 8, 15, 11, 10, 11, 12, 13, 4, 1, 10, 10, 2, 7], none⟩,
      ⟨[2, 17, 11, 1, 17, 15, 9, 15, 5, 14, 5, 5, 11, 17, 11, 4, 2, 4, 6, 7, 9, 3, 1, 1, 5, 14], none⟩,
      ⟨[5, 15, 3, 4, 15, 12, 0, 11, 12, 8, 11, 11, 3, 16, 3, 9, 4, 8, 12, 14, 18, 6, 2, 2, 11, 9], none⟩,
      ⟨[11, 10, 7, 9, 11, 5, 2, 3, 5, 18, 3, 3, 8, 12, 7, 18, 8, 17, 5, 10, 17, 13, 4, 5, 3, 0], none⟩,
      ⟨[2, 3, 8, 17, 1, 7, 7, 5, 8, 14, 12, 6, 11, 11, 10, 16, 17, 16, 13, 6, 9, 12, 8, 9, 8, 3], some 0⟩,
      ⟨[4, 6, 17, 14, 3, 14, 14, 10, 17, 9, 5, 14, 3, 4, 2, 14, 16, 14, 7, 14, 9, 4, 17, 18, 16, 6], some 0⟩
    ]
  | 1 => [
      ⟨[8, 13, 4, 9, 16, 18, 12, 13, 14, 9, 12, 8, 7, 8, 5, 9, 14, 9, 16, 8, 9, 10, 15, 18, 13, 13], some 0⟩,
      ⟨[17, 6, 10, 9, 13, 18, 6, 8, 10, 0, 5, 17, 14, 16, 11, 9, 9, 0, 13, 18, 9, 1, 12, 18, 8, 7], some 2⟩,
      ⟨[8, 14, 7, 1, 4, 13, 15, 14, 9, 1, 5, 13, 13, 12, 9, 1, 9, 10, 4, 13, 8, 11, 4, 12, 17, 15, 9], none⟩,
      ⟨[17, 8, 15, 2, 9, 7, 12, 9, 9, 3, 11, 7, 8, 5, 9, 4, 9, 0, 10, 6, 18, 2, 10, 5, 16, 12, 0], none⟩,
      ⟨[8, 16, 14, 8, 11, 16, 10, 2, 9, 13, 5, 9, 15, 13, 14, 13, 13, 9, 1, 7, 15, 11, 3, 6, 12, 10, 3], some 0⟩,
      ⟨[17, 13, 9, 18, 3, 14, 1, 6, 9, 6, 12, 9, 11, 8, 10, 8, 7, 9, 3, 15, 11, 3, 7, 13, 5, 1, 7], some 0⟩,
      ⟨[8, 12, 4, 9, 12, 8, 6, 7, 15, 15, 9, 3, 2, 10, 9, 9, 15, 16, 12, 9, 8, 5, 10, 11, 9, 6, 8, 7], none⟩,
      ⟨[17, 4, 10, 9, 4, 17, 12, 15, 11, 11, 9, 7, 5, 1, 0, 0, 12, 14, 5, 9, 17, 11, 1, 3, 9, 13, 16, 14], none⟩,
      ⟨[8, 12, 5, 0, 14, 12, 11, 9, 8, 4, 1, 17, 12, 6, 1, 0, 3, 8, 10, 15, 7, 10, 3, 4, 13, 3, 11, 12], some 10⟩,
      ⟨[17, 4, 11, 1, 9, 6, 3, 9, 17, 8, 3, 15, 5, 13, 2, 0, 6, 17, 1, 11, 16, 0, 7, 9, 6, 8, 3, 6], some 2⟩,
      ⟨[8, 12, 6, 3, 10, 15, 9, 13, 7, 16, 11, 9, 11, 9, 6, 2, 6, 14, 9, 3, 9, 7, 7, 16, 15, 14, 11, 9, 8], none⟩,
      ⟨[17, 4, 13, 7, 1, 12, 0, 7, 16, 13, 4, 0, 3, 9, 13, 4, 13, 8, 9, 7, 18, 14, 15, 13, 12, 10, 3, 9, 17], none⟩,
      ⟨[8, 12, 8, 11, 8, 4, 3, 7, 14, 11, 8, 4, 3, 13, 3, 8, 8, 12, 17, 16, 16, 14, 11, 10, 7, 4, 4, 13, 7], some 16⟩,
      ⟨[17, 4, 18, 2, 17, 8, 6, 15, 9, 3, 17, 8, 7, 6, 7, 16, 17, 5, 16, 14, 14, 10, 4, 1, 15, 8, 9, 6, 16], some 12⟩
    ]
  | 2 => [
      ⟨[8, 12, 6, 3, 10, 15, 9, 13, 7, 16, 11, 9, 11, 9, 6, 2, 9, 14, 12, 12, 10, 6, 5, 5, 7, 14, 17, 15, 13, 10], none⟩,
      ⟨[17, 4, 13, 7, 1, 12, 0, 7, 16, 13, 4, 0, 3, 9, 13, 5, 9, 9, 6, 6, 1, 13, 10, 10, 15, 9, 16, 12, 8, 2], none⟩,
      ⟨[8, 12, 8, 11, 8, 4, 3, 7, 14, 11, 8, 4, 3, 13, 3, 9, 14, 18, 15, 12, 7, 5, 5, 2, 7, 6, 7, 10, 11, 10], some 4⟩,
      ⟨[17, 4, 18, 2, 17, 8, 6, 15, 9, 3, 17, 8, 7, 6, 8, 9, 9, 18, 12, 5, 15, 10, 10, 4, 14, 12, 15, 1, 4, 1], some 10⟩,
      ⟨[8, 12, 13, 11, 10, 16, 14, 12, 5, 13, 11, 16, 15, 13, 14, 18, 9, 8, 12, 8, 11, 7, 2, 5, 9, 8, 9, 7, 5, 5, 2], none⟩,
      ⟨[17, 5, 8, 4, 2, 14, 10, 5, 12, 7, 4, 14, 12, 8, 10, 17, 9, 18, 4, 18, 2, 15, 4, 10, 18, 16, 18, 14, 10, 10, 4], none⟩,
      ⟨[8, 13, 13, 12, 6, 7, 6, 6, 8, 10, 11, 9, 8, 11, 9, 9, 8, 9, 13, 13, 11, 8, 10, 5, 10, 16, 16, 14, 6, 2, 5], some 8⟩,
      ⟨[17, 7, 8, 5, 13, 14, 12, 12, 17, 1, 3, 9, 18, 2, 9, 9, 18, 9, 7, 8, 3, 18, 0, 12, 1, 14, 14, 9, 13, 4, 10], some 16⟩,
      ⟨[8, 15, 15, 13, 9, 9, 8, 6, 11, 9, 4, 13, 8, 11, 12, 9, 8, 8, 17, 15, 11, 12, 9, 3, 4, 6, 10, 5, 4, 8, 5, 8], none⟩,
      ⟨[17, 11, 12, 7, 9, 9, 17, 13, 2, 9, 10, 6, 18, 3, 5, 9, 17, 17, 15, 12, 4, 5, 9, 7, 8, 13, 0, 11, 8, 16, 10, 16], none⟩,
      ⟨[8, 10, 5, 10, 17, 9, 7, 12, 6, 12, 0, 7, 15, 12, 8, 15, 7, 16, 14, 9, 7, 9, 14, 16, 15, 12, 4, 2, 10, 15, 8, 8], some 14⟩,
      ⟨[17, 0, 12, 1, 15, 9, 16, 4, 14, 4, 1, 15, 11, 5, 18, 10, 16, 13, 9, 9, 16, 9, 9, 14, 12, 5, 9, 5, 1, 11, 17, 17], some 8⟩,
      ⟨[8, 8, 3, 4, 7, 6, 7, 11, 9, 9, 5, 7, 8, 7, 14, 10, 8, 11, 4, 0, 7, 7, 0, 5, 8, 8, 14, 14, 6, 3, 10, 16, 16], none⟩
    ]
  | _ => [
      ⟨[16, 16, 6, 8, 14, 12, 15, 2, 9, 9, 11, 14, 16, 15, 9, 1, 18, 2, 9, 0, 14, 14, 0, 10, 16, 17, 9, 9, 13, 12, 18, 8, 16], none⟩,
      ⟨[7, 14, 13, 14, 13, 8, 9, 8, 12, 9, 1, 7, 12, 13, 5, 11, 10, 11, 11, 9, 5, 10, 5, 1, 8, 15, 8, 0, 4, 7, 12, 17, 15], some 14⟩,
      ⟨[15, 9, 8, 10, 7, 17, 18, 17, 4, 9, 3, 15, 5, 7, 12, 3, 2, 4, 3, 9, 12, 0, 11, 2, 17, 10, 17, 0, 8, 15, 5, 16, 12], some 10⟩,
      ⟨[6, 5, 18, 9, 8, 15, 17, 17, 12, 13, 12, 9, 11, 12, 10, 6, 5, 6, 7, 13, 2, 3, 2, 4, 10, 9, 9, 8, 8, 14, 11, 12, 10, 4], none⟩,
      ⟨[12, 11, 16, 9, 18, 11, 16, 16, 6, 8, 6, 0, 4, 6, 1, 13, 10, 12, 15, 6, 5, 6, 4, 9, 0, 9, 9, 17, 17, 9, 4, 6, 1, 9], none⟩
    ]

def negativeTail : List Word :=
  [
    ⟨[3, 5, 10, 8], some 0⟩,
    ⟨[6, 11, 0, 17], some 0⟩,
    ⟨[13, 2, 2, 14], some 2⟩,
    ⟨[4, 6, 4, 7, 7], none⟩
  ]

/-- Exactly the 16 + 14 + 13 + 5 newly supplied forward rows. -/
theorem forward_segments_checked :
    ∀ i : Fin 4, checkForwardChain (segmentStart i) (segmentTail i) = true := by
  decide +kernel

/-- Center options are identical across each logical alias; the accepted
side is a member of its exact preceding physical segment. -/
theorem splice_layout_checked :
    (∀ i : Fin 4, (acceptedWord i).center = (incomingWord i).center) ∧
    (∀ i : Fin 4, acceptedWord i ∈ segmentStart i :: segmentTail i) := by
  constructor <;> decide +kernel

/-- Four new physical steps end at the direct-Bad word [4,6,4,7,7]/none. -/
theorem negative_chain_checked :
    checkBadChain (incomingWord 3) negativeTail = true := by
  decide +kernel

/-- A closed safe DFA accepting the explicit root must assign different
acceptance values at some one of the four saved logical alias boundaries. -/
theorem root_word_requires_acceptance_cut {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :
    ∃ i : Fin 4, M.accepts (acceptedWord i) ∧
      ¬ M.accepts (incomingWord i) := by
  letI (w : Word) : Decidable (M.accepts w) :=
    inferInstanceAs (Decidable
      (M.final (M.run M.start w.pairs) w.center = true))
  have hprefix : M.accepts (segmentStart 0) :=
    forwardChain_accepted M hc
      (Current398SixCollisionObstruction0001.segmentStart 0)
      (Current398SixCollisionObstruction0001.segmentTail 0)
      (Current398SixCollisionObstruction0001.forward_segments_checked 0)
      hroot (Current398SixCollisionObstruction0001.acceptedWord 0)
      (Current398SixCollisionObstruction0001.splice_layout_checked.2 0)
  let propagate : ∀ i : Fin 4, M.accepts (segmentStart i) →
      M.accepts (acceptedWord i) :=
    fun i ha =>
      forwardChain_accepted M hc (segmentStart i) (segmentTail i)
        (forward_segments_checked i) ha (acceptedWord i)
        (splice_layout_checked.2 i)
  have hnegative : ¬ M.accepts (incomingWord 3) :=
    badChain_rejected M hc hs (incomingWord 3) negativeTail
      negative_chain_checked
  have ha0 : M.accepts (acceptedWord 0) := propagate 0 hprefix
  exact
    if hb0 : M.accepts (incomingWord 0) then
      let ha1 : M.accepts (acceptedWord 1) := propagate 1 hb0
      if hb1 : M.accepts (incomingWord 1) then
        let ha2 : M.accepts (acceptedWord 2) := propagate 2 hb1
        if hb2 : M.accepts (incomingWord 2) then
          let ha3 : M.accepts (acceptedWord 3) := propagate 3 hb2
          ⟨3, ha3, hnegative⟩
        else ⟨2, ha2, hb2⟩
      else ⟨1, ha1, hb1⟩
    else ⟨0, ha0, hb0⟩

/-- The acceptance cut forces a run-state inequality because the exact
optional center is preserved at each of the four boundaries. -/
theorem root_word_requires_state_separation {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :
    ∃ i : Fin 4,
      M.run M.start (acceptedWord i).pairs ≠
        M.run M.start (incomingWord i).pairs := by
  obtain ⟨i, ha, hn⟩ := root_word_requires_acceptance_cut M hc hs hroot
  refine ⟨i, ?_⟩
  exact common_suffix_distinguishes M (acceptedWord i).pairs
    (incomingWord i).pairs [] (acceptedWord i).center
    (by simpa only [List.append_nil] using ha)
    (by simpa only [List.append_nil, splice_layout_checked.1 i] using hn)

#print axioms forward_segments_checked
#print axioms splice_layout_checked
#print axioms negative_chain_checked
#print axioms root_word_requires_acceptance_cut
#print axioms root_word_requires_state_separation
end Agent104.DFASafety.NativeRefinements.LengthFive398FourCollisionObstruction0001
