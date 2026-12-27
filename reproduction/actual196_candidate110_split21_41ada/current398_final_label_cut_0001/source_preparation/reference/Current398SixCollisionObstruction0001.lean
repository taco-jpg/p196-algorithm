import P196.FoldedDFAMonitor.NativeRefinements.LengthFive398Refinement0001

/-!
# Six exact collision cuts for the rejected current398 batch9 witness

The literal words come from saved batch9 44511ab1, with 163 implication rows.
The six alias boundaries are not physical transitions. The new finite checks
below verify the six contiguous forward segments, totalling 157 rows, through
the existing canonical Core checkForwardChain predicate.

The final six-step negative certificate and last-pair separation theorem are
reused from LengthFive398Refinement0001, not copied or recomputed here.
That supplier and this source remain uncompiled; no accepted object is assumed.

Acceptance of rootWord is an explicit premise. The separate existing
TwentyStateLowerBound positive supplier can connect the original seed to this
word once its exact accepted object custody is available. This module does not
re-prove that seed chain and does not import its unavailable object.

The conclusion is a necessary disjunction for arbitrary Closed, Safe DFAs.
It asserts neither a successful invariant nor the impossibility of all DFAs.
-/
namespace Agent104.DFASafety.NativeRefinements.Current398SixCollisionObstruction0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rootWord : Word := ⟨[2, 15, 3, 2], none⟩

def acceptedWord (i : Fin 6) : Word :=
  match i.val with
  | 0 => ⟨[8, 8, 13, 9, 14, 14, 14, 3, 11, 6, 8, 8, 17, 0, 10, 2, 11, 11, 2, 14, 4, 18, 9], some 12⟩
  | 1 => ⟨[13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 15, 10, 8, 1, 4, 16, 4], none⟩
  | 2 => ⟨[8, 9, 4, 6, 6, 5, 7, 11, 9, 10, 10, 8, 6, 2, 5, 7], none⟩
  | 3 => ⟨[7, 16, 15, 13, 17, 7, 12, 6, 5, 5, 8, 12, 10, 5, 6, 14], none⟩
  | 4 => ⟨[4, 5, 5, 10, 12, 12, 5, 16, 8, 10, 10, 7, 8, 11, 9, 6, 14, 15, 10, 10, 9, 11, 8], none⟩
  | _ => ⟨[8, 9, 3, 4, 8, 8, 7, 14, 15, 11, 11, 8, 9, 16, 11, 7, 5, 0, 8], some 16⟩

def incomingWord (i : Fin 6) : Word :=
  match i.val with
  | 0 => ⟨[8, 8, 3, 5, 10, 11, 4, 2, 6, 11, 16, 4, 6, 9, 12, 18, 9], some 12⟩
  | 1 => ⟨[13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 4], none⟩
  | 2 => ⟨[8, 9, 3, 4, 8, 8, 14, 2, 5, 7], none⟩
  | 3 => ⟨[7, 16, 17, 16, 13, 9, 4, 6, 8, 9, 17, 7, 12, 6, 5, 5, 8, 12, 10, 5, 6, 14], none⟩
  | 4 => ⟨[4, 5, 5, 10, 12, 12, 5, 16, 7, 6, 6, 7, 10, 10, 9, 11, 8], none⟩
  | _ => ⟨[8, 9, 0, 15, 5, 0, 8], some 16⟩

def segmentStart (i : Fin 6) : Word :=
  match i.val with
  | 0 => rootWord
  | 1 => incomingWord 0
  | 2 => incomingWord 1
  | 3 => incomingWord 2
  | 4 => incomingWord 3
  | _ => incomingWord 4

def segmentTail (i : Fin 6) : List Word :=
  match i.val with
  | 0 => [
      ⟨[5, 10, 7, 4], none⟩,
      ⟨[11, 0, 15, 8], none⟩,
      ⟨[2, 2, 6, 14], some 16⟩,
      ⟨[4, 4, 13, 9], some 14⟩,
      ⟨[8, 9, 7, 0], some 10⟩,
      ⟨[16, 18, 14, 1], some 0⟩,
      ⟨[7, 16, 14, 6, 1], none⟩,
      ⟨[15, 13, 9, 13, 2], none⟩,
      ⟨[6, 10, 4, 4, 6], some 4⟩,
      ⟨[13, 0, 9, 8, 12], some 8⟩,
      ⟨[4, 4, 9, 17, 11, 11], none⟩,
      ⟨[8, 9, 9, 15, 4, 4], none⟩,
      ⟨[17, 9, 9, 10, 9, 8], none⟩,
      ⟨[8, 8, 0, 1, 0, 18], some 16⟩,
      ⟨[16, 16, 0, 2, 1, 17], some 14⟩,
      ⟨[7, 14, 7, 2, 3, 9, 13], none⟩,
      ⟨[15, 8, 15, 4, 7, 9, 7], none⟩,
      ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩,
      ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩,
      ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩,
      ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩,
      ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩,
      ⟨[7, 14, 11, 8, 10, 15, 11, 9], some 14⟩,
      ⟨[15, 9, 3, 18, 1, 12, 4, 0], some 10⟩,
      ⟨[6, 5, 13, 12, 10, 4, 7, 4, 1], none⟩,
      ⟨[12, 11, 7, 6, 1, 9, 14, 8, 2], none⟩,
      ⟨[3, 5, 9, 13, 7, 11, 4, 13, 10], some 4⟩,
      ⟨[6, 11, 9, 6, 16, 2, 10, 7, 1], some 10⟩,
      ⟨[13, 2, 9, 14, 12, 6, 0, 15, 3], some 0⟩,
      ⟨[4, 6, 12, 4, 8, 9, 6, 6, 9, 3], none⟩,
      ⟨[8, 13, 4, 9, 16, 18, 12, 12, 18, 6], none⟩,
      ⟨[17, 6, 10, 9, 13, 18, 6, 6, 17, 13], none⟩,
      ⟨[8, 14, 7, 1, 4, 13, 15, 12, 14, 12], some 8⟩,
      ⟨[17, 8, 15, 2, 9, 7, 12, 6, 10, 5], some 18⟩,
      ⟨[8, 16, 14, 8, 11, 16, 10, 9, 7, 6, 14], none⟩,
      ⟨[17, 13, 9, 18, 3, 14, 1, 9, 15, 13, 9], none⟩,
      ⟨[8, 12, 4, 9, 12, 8, 6, 11, 5, 10, 4], some 0⟩,
      ⟨[17, 4, 10, 9, 4, 17, 13, 2, 12, 0, 9], some 0⟩,
      ⟨[8, 12, 5, 0, 14, 12, 12, 6, 5, 3, 9, 9], none⟩,
      ⟨[17, 4, 11, 1, 9, 6, 5, 13, 10, 6, 18, 18], none⟩,
      ⟨[8, 12, 6, 3, 10, 15, 11, 9, 5, 7, 15, 18], some 18⟩,
      ⟨[17, 4, 13, 7, 1, 12, 3, 9, 11, 15, 11, 18], some 18⟩,
      ⟨[8, 12, 8, 11, 8, 4, 6, 13, 1, 8, 8, 11, 18], none⟩,
      ⟨[17, 4, 18, 2, 17, 8, 13, 6, 3, 16, 17, 3, 18], none⟩,
      ⟨[8, 12, 13, 11, 10, 16, 12, 10, 9, 10, 15, 11, 12], some 18⟩,
      ⟨[17, 5, 8, 4, 2, 14, 6, 2, 0, 2, 12, 4, 6], some 18⟩,
      ⟨[8, 13, 13, 12, 6, 7, 11, 8, 2, 2, 5, 7, 10, 15], none⟩,
      ⟨[17, 7, 8, 5, 13, 15, 2, 17, 4, 4, 10, 15, 1, 12], none⟩,
      ⟨[8, 15, 15, 13, 9, 10, 8, 10, 12, 8, 5, 7, 7, 4], some 6⟩,
      ⟨[17, 11, 12, 8, 0, 1, 18, 1, 5, 17, 10, 14, 14, 8], some 12⟩,
      ⟨[8, 10, 5, 11, 8, 1, 10, 10, 6, 13, 9, 6, 10, 13, 11], none⟩,
      ⟨[17, 0, 12, 2, 17, 3, 1, 1, 14, 6, 9, 14, 1, 8, 4], none⟩,
      ⟨[8, 8, 3, 5, 10, 11, 4, 2, 6, 11, 16, 4, 6, 9, 12], some 8⟩,
      ⟨[16, 16, 6, 11, 1, 3, 9, 4, 13, 3, 13, 9, 13, 9, 4], some 18⟩,
      ⟨[7, 14, 13, 8, 3, 4, 12, 13, 8, 7, 7, 4, 4, 3, 14, 13], none⟩,
      ⟨[15, 9, 7, 17, 6, 9, 5, 7, 17, 14, 14, 8, 8, 7, 9, 8], none⟩,
      ⟨[6, 5, 17, 15, 14, 15, 14, 12, 15, 13, 10, 13, 16, 15, 16, 17], some 16⟩,
      ⟨[12, 11, 15, 12, 10, 12, 10, 6, 12, 8, 2, 8, 14, 12, 14, 16], some 14⟩,
      ⟨[3, 5, 8, 9, 4, 4, 4, 7, 9, 11, 10, 10, 13, 8, 8, 12, 12], none⟩,
      ⟨[6, 10, 16, 18, 8, 8, 8, 15, 9, 3, 2, 2, 7, 17, 17, 5, 6], none⟩,
      ⟨[13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 15, 15, 15, 11, 12], none⟩,
      ⟨[4, 5, 6, 13, 16, 15, 15, 9, 0, 17, 11, 8, 10, 12, 12, 8, 5], some 6⟩,
      ⟨[8, 10, 13, 7, 14, 12, 11, 9, 2, 15, 3, 18, 1, 6, 5, 17, 10], some 12⟩,
      ⟨[17, 1, 7, 16, 9, 6, 3, 9, 6, 10, 8, 16, 3, 12, 11, 15, 2], some 6⟩,
      ⟨[8, 9, 8, 14, 6, 16, 9, 12, 15, 7, 9, 15, 10, 6, 5, 8, 8, 8], none⟩,
      ⟨[16, 18, 17, 8, 14, 13, 0, 6, 11, 16, 9, 11, 1, 13, 10, 16, 16, 16], none⟩,
      ⟨[7, 16, 17, 16, 13, 9, 4, 6, 8, 9, 7, 2, 3, 5, 5, 8, 14, 14], some 14⟩,
      ⟨[15, 13, 16, 14, 7, 9, 9, 12, 16, 18, 14, 4, 6, 10, 10, 17, 9, 10], some 10⟩,
      ⟨[6, 10, 11, 12, 12, 17, 9, 2, 10, 16, 14, 9, 10, 7, 2, 9, 8, 1, 2], none⟩,
      ⟨[13, 1, 4, 6, 6, 15, 9, 6, 1, 14, 10, 0, 1, 15, 4, 18, 16, 2, 4], none⟩,
      ⟨[4, 5, 5, 10, 12, 12, 5, 16, 7, 6, 6, 1, 1, 7, 10, 13, 16, 9, 6], some 8⟩,
      ⟨[8, 10, 11, 1, 6, 5, 12, 12, 15, 12, 12, 2, 2, 15, 1, 8, 13, 9, 13], some 16⟩,
      ⟨[17, 1, 3, 3, 12, 11, 5, 6, 12, 6, 5, 5, 5, 10, 3, 17, 7, 0, 8], some 14⟩,
      ⟨[8, 9, 4, 6, 6, 5, 7, 11, 9, 9, 11, 10, 10, 6, 4, 11, 15, 7, 8, 13], none⟩,
      ⟨[16, 18, 8, 12, 12, 10, 15, 3, 0, 0, 4, 2, 1, 13, 9, 3, 11, 15, 17, 7], none⟩,
      ⟨[7, 16, 17, 11, 6, 4, 7, 9, 3, 0, 4, 6, 3, 5, 3, 13, 5, 8, 14, 15], some 14⟩,
      ⟨[15, 13, 16, 3, 13, 8, 14, 18, 6, 0, 8, 12, 6, 10, 7, 6, 11, 17, 9, 12], some 10⟩,
      ⟨[6, 10, 11, 10, 7, 12, 13, 14, 15, 6, 8, 11, 9, 7, 8, 13, 8, 10, 8, 3, 4], none⟩,
      ⟨[13, 1, 4, 1, 16, 5, 8, 10, 11, 13, 17, 2, 9, 15, 17, 6, 18, 0, 17, 6, 8], none⟩,
      ⟨[4, 5, 5, 5, 8, 12, 13, 9, 3, 6, 12, 10, 12, 5, 14, 14, 15, 9, 8, 14, 14], some 16⟩,
      ⟨[8, 10, 10, 10, 17, 5, 7, 9, 7, 13, 5, 2, 5, 12, 9, 10, 11, 9, 18, 9, 10], some 14⟩,
      ⟨[17, 1, 2, 2, 15, 11, 14, 18, 15, 6, 11, 4, 11, 5, 0, 2, 4, 0, 18, 0, 2], some 10⟩,
      ⟨[8, 9, 3, 4, 8, 8, 7, 14, 15, 12, 8, 6, 6, 7, 5, 2, 6, 4, 9, 9, 2, 3], none⟩,
      ⟨[16, 18, 6, 8, 16, 16, 15, 9, 12, 5, 17, 12, 12, 14, 10, 4, 12, 8, 18, 18, 4, 6], none⟩,
      ⟨[7, 16, 15, 14, 15, 14, 13, 6, 3, 8, 13, 11, 6, 8, 6, 5, 7, 11, 17, 18, 13, 10], some 12⟩,
      ⟨[15, 13, 12, 10, 12, 10, 7, 13, 6, 17, 7, 3, 13, 16, 12, 10, 15, 3, 16, 18, 8, 2], some 6⟩,
      ⟨[6, 10, 7, 4, 4, 4, 8, 11, 10, 14, 15, 10, 7, 11, 10, 4, 7, 9, 10, 16, 17, 10, 8], none⟩,
      ⟨[13, 0, 15, 8, 8, 8, 17, 3, 2, 10, 12, 1, 16, 3, 1, 9, 15, 9, 1, 14, 16, 1, 17], none⟩,
      ⟨[4, 4, 6, 14, 16, 16, 16, 11, 5, 3, 4, 4, 8, 10, 4, 11, 5, 5, 11, 6, 12, 8, 9], some 16⟩,
      ⟨[8, 8, 13, 9, 14, 14, 14, 3, 11, 6, 8, 8, 17, 0, 10, 2, 11, 11, 2, 14, 4, 18, 9], some 12⟩
    ]
  | 1 => [
      ⟨[16, 16, 6, 11, 1, 3, 9, 4, 13, 3, 13, 9, 13, 9, 5, 18, 0], some 6⟩,
      ⟨[7, 14, 13, 8, 3, 4, 12, 13, 8, 7, 7, 4, 4, 3, 15, 14, 9, 6], none⟩,
      ⟨[15, 9, 7, 17, 6, 9, 5, 7, 17, 14, 14, 8, 8, 7, 11, 9, 9, 13], none⟩,
      ⟨[6, 5, 17, 15, 14, 15, 14, 12, 15, 13, 10, 13, 16, 15, 9, 2, 0, 4], some 8⟩,
      ⟨[12, 11, 15, 12, 10, 12, 10, 6, 12, 8, 2, 8, 14, 11, 9, 5, 0, 8], some 16⟩,
      ⟨[3, 5, 8, 9, 4, 4, 4, 7, 9, 11, 10, 10, 13, 7, 1, 15, 5, 8, 15], none⟩,
      ⟨[6, 10, 16, 18, 8, 8, 8, 15, 9, 3, 2, 2, 7, 15, 3, 10, 11, 17, 11], none⟩,
      ⟨[13, 1, 14, 17, 17, 16, 17, 10, 9, 7, 4, 4, 15, 10, 8, 1, 4, 16, 4], none⟩
    ]
  | 2 => [
      ⟨[4, 5, 6, 13, 16, 15, 15, 9, 0, 17, 11, 8, 8], some 8⟩,
      ⟨[8, 10, 13, 7, 14, 12, 11, 9, 2, 15, 3, 17, 16], some 16⟩,
      ⟨[17, 1, 7, 16, 9, 6, 3, 9, 6, 10, 8, 15, 14], some 14⟩,
      ⟨[8, 9, 8, 14, 6, 16, 9, 12, 15, 7, 9, 14, 11, 10], none⟩,
      ⟨[16, 18, 17, 8, 14, 13, 0, 6, 11, 16, 9, 9, 4, 2], none⟩,
      ⟨[7, 16, 17, 16, 13, 9, 4, 6, 8, 9, 6, 9, 14, 6], some 4⟩,
      ⟨[15, 13, 16, 14, 7, 9, 9, 12, 16, 18, 13, 9, 8, 13], some 8⟩,
      ⟨[6, 10, 11, 12, 12, 17, 9, 2, 10, 16, 13, 3, 18, 12, 12], none⟩,
      ⟨[13, 1, 4, 6, 6, 15, 9, 6, 1, 14, 7, 8, 17, 6, 6], none⟩,
      ⟨[4, 5, 5, 10, 12, 12, 5, 16, 7, 6, 12, 15, 16, 14, 12], some 12⟩,
      ⟨[8, 10, 11, 1, 6, 5, 12, 12, 15, 13, 5, 12, 14, 10, 6], some 6⟩,
      ⟨[17, 1, 3, 3, 12, 11, 5, 6, 12, 7, 12, 5, 10, 1, 13], some 12⟩,
      ⟨[8, 9, 4, 6, 6, 5, 7, 11, 9, 10, 10, 8, 6, 2, 5, 7], none⟩
    ]
  | 3 => [
      ⟨[16, 18, 6, 8, 16, 17, 8, 5, 10, 14], none⟩,
      ⟨[7, 16, 15, 14, 15, 15, 16, 13, 6, 6], some 10⟩,
      ⟨[15, 13, 12, 10, 12, 12, 14, 7, 13, 13], some 0⟩,
      ⟨[6, 10, 7, 4, 4, 6, 8, 12, 11, 8, 4], none⟩,
      ⟨[13, 0, 15, 8, 8, 12, 17, 5, 3, 17, 8], none⟩,
      ⟨[4, 4, 6, 14, 16, 11, 11, 13, 8, 11, 16], some 16⟩,
      ⟨[8, 8, 13, 9, 14, 4, 4, 7, 18, 3, 14], some 14⟩,
      ⟨[16, 17, 7, 0, 9, 9, 8, 15, 16, 8, 9], some 10⟩,
      ⟨[7, 15, 15, 7, 9, 18, 17, 14, 13, 15, 18, 0], none⟩,
      ⟨[15, 11, 11, 16, 9, 17, 16, 10, 8, 12, 17, 1], none⟩,
      ⟨[6, 8, 4, 9, 7, 8, 15, 8, 9, 11, 11, 9], some 2⟩,
      ⟨[12, 16, 8, 18, 14, 17, 10, 18, 9, 3, 3, 9], some 6⟩,
      ⟨[3, 10, 15, 17, 14, 13, 9, 10, 8, 13, 6, 12, 15], none⟩,
      ⟨[7, 1, 12, 16, 10, 8, 0, 1, 18, 6, 14, 5, 12], none⟩,
      ⟨[14, 3, 5, 14, 1, 17, 0, 3, 16, 14, 8, 12, 5], none⟩,
      ⟨[5, 8, 8, 10, 6, 9, 8, 3, 10, 12, 13, 11, 8], some 10⟩,
      ⟨[10, 16, 17, 0, 13, 18, 16, 7, 1, 6, 8, 3, 18], some 0⟩,
      ⟨[1, 8, 15, 8, 4, 13, 16, 14, 8, 7, 14, 11, 12, 9], none⟩,
      ⟨[2, 17, 10, 17, 9, 7, 14, 9, 17, 15, 9, 4, 6, 0], none⟩,
      ⟨[5, 15, 2, 15, 9, 16, 9, 0, 16, 11, 9, 9, 12, 0], none⟩,
      ⟨[11, 10, 6, 11, 0, 13, 9, 2, 13, 4, 0, 0, 5, 1], none⟩,
      ⟨[2, 3, 7, 8, 2, 4, 3, 12, 6, 8, 4, 0, 5, 6], some 2⟩,
      ⟨[4, 6, 14, 16, 4, 8, 7, 4, 13, 16, 8, 0, 10, 12], some 4⟩,
      ⟨[8, 13, 9, 13, 9, 16, 14, 9, 7, 13, 17, 1, 1, 5], some 10⟩,
      ⟨[17, 7, 0, 8, 0, 14, 9, 9, 16, 7, 15, 3, 2, 11], some 0⟩,
      ⟨[8, 15, 7, 8, 8, 5, 5, 0, 7, 14, 13, 9, 5, 4, 2], none⟩,
      ⟨[17, 10, 15, 16, 16, 10, 10, 0, 15, 9, 7, 9, 11, 8, 4], none⟩,
      ⟨[8, 9, 7, 13, 14, 8, 2, 1, 6, 5, 17, 17, 1, 10, 12], some 8⟩,
      ⟨[16, 18, 15, 7, 9, 17, 4, 2, 12, 11, 15, 15, 4, 1, 5], some 18⟩,
      ⟨[7, 16, 15, 13, 17, 7, 12, 6, 5, 5, 8, 12, 10, 5, 6, 14], none⟩
    ]
  | 4 => [
      ⟨[15, 13, 16, 14, 7, 9, 9, 12, 17, 9, 14, 16, 4, 13, 10, 10, 17, 5, 1, 11, 13, 9], none⟩,
      ⟨[6, 10, 11, 12, 12, 17, 9, 2, 11, 8, 5, 12, 11, 8, 5, 2, 9, 13, 6, 3, 6, 4], some 0⟩,
      ⟨[13, 1, 4, 6, 6, 15, 9, 6, 2, 17, 11, 5, 3, 17, 10, 5, 9, 6, 13, 6, 12, 8], some 0⟩,
      ⟨[4, 5, 5, 10, 12, 12, 5, 16, 8, 10, 10, 7, 8, 11, 9, 6, 14, 15, 10, 10, 9, 11, 8], none⟩
    ]
  | _ => [
      ⟨[8, 10, 11, 1, 6, 5, 12, 12, 15, 12, 12, 15, 1, 2, 0, 3, 17], none⟩,
      ⟨[17, 1, 3, 3, 12, 11, 5, 6, 12, 6, 6, 11, 3, 4, 0, 7, 15], none⟩,
      ⟨[8, 9, 4, 6, 6, 5, 7, 11, 9, 9, 12, 8, 5, 7, 4, 7, 13], some 12⟩,
      ⟨[16, 18, 8, 12, 12, 10, 15, 3, 0, 0, 5, 17, 10, 14, 8, 15, 7], some 6⟩,
      ⟨[7, 16, 17, 11, 6, 4, 7, 9, 3, 0, 5, 13, 9, 6, 13, 14, 13, 13], none⟩,
      ⟨[15, 13, 16, 3, 13, 8, 14, 18, 6, 0, 11, 6, 9, 14, 7, 10, 8, 8], none⟩,
      ⟨[6, 10, 11, 10, 7, 12, 13, 14, 15, 6, 2, 8, 16, 4, 12, 8, 9, 16], some 16⟩,
      ⟨[13, 1, 4, 1, 16, 5, 8, 10, 11, 13, 4, 17, 12, 10, 4, 18, 9, 13], some 14⟩,
      ⟨[4, 5, 5, 5, 8, 12, 13, 9, 3, 6, 8, 12, 11, 4, 5, 13, 9, 4, 9], none⟩,
      ⟨[8, 10, 10, 10, 17, 5, 7, 9, 7, 12, 17, 5, 3, 9, 11, 6, 9, 9, 18], none⟩,
      ⟨[17, 1, 2, 2, 15, 11, 14, 18, 15, 5, 15, 11, 7, 9, 2, 14, 9, 9, 17], none⟩,
      ⟨[8, 9, 3, 4, 8, 8, 7, 14, 15, 11, 11, 8, 9, 16, 11, 7, 5, 0, 8], some 16⟩
    ]

/-- New canonical checks of the 157 physical rows before the last alias. -/
theorem forward_segments_checked :
    ∀ i : Fin 6, checkForwardChain (segmentStart i) (segmentTail i) = true := by
  decide +kernel

/-- Alias transfer preserves the optional center, and every segment ends at
the exact corresponding accepted side of the next collision. -/
theorem splice_layout_checked :
    (∀ i : Fin 6, (acceptedWord i).center = (incomingWord i).center) ∧
    (∀ i : Fin 6, acceptedWord i ∈ segmentStart i :: segmentTail i) := by
  constructor <;> decide +kernel

private theorem segment_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (i : Fin 6) (ha : M.accepts (segmentStart i)) :
    M.accepts (acceptedWord i) :=
  forwardChain_accepted M hc (segmentStart i) (segmentTail i)
    (forward_segments_checked i) ha (acceptedWord i) (splice_layout_checked.2 i)

private theorem alias_accepted {N : Nat} (M : DFA N) (i : Fin 6)
    (he : M.run M.start (acceptedWord i).pairs =
      M.run M.start (incomingWord i).pairs)
    (ha : M.accepts (acceptedWord i)) : M.accepts (incomingWord i) := by
  change M.final (M.run M.start (acceptedWord i).pairs) (acceptedWord i).center = true at ha
  change M.final (M.run M.start (incomingWord i).pairs) (incomingWord i).center = true
  rw [← he, ← (splice_layout_checked.1 i)]
  exact ha

private theorem final_accepted_side {N : Nat} (M : DFA N)
    (hc : Closed M) (hroot : M.accepts rootWord)
    (h0 : M.run M.start (acceptedWord 0).pairs = M.run M.start (incomingWord 0).pairs)
    (h1 : M.run M.start (acceptedWord 1).pairs = M.run M.start (incomingWord 1).pairs)
    (h2 : M.run M.start (acceptedWord 2).pairs = M.run M.start (incomingWord 2).pairs)
    (h3 : M.run M.start (acceptedWord 3).pairs = M.run M.start (incomingWord 3).pairs)
    (h4 : M.run M.start (acceptedWord 4).pairs = M.run M.start (incomingWord 4).pairs) :
    M.accepts (acceptedWord 5) := by
  have ha0 := segment_accepted M hc 0 hroot
  have hb0 := alias_accepted M 0 h0 ha0
  have ha1 := segment_accepted M hc 1 hb0
  have hb1 := alias_accepted M 1 h1 ha1
  have ha2 := segment_accepted M hc 2 hb1
  have hb2 := alias_accepted M 2 h2 ha2
  have ha3 := segment_accepted M hc 3 hb2
  have hb3 := alias_accepted M 3 h3 ha3
  have ha4 := segment_accepted M hc 4 hb3
  have hb4 := alias_accepted M 4 h4 ha4
  exact segment_accepted M hc 5 hb4

/-- Every closed safe DFA accepting the supplied positive root must separate
at least one exact pair from the six saved collision boundaries. -/
theorem root_word_requires_separation {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :
    M.run M.start (acceptedWord 0).pairs ≠ M.run M.start (incomingWord 0).pairs ∨
      M.run M.start (acceptedWord 1).pairs ≠ M.run M.start (incomingWord 1).pairs ∨
      M.run M.start (acceptedWord 2).pairs ≠ M.run M.start (incomingWord 2).pairs ∨
      M.run M.start (acceptedWord 3).pairs ≠ M.run M.start (incomingWord 3).pairs ∨
      M.run M.start (acceptedWord 4).pairs ≠ M.run M.start (incomingWord 4).pairs ∨
      M.run M.start (acceptedWord 5).pairs ≠ M.run M.start (incomingWord 5).pairs :=
  if h0 : M.run M.start (acceptedWord 0).pairs = M.run M.start (incomingWord 0).pairs then
    if h1 : M.run M.start (acceptedWord 1).pairs = M.run M.start (incomingWord 1).pairs then
      if h2 : M.run M.start (acceptedWord 2).pairs = M.run M.start (incomingWord 2).pairs then
        if h3 : M.run M.start (acceptedWord 3).pairs = M.run M.start (incomingWord 3).pairs then
          if h4 : M.run M.start (acceptedWord 4).pairs = M.run M.start (incomingWord 4).pairs then
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (LengthFive398Refinement0001.necessary_separation M hc hs
              (final_accepted_side M hc hroot h0 h1 h2 h3 h4))))))
          else Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        else Or.inr (Or.inr (Or.inr (Or.inl h3)))
      else Or.inr (Or.inr (Or.inl h2))
    else Or.inr (Or.inl h1)
  else Or.inl h0

#print axioms forward_segments_checked
#print axioms splice_layout_checked
#print axioms root_word_requires_separation
end Agent104.DFASafety.NativeRefinements.Current398SixCollisionObstruction0001
