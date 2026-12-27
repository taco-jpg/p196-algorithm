import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/- Exact computational diagnosis for the current 40-state candidate.
   The two listed identifications are quotient equalities in that candidate,
   not an actual seed-to-Bad physical trajectory. No theorem is asserted. -/
namespace Agent104.DFASafety.NativeRefinements.JointInitialSymbolsConflictData0001
open Agent107.FoldedTransducer

def stateCount : Nat := 40
def closureViolationCount : Nat := 928
def protectedPrefixes : List (List Nat) := [[], [7], [15]]
def initialWords : List Word := [⟨[7], some 18⟩, ⟨[15], some 16⟩, ⟨[6,13], none⟩]
def remainingInput : Word := ⟨[1,12,7], none⟩
def remainingOutput : Word := ⟨[3,4,15], none⟩
def rejectedWord : Word := ⟨[4], none⟩
def quotientAliases : List (List Nat × List Nat) := [([6,13], [1,12,7]), ([3,4,15], [4])]
def quotientAliasStates : List Nat := [21, 3]

end Agent104.DFASafety.NativeRefinements.JointInitialSymbolsConflictData0001
