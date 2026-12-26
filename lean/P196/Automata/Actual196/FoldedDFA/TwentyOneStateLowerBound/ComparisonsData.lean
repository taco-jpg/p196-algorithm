import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Negatives
import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.ShortExtension19

/-! Saved76 comparison rows; certificate SHA256 171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12. Ordinary centers doubled exactly once. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false

structure SelectedComparison where
  positivePrefix : List Nat
  negativePrefix : List Nat
  suffix : List Nat
  center : Option Nat
  negativeIndex : Fin 74

def evidencePositiveWords : List Word :=
  positiveWords TwentyStateLowerBound.certificate ++
    ActualPositiveSamples.ShortExtension19.newWords

def savedComparisons : List SelectedComparison := [
  ⟨[2, 15, 3], [6, 13], [2], none, ⟨0, by decide⟩⟩,
  ⟨[6, 13], [2, 15], [], none, ⟨1, by decide⟩⟩,
  ⟨[1, 7, 11], [6, 13], [10], none, ⟨2, by decide⟩⟩,
  ⟨[6, 13], [1, 7], [], none, ⟨3, by decide⟩⟩,
  ⟨[6, 13], [10, 6], [], none, ⟨4, by decide⟩⟩,
  ⟨[6, 13], [10], [], none, ⟨5, by decide⟩⟩,
  ⟨[6, 13], [18], [], none, ⟨6, by decide⟩⟩,
  ⟨[], [6, 13], [7], some 18, ⟨7, by decide⟩⟩,
  ⟨[6, 13], [9, 3], [], none, ⟨8, by decide⟩⟩,
  ⟨[6, 13], [9], [], none, ⟨9, by decide⟩⟩,
  ⟨[6, 13], [18, 7], [], none, ⟨10, by decide⟩⟩,
  ⟨[6, 13], [4], [], none, ⟨11, by decide⟩⟩,
  ⟨[6, 13], [6], [], none, ⟨12, by decide⟩⟩,
  ⟨[6, 13], [7], [], none, ⟨13, by decide⟩⟩,
  ⟨[6, 13], [15], [], none, ⟨14, by decide⟩⟩,
  ⟨[6, 13], [1], [], none, ⟨15, by decide⟩⟩,
  ⟨[6, 13], [10, 6, 14], [], none, ⟨16, by decide⟩⟩,
  ⟨[9, 16], [6, 13], [7], none, ⟨17, by decide⟩⟩,
  ⟨[6, 13], [5], [], none, ⟨18, by decide⟩⟩,
  ⟨[2, 15, 3], [4, 11], [2], none, ⟨19, by decide⟩⟩,
  ⟨[2, 15], [4, 11], [3, 2], none, ⟨20, by decide⟩⟩,
  ⟨[1, 7, 11], [4, 11], [10], none, ⟨21, by decide⟩⟩,
  ⟨[1, 7], [4, 11], [11, 10], none, ⟨22, by decide⟩⟩,
  ⟨[10, 6], [4, 11], [14], some 14, ⟨23, by decide⟩⟩,
  ⟨[4, 11], [10], [], some 14, ⟨24, by decide⟩⟩,
  ⟨[4, 11], [18], [], some 14, ⟨25, by decide⟩⟩,
  ⟨[4, 11], [], [], some 14, ⟨26, by decide⟩⟩,
  ⟨[9, 3], [4, 11], [], some 10, ⟨27, by decide⟩⟩,
  ⟨[9], [4, 11], [3], some 10, ⟨28, by decide⟩⟩,
  ⟨[18, 7], [4, 11], [], some 0, ⟨29, by decide⟩⟩,
  ⟨[4, 11], [4], [], some 14, ⟨30, by decide⟩⟩,
  ⟨[6], [4, 11], [13], none, ⟨31, by decide⟩⟩,
  ⟨[4, 11], [7], [], some 14, ⟨32, by decide⟩⟩,
  ⟨[4, 11], [15], [], some 14, ⟨33, by decide⟩⟩,
  ⟨[4, 11], [1], [], some 14, ⟨34, by decide⟩⟩,
  ⟨[4, 11], [9, 16], [], some 14, ⟨35, by decide⟩⟩,
  ⟨[4, 11], [5], [], some 14, ⟨36, by decide⟩⟩,
  ⟨[2, 15, 3, 2], [4, 11], [], none, ⟨37, by decide⟩⟩,
  ⟨[2, 15, 3], [13], [2], none, ⟨38, by decide⟩⟩,
  ⟨[2, 15], [13], [3, 2], none, ⟨39, by decide⟩⟩,
  ⟨[1, 7, 11], [13], [10], none, ⟨40, by decide⟩⟩,
  ⟨[13], [1, 7], [7], none, ⟨41, by decide⟩⟩,
  ⟨[10, 6], [13], [14], some 14, ⟨42, by decide⟩⟩,
  ⟨[10], [13], [6, 14], some 14, ⟨43, by decide⟩⟩,
  ⟨[13], [18], [7], none, ⟨10, by decide⟩⟩,
  ⟨[13], [], [7], none, ⟨13, by decide⟩⟩,
  ⟨[13], [9, 3], [7], none, ⟨44, by decide⟩⟩,
  ⟨[13], [9], [7], none, ⟨45, by decide⟩⟩,
  ⟨[18, 7], [13], [], some 0, ⟨46, by decide⟩⟩,
  ⟨[13], [4], [7], none, ⟨47, by decide⟩⟩,
  ⟨[13], [6], [7], none, ⟨48, by decide⟩⟩,
  ⟨[13], [7], [7], none, ⟨49, by decide⟩⟩,
  ⟨[15], [13], [], some 16, ⟨50, by decide⟩⟩,
  ⟨[13], [1], [7], none, ⟨3, by decide⟩⟩,
  ⟨[10, 6, 14], [13], [], some 14, ⟨51, by decide⟩⟩,
  ⟨[13], [5], [7], none, ⟨52, by decide⟩⟩,
  ⟨[2, 15, 3, 2], [13], [], none, ⟨53, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [2, 15, 3], [], some 4, ⟨54, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [2, 15], [], some 4, ⟨55, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [1, 7, 11], [], some 4, ⟨56, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [1, 7], [], some 4, ⟨57, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [10, 6], [], some 4, ⟨58, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [10], [], some 4, ⟨59, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [18], [], some 4, ⟨60, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [], [], some 4, ⟨61, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [9, 3], [], some 4, ⟨62, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [9], [], some 4, ⟨63, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [4], [], some 4, ⟨64, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [6], [], some 4, ⟨65, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [7], [], some 4, ⟨66, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [15], [], some 4, ⟨67, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [1], [], some 4, ⟨68, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [4, 11], [], some 4, ⟨69, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [9, 16], [], some 4, ⟨70, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [5], [], some 4, ⟨71, by decide⟩⟩,
  ⟨[6, 10, 4, 4, 6], [6, 13], [], some 4, ⟨72, by decide⟩⟩
]

def comparison (i : Fin 76) : SelectedComparison :=
  savedComparisons.getD i.val ⟨[], [], [], none, ⟨0, by decide⟩⟩

def positiveCompletion (r : SelectedComparison) : Word :=
  ⟨r.positivePrefix ++ r.suffix, r.center⟩

def negativeCompletion (r : SelectedComparison) : Word :=
  ⟨r.negativePrefix ++ r.suffix, r.center⟩

def queryPrefix (q : Fin 4) : List Nat :=
  [[6, 13], [4, 11], [13], [6, 10, 4, 4, 6]].getD q.val []

def forcedAnchor (q : Fin 4) : Fin 20 :=
  ([⟨19, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨10, by decide⟩] : List (Fin 20)).getD q.val ⟨0, by decide⟩

def comparisonOtherPrefix (q : Fin 4) (i : Fin 20) : List Nat :=
  if q.val = 3 ∧ i.val = 16 then [4, 11]
  else if q.val = 3 ∧ i.val = 19 then [6, 13]
  else TwentyStateLowerBound.certificate.«prefix» i

def selectedRows : List (List (Fin 76)) := [
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨0, by decide⟩],
  [⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨0, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩],
  [⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨0, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩],
  [⟨57, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨0, by decide⟩, ⟨67, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨75, by decide⟩]
]

def selectedRow (q : Fin 4) (i : Fin 20) : Fin 76 :=
  (selectedRows.getD q.val []).getD i.val ⟨0, by decide⟩

#print axioms comparison
#print axioms selectedRow
end Agent104.DFASafety.TwentyOneStateLowerBound
