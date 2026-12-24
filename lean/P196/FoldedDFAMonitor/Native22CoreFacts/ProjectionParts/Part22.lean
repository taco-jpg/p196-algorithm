import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part22
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[5, 7, 11], some 14⟩,
  ⟨[5, 7, 11, 10], none⟩,
  ⟨[5, 7, 13], none⟩,
  ⟨[5, 7, 15], some 16⟩,
  ⟨[5, 7, 2], some 10⟩,
  ⟨[5, 7, 2], some 14⟩,
  ⟨[5, 7, 2], some 16⟩,
  ⟨[5, 7, 2], some 18⟩,
  ⟨[5, 7, 3], some 10⟩,
  ⟨[5, 7, 4], some 16⟩,
  ⟨[5, 8], some 0⟩,
  ⟨[5, 8], some 10⟩,
  ⟨[5, 8], some 14⟩,
  ⟨[5, 8], some 16⟩,
  ⟨[5, 8], some 18⟩,
  ⟨[5, 8], none⟩,
  ⟨[5, 8, 11], some 14⟩,
  ⟨[5, 8, 13], none⟩,
  ⟨[5, 8, 7], some 18⟩,
  ⟨[5, 9], some 0⟩,
  ⟨[5, 9], some 4⟩,
  ⟨[5, 9], some 10⟩,
  ⟨[5, 9], some 14⟩,
  ⟨[5, 9], some 16⟩,
  ⟨[5, 9], some 18⟩,
  ⟨[5, 9], none⟩,
  ⟨[5, 9, 10], none⟩,
  ⟨[5, 9, 11], some 14⟩,
  ⟨[5, 9, 13], none⟩,
  ⟨[5, 9, 3], some 10⟩,
  ⟨[5, 9, 3], some 14⟩,
  ⟨[5, 9, 3], some 16⟩,
  ⟨[5, 9, 3], some 18⟩,
  ⟨[5, 9, 3], none⟩,
  ⟨[5, 9, 6], some 14⟩,
  ⟨[5, 9, 7], some 18⟩,
  ⟨[5, 9, 9], some 14⟩,
  ⟨[5], some 0⟩,
  ⟨[5], some 2⟩,
  ⟨[5], some 4⟩,
  ⟨[5], some 6⟩,
  ⟨[5], some 8⟩,
  ⟨[5], some 10⟩,
  ⟨[5], some 12⟩,
  ⟨[5], some 14⟩,
  ⟨[5], some 16⟩,
  ⟨[5], some 18⟩,
  ⟨[5], none⟩,
  ⟨[6, 1], some 10⟩,
  ⟨[6, 1], some 16⟩,
  ⟨[6, 1], some 18⟩,
  ⟨[6, 1], none⟩,
  ⟨[6, 1, 11], some 14⟩,
  ⟨[6, 1, 13], none⟩,
  ⟨[6, 1, 3], some 10⟩,
  ⟨[6, 1, 7], some 18⟩,
  ⟨[6, 10], some 0⟩,
  ⟨[6, 10], some 10⟩,
  ⟨[6, 10], some 14⟩,
  ⟨[6, 10], some 18⟩,
  ⟨[6, 10], none⟩,
  ⟨[6, 10, 7], some 0⟩,
  ⟨[6, 13], some 0⟩,
  ⟨[6, 13], some 2⟩
]

def indices : List Nat := [2359, 673, 3896, 2360, 3650, 4676, 3898, 4230, 4080, 2896, 682, 683, 684, 3311, 3142, 685, 2898, 3655, 4755, 688, 689, 691, 5469, 692, 693, 694, 3314, 2828, 2282, 4181, 3657, 3658, 3469, 686, 3317, 4620, 5367, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 2906, 727, 728, 729, 2907, 4083, 2909, 4364, 2911, 2382, 1683, 1684, 712, 2912, 714, 715]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part22
