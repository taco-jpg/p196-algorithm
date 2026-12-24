import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part23
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[6, 13], some 4⟩,
  ⟨[6, 13], some 6⟩,
  ⟨[6, 13], some 8⟩,
  ⟨[6, 13], some 10⟩,
  ⟨[6, 13], some 12⟩,
  ⟨[6, 13], some 14⟩,
  ⟨[6, 13], some 16⟩,
  ⟨[6, 13, 0], none⟩,
  ⟨[6, 13, 1], some 4⟩,
  ⟨[6, 13, 7], some 18⟩,
  ⟨[6, 14], some 0⟩,
  ⟨[6, 14], some 10⟩,
  ⟨[6, 14], some 14⟩,
  ⟨[6, 14], some 16⟩,
  ⟨[6, 14], some 18⟩,
  ⟨[6, 14], none⟩,
  ⟨[6, 2], some 0⟩,
  ⟨[6, 2], some 10⟩,
  ⟨[6, 2], some 14⟩,
  ⟨[6, 2], some 16⟩,
  ⟨[6, 2], some 18⟩,
  ⟨[6, 2], none⟩,
  ⟨[6, 2, 11], some 14⟩,
  ⟨[6, 2, 13], none⟩,
  ⟨[6, 2, 15], some 16⟩,
  ⟨[6, 2, 3], some 10⟩,
  ⟨[6, 3], some 0⟩,
  ⟨[6, 3], some 10⟩,
  ⟨[6, 3], some 12⟩,
  ⟨[6, 3], some 16⟩,
  ⟨[6, 3], some 18⟩,
  ⟨[6, 3], none⟩,
  ⟨[6, 3, 11], some 14⟩,
  ⟨[6, 3, 13], none⟩,
  ⟨[6, 3, 15], some 16⟩,
  ⟨[6, 3, 2], none⟩,
  ⟨[6, 3, 3], some 10⟩,
  ⟨[6, 4], some 0⟩,
  ⟨[6, 4], some 10⟩,
  ⟨[6, 4], some 14⟩,
  ⟨[6, 4], some 16⟩,
  ⟨[6, 4], some 18⟩,
  ⟨[6, 4], none⟩,
  ⟨[6, 4, 11], some 14⟩,
  ⟨[6, 4, 13], none⟩,
  ⟨[6, 4, 3], some 10⟩,
  ⟨[6, 4, 7], some 18⟩,
  ⟨[6, 5], some 0⟩,
  ⟨[6, 5], some 10⟩,
  ⟨[6, 5], some 14⟩,
  ⟨[6, 5], some 16⟩,
  ⟨[6, 5], some 18⟩,
  ⟨[6, 5], none⟩,
  ⟨[6, 5, 11], some 14⟩,
  ⟨[6, 5, 3], some 10⟩,
  ⟨[6, 7], some 0⟩,
  ⟨[6, 7], some 10⟩,
  ⟨[6, 7], some 14⟩,
  ⟨[6, 7], some 16⟩,
  ⟨[6, 7], some 18⟩,
  ⟨[6, 7], none⟩,
  ⟨[6, 7, 11], some 14⟩,
  ⟨[6, 7, 13], none⟩,
  ⟨[6, 7, 3], some 10⟩
]

def indices : List Nat := [716, 717, 718, 719, 720, 721, 722, 4234, 3322, 713, 3323, 3324, 723, 724, 725, 726, 730, 731, 732, 733, 3906, 734, 2918, 3907, 2920, 3908, 736, 737, 738, 739, 740, 741, 3328, 3909, 4482, 735, 5368, 742, 743, 4367, 2927, 2928, 744, 3333, 3913, 4238, 4484, 745, 746, 3673, 747, 748, 749, 2933, 2934, 752, 753, 754, 755, 756, 757, 2935, 2407, 3674]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part23
