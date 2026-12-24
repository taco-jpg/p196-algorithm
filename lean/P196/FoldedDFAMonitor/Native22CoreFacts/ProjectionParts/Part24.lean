import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part24
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[6, 7, 7], some 0⟩,
  ⟨[6, 7, 7], some 18⟩,
  ⟨[6, 8], some 0⟩,
  ⟨[6, 8], some 16⟩,
  ⟨[6, 8], none⟩,
  ⟨[6, 8, 3], some 10⟩,
  ⟨[6, 8, 7], some 18⟩,
  ⟨[6, 9], some 0⟩,
  ⟨[6, 9], some 4⟩,
  ⟨[6, 9], some 10⟩,
  ⟨[6, 9], some 14⟩,
  ⟨[6, 9], some 16⟩,
  ⟨[6, 9], some 18⟩,
  ⟨[6, 9], none⟩,
  ⟨[6, 9, 11], some 14⟩,
  ⟨[6, 9, 3], some 10⟩,
  ⟨[6], some 0⟩,
  ⟨[6], some 2⟩,
  ⟨[6], some 4⟩,
  ⟨[6], some 6⟩,
  ⟨[6], some 8⟩,
  ⟨[6], some 10⟩,
  ⟨[6], some 12⟩,
  ⟨[6], some 14⟩,
  ⟨[6], some 16⟩,
  ⟨[6], some 18⟩,
  ⟨[6], none⟩,
  ⟨[7, 1], some 0⟩,
  ⟨[7, 1], some 10⟩,
  ⟨[7, 1], some 14⟩,
  ⟨[7, 1], some 16⟩,
  ⟨[7, 1], some 18⟩,
  ⟨[7, 1], none⟩,
  ⟨[7, 2], some 0⟩,
  ⟨[7, 2], some 10⟩,
  ⟨[7, 2], some 14⟩,
  ⟨[7, 2], some 16⟩,
  ⟨[7, 2], some 18⟩,
  ⟨[7, 2], none⟩,
  ⟨[7, 3], some 0⟩,
  ⟨[7, 3], some 10⟩,
  ⟨[7, 3], some 14⟩,
  ⟨[7, 3], some 16⟩,
  ⟨[7, 3], some 18⟩,
  ⟨[7, 3], none⟩,
  ⟨[7, 4], some 10⟩,
  ⟨[7, 4], some 16⟩,
  ⟨[7, 4], some 18⟩,
  ⟨[7, 4], none⟩,
  ⟨[7, 7], some 0⟩,
  ⟨[7, 7], some 10⟩,
  ⟨[7, 7], some 14⟩,
  ⟨[7, 7], some 16⟩,
  ⟨[7, 7], some 18⟩,
  ⟨[7, 7], none⟩,
  ⟨[7, 7, 11, 10], none⟩,
  ⟨[7, 9], some 0⟩,
  ⟨[7, 9], some 10⟩,
  ⟨[7, 9], some 14⟩,
  ⟨[7, 9], some 16⟩,
  ⟨[7, 9], some 18⟩,
  ⟨[7, 9], none⟩,
  ⟨[7], some 0⟩,
  ⟨[7], some 2⟩
]

def indices : List Nat := [751, 5538, 760, 3340, 761, 4370, 3342, 762, 763, 764, 765, 766, 1715, 767, 3343, 4486, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 781, 782, 4487, 783, 784, 785, 786, 787, 788, 789, 790, 791, 793, 794, 795, 3679, 796, 797, 798, 2945, 799, 800, 802, 803, 804, 3680, 805, 806, 801, 809, 811, 812, 813, 814, 815, 816, 817]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part24
