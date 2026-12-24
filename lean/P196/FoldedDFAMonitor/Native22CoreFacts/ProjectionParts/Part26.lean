import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part26
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[9, 3], some 8⟩,
  ⟨[9, 3], some 14⟩,
  ⟨[9, 3], some 16⟩,
  ⟨[9, 3], none⟩,
  ⟨[9, 3, 1], none⟩,
  ⟨[9, 3, 2], none⟩,
  ⟨[9, 3, 3, 2], none⟩,
  ⟨[9, 4], some 0⟩,
  ⟨[9, 4], some 10⟩,
  ⟨[9, 4], some 16⟩,
  ⟨[9, 4], some 18⟩,
  ⟨[9, 4], none⟩,
  ⟨[9, 5], some 0⟩,
  ⟨[9, 5], some 10⟩,
  ⟨[9, 5], some 14⟩,
  ⟨[9, 5], some 16⟩,
  ⟨[9, 5], some 18⟩,
  ⟨[9, 5], none⟩,
  ⟨[9, 6], some 10⟩,
  ⟨[9, 6], some 14⟩,
  ⟨[9, 6], some 16⟩,
  ⟨[9, 6], some 18⟩,
  ⟨[9, 6], none⟩,
  ⟨[9, 7], some 0⟩,
  ⟨[9, 7], some 10⟩,
  ⟨[9, 7], some 12⟩,
  ⟨[9, 7], some 14⟩,
  ⟨[9, 7], some 16⟩,
  ⟨[9, 7], some 18⟩,
  ⟨[9, 7], none⟩,
  ⟨[9, 8], some 10⟩,
  ⟨[9, 8], some 16⟩,
  ⟨[9, 8], some 18⟩,
  ⟨[9, 8], none⟩,
  ⟨[9, 9], some 0⟩,
  ⟨[9, 9], some 4⟩,
  ⟨[9, 9], some 10⟩,
  ⟨[9, 9], some 14⟩,
  ⟨[9, 9], some 16⟩,
  ⟨[9, 9], some 18⟩,
  ⟨[9, 9], none⟩,
  ⟨[9], some 0⟩,
  ⟨[9], some 2⟩,
  ⟨[9], some 4⟩,
  ⟨[9], some 6⟩,
  ⟨[9], some 8⟩,
  ⟨[9], some 10⟩,
  ⟨[9], some 12⟩,
  ⟨[9], some 14⟩,
  ⟨[9], some 16⟩,
  ⟨[9], some 18⟩,
  ⟨[9], none⟩
]

def indices : List Nat := [880, 881, 4375, 882, 873, 874, 875, 883, 884, 1731, 885, 886, 888, 889, 890, 3351, 891, 892, 4761, 893, 3687, 894, 895, 896, 897, 4376, 898, 3689, 899, 900, 902, 3690, 4591, 903, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part26
