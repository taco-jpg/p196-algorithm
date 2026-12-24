import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part07
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[10, 3], some 4⟩,
  ⟨[10, 3], some 10⟩,
  ⟨[10, 3], some 12⟩,
  ⟨[10, 3], some 14⟩,
  ⟨[10, 3], some 16⟩,
  ⟨[10, 3], some 18⟩,
  ⟨[10, 3], none⟩,
  ⟨[10, 3, 2], none⟩,
  ⟨[10, 4], some 0⟩,
  ⟨[10, 4], some 4⟩,
  ⟨[10, 4], some 10⟩,
  ⟨[10, 4], some 12⟩,
  ⟨[10, 4], some 14⟩,
  ⟨[10, 4], some 16⟩,
  ⟨[10, 4], some 18⟩,
  ⟨[10, 4], none⟩,
  ⟨[10, 4, 11], some 14⟩,
  ⟨[10, 5], some 0⟩,
  ⟨[10, 5], some 6⟩,
  ⟨[10, 5], some 8⟩,
  ⟨[10, 5], some 10⟩,
  ⟨[10, 5], some 12⟩,
  ⟨[10, 5], some 14⟩,
  ⟨[10, 5], some 16⟩,
  ⟨[10, 5], some 18⟩,
  ⟨[10, 5], none⟩,
  ⟨[10, 6], some 0⟩,
  ⟨[10, 6], some 2⟩,
  ⟨[10, 6], some 4⟩,
  ⟨[10, 6], some 6⟩,
  ⟨[10, 6], some 8⟩,
  ⟨[10, 6], some 10⟩,
  ⟨[10, 6], some 12⟩,
  ⟨[10, 6], some 14⟩,
  ⟨[10, 6], some 16⟩,
  ⟨[10, 6], none⟩,
  ⟨[10, 6, 1, 7, 11, 10], none⟩,
  ⟨[10, 6, 10], none⟩,
  ⟨[10, 6, 11], some 14⟩,
  ⟨[10, 6, 11, 10], none⟩,
  ⟨[10, 6, 14], some 10⟩,
  ⟨[10, 6, 2], none⟩,
  ⟨[10, 6, 3], some 10⟩,
  ⟨[10, 6, 3, 2], none⟩,
  ⟨[10, 6, 7], some 0⟩,
  ⟨[10, 7], some 0⟩,
  ⟨[10, 7], some 6⟩,
  ⟨[10, 7], some 8⟩,
  ⟨[10, 7], some 10⟩,
  ⟨[10, 7], some 12⟩,
  ⟨[10, 7], some 14⟩,
  ⟨[10, 7], some 16⟩,
  ⟨[10, 7], some 18⟩,
  ⟨[10, 7], none⟩,
  ⟨[10, 7, 11, 10], none⟩,
  ⟨[10, 8], some 0⟩,
  ⟨[10, 8], some 10⟩,
  ⟨[10, 8], some 14⟩,
  ⟨[10, 8], some 16⟩,
  ⟨[10, 8], some 18⟩,
  ⟨[10, 8], none⟩,
  ⟨[10, 9], some 0⟩,
  ⟨[10, 9], some 10⟩,
  ⟨[10, 9], some 12⟩
]

def indices : List Nat := [1196, 197, 198, 1974, 199, 2615, 1199, 195, 1200, 1201, 202, 1202, 1203, 1204, 2616, 203, 200, 205, 3095, 206, 1206, 207, 1207, 208, 1977, 1208, 218, 1978, 219, 3492, 1210, 220, 1211, 221, 3493, 222, 209, 210, 212, 211, 213, 214, 216, 215, 217, 224, 3494, 225, 1979, 4150, 4626, 226, 3496, 227, 223, 1215, 1982, 1217, 3098, 228, 229, 230, 1219, 1984]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part07
