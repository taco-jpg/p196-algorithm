import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part08
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[10, 9], some 14⟩,
  ⟨[10, 9], some 16⟩,
  ⟨[10, 9], some 18⟩,
  ⟨[10, 9], none⟩,
  ⟨[10], some 0⟩,
  ⟨[10], some 2⟩,
  ⟨[10], some 4⟩,
  ⟨[10], some 6⟩,
  ⟨[10], some 8⟩,
  ⟨[10], some 10⟩,
  ⟨[10], some 12⟩,
  ⟨[10], some 14⟩,
  ⟨[10], some 16⟩,
  ⟨[10], some 18⟩,
  ⟨[10], none⟩,
  ⟨[12, 10], none⟩,
  ⟨[12, 11], some 14⟩,
  ⟨[12, 13], none⟩,
  ⟨[12, 14], some 14⟩,
  ⟨[12, 15], some 16⟩,
  ⟨[12, 2], none⟩,
  ⟨[12, 3], some 10⟩,
  ⟨[12, 6], some 14⟩,
  ⟨[12, 7], some 0⟩,
  ⟨[12, 7], some 10⟩,
  ⟨[12, 7], some 14⟩,
  ⟨[12, 7], some 16⟩,
  ⟨[12, 7], none⟩,
  ⟨[12], some 0⟩,
  ⟨[12], some 4⟩,
  ⟨[12], some 8⟩,
  ⟨[12], some 10⟩,
  ⟨[12], some 14⟩,
  ⟨[12], some 16⟩,
  ⟨[12], some 18⟩,
  ⟨[12], none⟩,
  ⟨[13, 1], some 0⟩,
  ⟨[13, 1], some 4⟩,
  ⟨[13, 1], some 8⟩,
  ⟨[13, 1], some 10⟩,
  ⟨[13, 1], some 14⟩,
  ⟨[13, 1], some 16⟩,
  ⟨[13, 1], some 18⟩,
  ⟨[13, 1], none⟩,
  ⟨[13, 10], some 0⟩,
  ⟨[13, 10], some 10⟩,
  ⟨[13, 10], some 18⟩,
  ⟨[13, 10], none⟩,
  ⟨[13, 11], some 14⟩,
  ⟨[13, 11], some 16⟩,
  ⟨[13, 11], none⟩,
  ⟨[13, 13], some 0⟩,
  ⟨[13, 13], some 4⟩,
  ⟨[13, 13], some 10⟩,
  ⟨[13, 13], some 14⟩,
  ⟨[13, 13], some 16⟩,
  ⟨[13, 13], some 18⟩,
  ⟨[13, 13], none⟩,
  ⟨[13, 14], some 14⟩,
  ⟨[13, 14], some 16⟩,
  ⟨[13, 14], none⟩,
  ⟨[13, 2], some 0⟩,
  ⟨[13, 2], some 4⟩,
  ⟨[13, 2], some 10⟩
]

def indices : List Nat := [1985, 1222, 1223, 1224, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 1225, 1226, 1986, 3099, 242, 1988, 1989, 1990, 243, 3100, 2623, 244, 1233, 245, 246, 247, 248, 249, 250, 251, 252, 1993, 1994, 1995, 1237, 262, 1238, 1239, 263, 1240, 253, 254, 255, 256, 1996, 257, 1242, 1243, 1244, 258, 5357, 259, 260, 261, 2625, 1247, 1248, 1999, 264]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part08
