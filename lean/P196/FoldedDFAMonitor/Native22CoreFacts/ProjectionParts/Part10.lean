import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part10
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[14], some 18⟩,
  ⟨[14], none⟩,
  ⟨[15, 13], some 0⟩,
  ⟨[15, 13], some 6⟩,
  ⟨[15, 13], some 10⟩,
  ⟨[15, 13], some 12⟩,
  ⟨[15, 13], some 14⟩,
  ⟨[15, 13], some 16⟩,
  ⟨[15, 13], some 18⟩,
  ⟨[15, 13], none⟩,
  ⟨[15, 2], some 0⟩,
  ⟨[15, 2], some 10⟩,
  ⟨[15, 2], some 14⟩,
  ⟨[15, 2], some 16⟩,
  ⟨[15, 2], some 18⟩,
  ⟨[15, 2], none⟩,
  ⟨[15, 4], some 0⟩,
  ⟨[15, 4], some 10⟩,
  ⟨[15, 4], some 14⟩,
  ⟨[15, 4], some 16⟩,
  ⟨[15, 4], some 18⟩,
  ⟨[15, 4], none⟩,
  ⟨[15, 9], some 0⟩,
  ⟨[15, 9], some 10⟩,
  ⟨[15, 9], some 12⟩,
  ⟨[15, 9], some 14⟩,
  ⟨[15, 9], some 16⟩,
  ⟨[15, 9], some 18⟩,
  ⟨[15, 9], none⟩,
  ⟨[15], some 0⟩,
  ⟨[15], some 2⟩,
  ⟨[15], some 4⟩,
  ⟨[15], some 6⟩,
  ⟨[15], some 8⟩,
  ⟨[15], some 10⟩,
  ⟨[15], some 12⟩,
  ⟨[15], some 14⟩,
  ⟨[15], none⟩,
  ⟨[16, 13], none⟩,
  ⟨[16, 14], some 14⟩,
  ⟨[16, 2], none⟩,
  ⟨[16, 3], some 10⟩,
  ⟨[16, 7], some 0⟩,
  ⟨[16, 7], some 18⟩,
  ⟨[16, 7], none⟩,
  ⟨[16], some 0⟩,
  ⟨[16], some 10⟩,
  ⟨[16], some 14⟩,
  ⟨[16], some 16⟩,
  ⟨[16], some 18⟩,
  ⟨[16], none⟩,
  ⟨[17, 2], some 0⟩,
  ⟨[17, 2], some 4⟩,
  ⟨[17, 2], some 14⟩,
  ⟨[17, 2], some 16⟩,
  ⟨[17, 2], some 18⟩,
  ⟨[17, 2], none⟩,
  ⟨[18, 1], some 0⟩,
  ⟨[18, 1], some 4⟩,
  ⟨[18, 1], some 10⟩,
  ⟨[18, 1], some 16⟩,
  ⟨[18, 1], some 18⟩,
  ⟨[18, 1], none⟩,
  ⟨[18, 2], some 0⟩
]

def indices : List Nat := [301, 302, 3991, 1277, 303, 5227, 1279, 3110, 304, 305, 2017, 2018, 1283, 2019, 1285, 306, 3779, 1286, 307, 2636, 1287, 1288, 308, 309, 310, 1289, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 2020, 5525, 1292, 3781, 323, 3782, 1295, 324, 325, 326, 327, 328, 329, 4424, 3115, 330, 3116, 331, 1299, 3117, 3118, 3119, 332, 2646, 1303, 1304]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part10
