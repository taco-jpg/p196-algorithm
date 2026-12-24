import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part06
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 8, 3], some 10⟩,
  ⟨[1, 8, 7], some 18⟩,
  ⟨[1, 9], some 0⟩,
  ⟨[1, 9], some 10⟩,
  ⟨[1, 9], some 14⟩,
  ⟨[1, 9], some 16⟩,
  ⟨[1, 9], some 18⟩,
  ⟨[1, 9], none⟩,
  ⟨[1, 9, 10], some 14⟩,
  ⟨[1, 9, 10], none⟩,
  ⟨[1, 9, 13], none⟩,
  ⟨[1, 9, 14], some 14⟩,
  ⟨[1, 9, 3], some 10⟩,
  ⟨[1, 9, 7], some 18⟩,
  ⟨[1, 9, 9], some 10⟩,
  ⟨[1, 9, 9], some 16⟩,
  ⟨[1, 9, 9], some 18⟩,
  ⟨[1], some 0⟩,
  ⟨[1], some 2⟩,
  ⟨[1], some 4⟩,
  ⟨[1], some 6⟩,
  ⟨[1], some 8⟩,
  ⟨[1], some 10⟩,
  ⟨[1], some 12⟩,
  ⟨[1], some 14⟩,
  ⟨[1], some 16⟩,
  ⟨[1], some 18⟩,
  ⟨[1], none⟩,
  ⟨[10, 1], some 0⟩,
  ⟨[10, 1], some 6⟩,
  ⟨[10, 1], some 10⟩,
  ⟨[10, 1], some 12⟩,
  ⟨[10, 1], some 14⟩,
  ⟨[10, 1], some 16⟩,
  ⟨[10, 1], some 18⟩,
  ⟨[10, 1], none⟩,
  ⟨[10, 10], some 0⟩,
  ⟨[10, 10], some 10⟩,
  ⟨[10, 10], some 14⟩,
  ⟨[10, 10], some 16⟩,
  ⟨[10, 10], some 18⟩,
  ⟨[10, 10], none⟩,
  ⟨[10, 13], some 0⟩,
  ⟨[10, 13], some 4⟩,
  ⟨[10, 13], some 8⟩,
  ⟨[10, 13], some 10⟩,
  ⟨[10, 13], some 14⟩,
  ⟨[10, 13], some 16⟩,
  ⟨[10, 13], some 18⟩,
  ⟨[10, 13], none⟩,
  ⟨[10, 14], some 0⟩,
  ⟨[10, 14], some 10⟩,
  ⟨[10, 14], some 14⟩,
  ⟨[10, 14], some 16⟩,
  ⟨[10, 14], some 18⟩,
  ⟨[10, 14], none⟩,
  ⟨[10, 2], some 0⟩,
  ⟨[10, 2], some 10⟩,
  ⟨[10, 2], some 12⟩,
  ⟨[10, 2], some 14⟩,
  ⟨[10, 2], some 16⟩,
  ⟨[10, 2], some 18⟩,
  ⟨[10, 2], none⟩,
  ⟨[10, 3], some 0⟩
]

def indices : List Nat := [3486, 5319, 175, 176, 177, 178, 179, 180, 4788, 1959, 1167, 2607, 3489, 5253, 1963, 2610, 3984, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 191, 1174, 1175, 192, 1966, 193, 1967, 1177, 1178, 1179, 1180, 1181, 1968, 185, 186, 1969, 187, 1183, 1970, 188, 2612, 189, 1185, 1971, 190, 1187, 2613, 1189, 1190, 1191, 1192, 1193, 1194, 2614, 194, 196]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part06
