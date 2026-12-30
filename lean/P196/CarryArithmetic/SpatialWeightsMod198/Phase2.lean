import P196.CarryArithmetic.SpatialWeightsMod198.CarryTables

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem carryTable2_length : carryTable2.length = 289 := by decide +kernel

private theorem phase2_chunk0 : phaseRangeOK 2 carryTable2 0 16 = true := by
  decide +kernel

private theorem phase2_chunk1 : phaseRangeOK 2 carryTable2 16 16 = true := by
  decide +kernel

private theorem phase2_chunk2 : phaseRangeOK 2 carryTable2 32 16 = true := by
  decide +kernel

private theorem phase2_chunk3 : phaseRangeOK 2 carryTable2 48 16 = true := by
  decide +kernel

private theorem phase2_chunk4 : phaseRangeOK 2 carryTable2 64 16 = true := by
  decide +kernel

private theorem phase2_chunk5 : phaseRangeOK 2 carryTable2 80 16 = true := by
  decide +kernel

private theorem phase2_chunk6 : phaseRangeOK 2 carryTable2 96 16 = true := by
  decide +kernel

private theorem phase2_chunk7 : phaseRangeOK 2 carryTable2 112 16 = true := by
  decide +kernel

private theorem phase2_chunk8 : phaseRangeOK 2 carryTable2 128 16 = true := by
  decide +kernel

private theorem phase2_chunk9 : phaseRangeOK 2 carryTable2 144 16 = true := by
  decide +kernel

private theorem phase2_chunk10 : phaseRangeOK 2 carryTable2 160 16 = true := by
  decide +kernel

private theorem phase2_chunk11 : phaseRangeOK 2 carryTable2 176 16 = true := by
  decide +kernel

private theorem phase2_chunk12 : phaseRangeOK 2 carryTable2 192 16 = true := by
  decide +kernel

private theorem phase2_chunk13 : phaseRangeOK 2 carryTable2 208 16 = true := by
  decide +kernel

private theorem phase2_chunk14 : phaseRangeOK 2 carryTable2 224 16 = true := by
  decide +kernel

private theorem phase2_chunk15 : phaseRangeOK 2 carryTable2 240 16 = true := by
  decide +kernel

private theorem phase2_chunk16 : phaseRangeOK 2 carryTable2 256 16 = true := by
  decide +kernel

private theorem phase2_chunk17 : phaseRangeOK 2 carryTable2 272 16 = true := by
  decide +kernel

private theorem phase2_chunk18 : phaseRangeOK 2 carryTable2 288 1 = true := by
  decide +kernel

theorem phase2_verified : phaseOK 2 carryTable2 = true := by
  apply phaseOK_of_checked
  intro k hk hv
  by_cases h0 : k < 16
  · exact phaseRangeOK_sound 2 carryTable2 0 16 k phase2_chunk0 (by omega) h0 hv
  by_cases h1 : k < 32
  · exact phaseRangeOK_sound 2 carryTable2 16 16 k phase2_chunk1 (by omega) h1 hv
  by_cases h2 : k < 48
  · exact phaseRangeOK_sound 2 carryTable2 32 16 k phase2_chunk2 (by omega) h2 hv
  by_cases h3 : k < 64
  · exact phaseRangeOK_sound 2 carryTable2 48 16 k phase2_chunk3 (by omega) h3 hv
  by_cases h4 : k < 80
  · exact phaseRangeOK_sound 2 carryTable2 64 16 k phase2_chunk4 (by omega) h4 hv
  by_cases h5 : k < 96
  · exact phaseRangeOK_sound 2 carryTable2 80 16 k phase2_chunk5 (by omega) h5 hv
  by_cases h6 : k < 112
  · exact phaseRangeOK_sound 2 carryTable2 96 16 k phase2_chunk6 (by omega) h6 hv
  by_cases h7 : k < 128
  · exact phaseRangeOK_sound 2 carryTable2 112 16 k phase2_chunk7 (by omega) h7 hv
  by_cases h8 : k < 144
  · exact phaseRangeOK_sound 2 carryTable2 128 16 k phase2_chunk8 (by omega) h8 hv
  by_cases h9 : k < 160
  · exact phaseRangeOK_sound 2 carryTable2 144 16 k phase2_chunk9 (by omega) h9 hv
  by_cases h10 : k < 176
  · exact phaseRangeOK_sound 2 carryTable2 160 16 k phase2_chunk10 (by omega) h10 hv
  by_cases h11 : k < 192
  · exact phaseRangeOK_sound 2 carryTable2 176 16 k phase2_chunk11 (by omega) h11 hv
  by_cases h12 : k < 208
  · exact phaseRangeOK_sound 2 carryTable2 192 16 k phase2_chunk12 (by omega) h12 hv
  by_cases h13 : k < 224
  · exact phaseRangeOK_sound 2 carryTable2 208 16 k phase2_chunk13 (by omega) h13 hv
  by_cases h14 : k < 240
  · exact phaseRangeOK_sound 2 carryTable2 224 16 k phase2_chunk14 (by omega) h14 hv
  by_cases h15 : k < 256
  · exact phaseRangeOK_sound 2 carryTable2 240 16 k phase2_chunk15 (by omega) h15 hv
  by_cases h16 : k < 272
  · exact phaseRangeOK_sound 2 carryTable2 256 16 k phase2_chunk16 (by omega) h16 hv
  by_cases h17 : k < 288
  · exact phaseRangeOK_sound 2 carryTable2 272 16 k phase2_chunk17 (by omega) h17 hv
  exact phaseRangeOK_sound 2 carryTable2 288 1 k phase2_chunk18 (by omega) (by omega) hv

end PaperSpatialWeightsMod198
