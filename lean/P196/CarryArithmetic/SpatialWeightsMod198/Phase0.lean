import P196.CarryArithmetic.SpatialWeightsMod198.CarryTables

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem carryTable0_length : carryTable0.length = 289 := by decide +kernel

private theorem phase0_chunk0 : phaseRangeOK 0 carryTable0 0 16 = true := by
  decide +kernel

private theorem phase0_chunk1 : phaseRangeOK 0 carryTable0 16 16 = true := by
  decide +kernel

private theorem phase0_chunk2 : phaseRangeOK 0 carryTable0 32 16 = true := by
  decide +kernel

private theorem phase0_chunk3 : phaseRangeOK 0 carryTable0 48 16 = true := by
  decide +kernel

private theorem phase0_chunk4 : phaseRangeOK 0 carryTable0 64 16 = true := by
  decide +kernel

private theorem phase0_chunk5 : phaseRangeOK 0 carryTable0 80 16 = true := by
  decide +kernel

private theorem phase0_chunk6 : phaseRangeOK 0 carryTable0 96 16 = true := by
  decide +kernel

private theorem phase0_chunk7 : phaseRangeOK 0 carryTable0 112 16 = true := by
  decide +kernel

private theorem phase0_chunk8 : phaseRangeOK 0 carryTable0 128 16 = true := by
  decide +kernel

private theorem phase0_chunk9 : phaseRangeOK 0 carryTable0 144 16 = true := by
  decide +kernel

private theorem phase0_chunk10 : phaseRangeOK 0 carryTable0 160 16 = true := by
  decide +kernel

private theorem phase0_chunk11 : phaseRangeOK 0 carryTable0 176 16 = true := by
  decide +kernel

private theorem phase0_chunk12 : phaseRangeOK 0 carryTable0 192 16 = true := by
  decide +kernel

private theorem phase0_chunk13 : phaseRangeOK 0 carryTable0 208 16 = true := by
  decide +kernel

private theorem phase0_chunk14 : phaseRangeOK 0 carryTable0 224 16 = true := by
  decide +kernel

private theorem phase0_chunk15 : phaseRangeOK 0 carryTable0 240 16 = true := by
  decide +kernel

private theorem phase0_chunk16 : phaseRangeOK 0 carryTable0 256 16 = true := by
  decide +kernel

private theorem phase0_chunk17 : phaseRangeOK 0 carryTable0 272 16 = true := by
  decide +kernel

private theorem phase0_chunk18 : phaseRangeOK 0 carryTable0 288 1 = true := by
  decide +kernel

theorem phase0_verified : phaseOK 0 carryTable0 = true := by
  apply phaseOK_of_checked
  intro k hk hv
  by_cases h0 : k < 16
  · exact phaseRangeOK_sound 0 carryTable0 0 16 k phase0_chunk0 (by omega) h0 hv
  by_cases h1 : k < 32
  · exact phaseRangeOK_sound 0 carryTable0 16 16 k phase0_chunk1 (by omega) h1 hv
  by_cases h2 : k < 48
  · exact phaseRangeOK_sound 0 carryTable0 32 16 k phase0_chunk2 (by omega) h2 hv
  by_cases h3 : k < 64
  · exact phaseRangeOK_sound 0 carryTable0 48 16 k phase0_chunk3 (by omega) h3 hv
  by_cases h4 : k < 80
  · exact phaseRangeOK_sound 0 carryTable0 64 16 k phase0_chunk4 (by omega) h4 hv
  by_cases h5 : k < 96
  · exact phaseRangeOK_sound 0 carryTable0 80 16 k phase0_chunk5 (by omega) h5 hv
  by_cases h6 : k < 112
  · exact phaseRangeOK_sound 0 carryTable0 96 16 k phase0_chunk6 (by omega) h6 hv
  by_cases h7 : k < 128
  · exact phaseRangeOK_sound 0 carryTable0 112 16 k phase0_chunk7 (by omega) h7 hv
  by_cases h8 : k < 144
  · exact phaseRangeOK_sound 0 carryTable0 128 16 k phase0_chunk8 (by omega) h8 hv
  by_cases h9 : k < 160
  · exact phaseRangeOK_sound 0 carryTable0 144 16 k phase0_chunk9 (by omega) h9 hv
  by_cases h10 : k < 176
  · exact phaseRangeOK_sound 0 carryTable0 160 16 k phase0_chunk10 (by omega) h10 hv
  by_cases h11 : k < 192
  · exact phaseRangeOK_sound 0 carryTable0 176 16 k phase0_chunk11 (by omega) h11 hv
  by_cases h12 : k < 208
  · exact phaseRangeOK_sound 0 carryTable0 192 16 k phase0_chunk12 (by omega) h12 hv
  by_cases h13 : k < 224
  · exact phaseRangeOK_sound 0 carryTable0 208 16 k phase0_chunk13 (by omega) h13 hv
  by_cases h14 : k < 240
  · exact phaseRangeOK_sound 0 carryTable0 224 16 k phase0_chunk14 (by omega) h14 hv
  by_cases h15 : k < 256
  · exact phaseRangeOK_sound 0 carryTable0 240 16 k phase0_chunk15 (by omega) h15 hv
  by_cases h16 : k < 272
  · exact phaseRangeOK_sound 0 carryTable0 256 16 k phase0_chunk16 (by omega) h16 hv
  by_cases h17 : k < 288
  · exact phaseRangeOK_sound 0 carryTable0 272 16 k phase0_chunk17 (by omega) h17 hv
  exact phaseRangeOK_sound 0 carryTable0 288 1 k phase0_chunk18 (by omega) (by omega) hv

end PaperSpatialWeightsMod198
