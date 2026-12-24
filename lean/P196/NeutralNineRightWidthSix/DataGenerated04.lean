import P196.NeutralNineRightWidthSix.DataLiteral04

namespace NeutralNineRightWidthSix.DataRep.A04

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem block00_generated : block00 = generatedPair 4 0 := by
  decide +kernel

theorem block01_generated : block01 = generatedPair 4 1 := by
  decide +kernel

theorem block02_generated : block02 = generatedPair 4 2 := by
  decide +kernel

theorem block03_generated : block03 = generatedPair 4 3 := by
  decide +kernel

theorem block04_generated : block04 = generatedPair 4 4 := by
  decide +kernel

theorem block05_generated : block05 = generatedPair 4 5 := by
  decide +kernel

theorem block06_generated : block06 = generatedPair 4 6 := by
  decide +kernel

theorem block07_generated : block07 = generatedPair 4 7 := by
  decide +kernel

theorem block08_generated : block08 = generatedPair 4 8 := by
  decide +kernel

theorem block09_generated : block09 = generatedPair 4 9 := by
  decide +kernel

theorem block10_generated : block10 = generatedPair 4 10 := by
  decide +kernel

theorem block11_generated : block11 = generatedPair 4 11 := by
  decide +kernel

theorem block12_generated : block12 = generatedPair 4 12 := by
  decide +kernel

theorem block13_generated : block13 = generatedPair 4 13 := by
  decide +kernel

theorem block14_generated : block14 = generatedPair 4 14 := by
  decide +kernel

theorem block15_generated : block15 = generatedPair 4 15 := by
  decide +kernel

theorem block16_generated : block16 = generatedPair 4 16 := by
  decide +kernel

theorem block17_generated : block17 = generatedPair 4 17 := by
  decide +kernel

theorem block18_generated : block18 = generatedPair 4 18 := by
  decide +kernel

theorem rows_generated : rows = generatedFirst 4 := by
  simp only [rows, block00_generated, block01_generated, block02_generated, block03_generated, block04_generated, block05_generated, block06_generated, block07_generated, block08_generated, block09_generated, block10_generated, block11_generated, block12_generated, block13_generated, block14_generated, block15_generated, block16_generated, block17_generated, block18_generated,
    generatedFirst, range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end NeutralNineRightWidthSix.DataRep.A04

#print axioms NeutralNineRightWidthSix.DataRep.A04.rows_generated
