import P196.NeutralNineRightWidthSix.DataLiteral00

namespace NeutralNineRightWidthSix.DataRep.A00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem block00_generated : block00 = generatedPair 0 0 := by
  decide +kernel

theorem block01_generated : block01 = generatedPair 0 1 := by
  decide +kernel

theorem block02_generated : block02 = generatedPair 0 2 := by
  decide +kernel

theorem block03_generated : block03 = generatedPair 0 3 := by
  decide +kernel

theorem block04_generated : block04 = generatedPair 0 4 := by
  decide +kernel

theorem block05_generated : block05 = generatedPair 0 5 := by
  decide +kernel

theorem block06_generated : block06 = generatedPair 0 6 := by
  decide +kernel

theorem block07_generated : block07 = generatedPair 0 7 := by
  decide +kernel

theorem block08_generated : block08 = generatedPair 0 8 := by
  decide +kernel

theorem block09_generated : block09 = generatedPair 0 9 := by
  decide +kernel

theorem block10_generated : block10 = generatedPair 0 10 := by
  decide +kernel

theorem block11_generated : block11 = generatedPair 0 11 := by
  decide +kernel

theorem block12_generated : block12 = generatedPair 0 12 := by
  decide +kernel

theorem block13_generated : block13 = generatedPair 0 13 := by
  decide +kernel

theorem block14_generated : block14 = generatedPair 0 14 := by
  decide +kernel

theorem block15_generated : block15 = generatedPair 0 15 := by
  decide +kernel

theorem block16_generated : block16 = generatedPair 0 16 := by
  decide +kernel

theorem block17_generated : block17 = generatedPair 0 17 := by
  decide +kernel

theorem block18_generated : block18 = generatedPair 0 18 := by
  decide +kernel

theorem rows_generated : rows = generatedFirst 0 := by
  simp only [rows, block00_generated, block01_generated, block02_generated, block03_generated, block04_generated, block05_generated, block06_generated, block07_generated, block08_generated, block09_generated, block10_generated, block11_generated, block12_generated, block13_generated, block14_generated, block15_generated, block16_generated, block17_generated, block18_generated,
    generatedFirst, range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end NeutralNineRightWidthSix.DataRep.A00

#print axioms NeutralNineRightWidthSix.DataRep.A00.rows_generated
