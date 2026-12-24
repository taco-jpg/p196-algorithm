import P196.NeutralNineRightWidthSix.DataLiteral03

namespace NeutralNineRightWidthSix.DataRep.A03

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem block00_generated : block00 = generatedPair 3 0 := by
  decide +kernel

theorem block01_generated : block01 = generatedPair 3 1 := by
  decide +kernel

theorem block02_generated : block02 = generatedPair 3 2 := by
  decide +kernel

theorem block03_generated : block03 = generatedPair 3 3 := by
  decide +kernel

theorem block04_generated : block04 = generatedPair 3 4 := by
  decide +kernel

theorem block05_generated : block05 = generatedPair 3 5 := by
  decide +kernel

theorem block06_generated : block06 = generatedPair 3 6 := by
  decide +kernel

theorem block07_generated : block07 = generatedPair 3 7 := by
  decide +kernel

theorem block08_generated : block08 = generatedPair 3 8 := by
  decide +kernel

theorem block09_generated : block09 = generatedPair 3 9 := by
  decide +kernel

theorem block10_generated : block10 = generatedPair 3 10 := by
  decide +kernel

theorem block11_generated : block11 = generatedPair 3 11 := by
  decide +kernel

theorem block12_generated : block12 = generatedPair 3 12 := by
  decide +kernel

theorem block13_generated : block13 = generatedPair 3 13 := by
  decide +kernel

theorem block14_generated : block14 = generatedPair 3 14 := by
  decide +kernel

theorem block15_generated : block15 = generatedPair 3 15 := by
  decide +kernel

theorem block16_generated : block16 = generatedPair 3 16 := by
  decide +kernel

theorem block17_generated : block17 = generatedPair 3 17 := by
  decide +kernel

theorem block18_generated : block18 = generatedPair 3 18 := by
  decide +kernel

theorem rows_generated : rows = generatedFirst 3 := by
  simp only [rows, block00_generated, block01_generated, block02_generated, block03_generated, block04_generated, block05_generated, block06_generated, block07_generated, block08_generated, block09_generated, block10_generated, block11_generated, block12_generated, block13_generated, block14_generated, block15_generated, block16_generated, block17_generated, block18_generated,
    generatedFirst, range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end NeutralNineRightWidthSix.DataRep.A03

#print axioms NeutralNineRightWidthSix.DataRep.A03.rows_generated
