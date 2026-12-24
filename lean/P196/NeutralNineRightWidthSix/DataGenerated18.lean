import P196.NeutralNineRightWidthSix.DataLiteral18

namespace NeutralNineRightWidthSix.DataRep.A18

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem block00_generated : block00 = generatedPair 18 0 := by
  decide +kernel

theorem block01_generated : block01 = generatedPair 18 1 := by
  decide +kernel

theorem block02_generated : block02 = generatedPair 18 2 := by
  decide +kernel

theorem block03_generated : block03 = generatedPair 18 3 := by
  decide +kernel

theorem block04_generated : block04 = generatedPair 18 4 := by
  decide +kernel

theorem block05_generated : block05 = generatedPair 18 5 := by
  decide +kernel

theorem block06_generated : block06 = generatedPair 18 6 := by
  decide +kernel

theorem block07_generated : block07 = generatedPair 18 7 := by
  decide +kernel

theorem block08_generated : block08 = generatedPair 18 8 := by
  decide +kernel

theorem block09_generated : block09 = generatedPair 18 9 := by
  decide +kernel

theorem block10_generated : block10 = generatedPair 18 10 := by
  decide +kernel

theorem block11_generated : block11 = generatedPair 18 11 := by
  decide +kernel

theorem block12_generated : block12 = generatedPair 18 12 := by
  decide +kernel

theorem block13_generated : block13 = generatedPair 18 13 := by
  decide +kernel

theorem block14_generated : block14 = generatedPair 18 14 := by
  decide +kernel

theorem block15_generated : block15 = generatedPair 18 15 := by
  decide +kernel

theorem block16_generated : block16 = generatedPair 18 16 := by
  decide +kernel

theorem block17_generated : block17 = generatedPair 18 17 := by
  decide +kernel

theorem block18_generated : block18 = generatedPair 18 18 := by
  decide +kernel

theorem rows_generated : rows = generatedFirst 18 := by
  simp only [rows, block00_generated, block01_generated, block02_generated, block03_generated, block04_generated, block05_generated, block06_generated, block07_generated, block08_generated, block09_generated, block10_generated, block11_generated, block12_generated, block13_generated, block14_generated, block15_generated, block16_generated, block17_generated, block18_generated,
    generatedFirst, range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end NeutralNineRightWidthSix.DataRep.A18

#print axioms NeutralNineRightWidthSix.DataRep.A18.rows_generated
