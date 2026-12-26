import P196.Actual196OneThreeOccurrence.At1366
import P196.Actual196OneThreeOccurrence.Profile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Actual196OneThreeOccurrence

open Lychrel196 DecimalDigits FoldedDecimal

/-! Exact actual-row controls. These observations do not assert a complete
small coefficient word, a first palindrome time, or a global exclusion. -/

def d1353 : Nat → Nat := literalDigit n1353

private theorem value_1353 : value d1353 562 = n1353 := by
  decide +kernel

private theorem canonical_1353 :
    Canonical (orbit 196 1353) d1353 562 := by
  rw [orbit196_1353]
  exact literal_canonical n1353 562
    (by decide) (by decide +kernel) value_1353

private theorem row_1353 : RowAt 1353 562 d1353 [2,12,17,3] := by
  exact ⟨canonical_1353,by decide +kernel⟩

def d1354 : Nat → Nat := literalDigit n1354

private theorem value_1354 : value d1354 562 = n1354 := by
  decide +kernel

private theorem canonical_1354 :
    Canonical (orbit 196 1354) d1354 562 := by
  rw [orbit196_1354]
  exact literal_canonical n1354 562
    (by decide) (by decide +kernel) value_1354

private theorem row_1354 : RowAt 1354 562 d1354 [5,5,15,8] := by
  exact ⟨canonical_1354,by decide +kernel⟩

def d1355 : Nat → Nat := literalDigit n1355

private theorem value_1355 : value d1355 562 = n1355 := by
  decide +kernel

private theorem canonical_1355 :
    Canonical (orbit 196 1355) d1355 562 := by
  rw [orbit196_1355]
  exact literal_canonical n1355 562
    (by decide) (by decide +kernel) value_1355

private theorem row_1355 : RowAt 1355 562 d1355 [10,11,10,17] := by
  exact ⟨canonical_1355,by decide +kernel⟩

def d1356 : Nat → Nat := literalDigit n1356

private theorem value_1356 : value d1356 563 = n1356 := by
  decide +kernel

private theorem canonical_1356 :
    Canonical (orbit 196 1356) d1356 563 := by
  rw [orbit196_1356]
  exact literal_canonical n1356 563
    (by decide) (by decide +kernel) value_1356

private theorem row_1356 : RowAt 1356 563 d1356 [1,3,3,9] := by
  exact ⟨canonical_1356,by decide +kernel⟩

def d1357 : Nat → Nat := literalDigit n1357

private theorem value_1357 : value d1357 563 = n1357 := by
  decide +kernel

private theorem canonical_1357 :
    Canonical (orbit 196 1357) d1357 563 := by
  rw [orbit196_1357]
  exact literal_canonical n1357 563
    (by decide) (by decide +kernel) value_1357

private theorem row_1357 : RowAt 1357 563 d1357 [2,6,6,18] := by
  exact ⟨canonical_1357,by decide +kernel⟩

def d1358 : Nat → Nat := literalDigit n1358

private theorem value_1358 : value d1358 563 = n1358 := by
  decide +kernel

private theorem canonical_1358 :
    Canonical (orbit 196 1358) d1358 563 := by
  rw [orbit196_1358]
  exact literal_canonical n1358 563
    (by decide) (by decide +kernel) value_1358

private theorem row_1358 : RowAt 1358 563 d1358 [4,12,13,17] := by
  exact ⟨canonical_1358,by decide +kernel⟩

def d1359 : Nat → Nat := literalDigit n1359

private theorem value_1359 : value d1359 563 = n1359 := by
  decide +kernel

private theorem canonical_1359 :
    Canonical (orbit 196 1359) d1359 563 := by
  rw [orbit196_1359]
  exact literal_canonical n1359 563
    (by decide) (by decide +kernel) value_1359

private theorem row_1359 : RowAt 1359 563 d1359 [9,5,8,16] := by
  exact ⟨canonical_1359,by decide +kernel⟩

def d1360 : Nat → Nat := literalDigit n1360

private theorem value_1360 : value d1360 563 = n1360 := by
  decide +kernel

private theorem canonical_1360 :
    Canonical (orbit 196 1360) d1360 563 := by
  rw [orbit196_1360]
  exact literal_canonical n1360 563
    (by decide) (by decide +kernel) value_1360

private theorem row_1360 : RowAt 1360 563 d1360 [18,10,17,13] := by
  exact ⟨canonical_1360,by decide +kernel⟩

def d1361 : Nat → Nat := literalDigit n1361

private theorem value_1361 : value d1361 564 = n1361 := by
  decide +kernel

private theorem canonical_1361 :
    Canonical (orbit 196 1361) d1361 564 := by
  rw [orbit196_1361]
  exact literal_canonical n1361 564
    (by decide) (by decide +kernel) value_1361

private theorem row_1361 : RowAt 1361 564 d1361 [9,10,9,12] := by
  exact ⟨canonical_1361,by decide +kernel⟩

def d1362 : Nat → Nat := literalDigit n1362

private theorem value_1362 : value d1362 565 = n1362 := by
  decide +kernel

private theorem canonical_1362 :
    Canonical (orbit 196 1362) d1362 565 := by
  rw [orbit196_1362]
  exact literal_canonical n1362 565
    (by decide) (by decide +kernel) value_1362

private theorem row_1362 : RowAt 1362 565 d1362 [10,0,1,3] := by
  exact ⟨canonical_1362,by decide +kernel⟩

def d1363 : Nat → Nat := literalDigit n1363

private theorem value_1363 : value d1363 566 = n1363 := by
  decide +kernel

private theorem canonical_1363 :
    Canonical (orbit 196 1363) d1363 566 := by
  rw [orbit196_1363]
  exact literal_canonical n1363 566
    (by decide) (by decide +kernel) value_1363

private theorem row_1363 : RowAt 1363 566 d1363 [1,1,1,4] := by
  exact ⟨canonical_1363,by decide +kernel⟩

def d1364 : Nat → Nat := literalDigit n1364

private theorem value_1364 : value d1364 566 = n1364 := by
  decide +kernel

private theorem canonical_1364 :
    Canonical (orbit 196 1364) d1364 566 := by
  rw [orbit196_1364]
  exact literal_canonical n1364 566
    (by decide) (by decide +kernel) value_1364

private theorem row_1364 : RowAt 1364 566 d1364 [2,2,2,8] := by
  exact ⟨canonical_1364,by decide +kernel⟩

def d1365 : Nat → Nat := literalDigit n1365

private theorem value_1365 : value d1365 566 = n1365 := by
  decide +kernel

private theorem canonical_1365 :
    Canonical (orbit 196 1365) d1365 566 := by
  rw [orbit196_1365]
  exact literal_canonical n1365 566
    (by decide) (by decide +kernel) value_1365

private theorem row_1365 : RowAt 1365 566 d1365 [4,4,4,17] := by
  exact ⟨canonical_1365,by decide +kernel⟩

def d1366 : Nat → Nat := literalDigit n1366

private theorem value_1366 : value d1366 566 = n1366 := by
  decide +kernel

private theorem canonical_1366 :
    Canonical (orbit 196 1366) d1366 566 := by
  rw [orbit196_1366]
  exact literal_canonical n1366 566
    (by decide) (by decide +kernel) value_1366

private theorem row_1366 : RowAt 1366 566 d1366 [8,8,9,14] := by
  exact ⟨canonical_1366,by decide +kernel⟩

private theorem exit_1353 : carry (columnSum d1353 562) 562 = 0 := by
  exact actual_exit_from_widths 1353 562 562 d1353 d1354
    canonical_1353 canonical_1354

private theorem exit_1354 : carry (columnSum d1354 562) 562 = 0 := by
  exact actual_exit_from_widths 1354 562 562 d1354 d1355
    canonical_1354 canonical_1355

private theorem exit_1355 : carry (columnSum d1355 562) 562 = 1 := by
  exact actual_exit_from_widths 1355 562 563 d1355 d1356
    canonical_1355 canonical_1356

private theorem exit_1356 : carry (columnSum d1356 563) 563 = 0 := by
  exact actual_exit_from_widths 1356 563 563 d1356 d1357
    canonical_1356 canonical_1357

private theorem exit_1357 : carry (columnSum d1357 563) 563 = 0 := by
  exact actual_exit_from_widths 1357 563 563 d1357 d1358
    canonical_1357 canonical_1358

private theorem exit_1358 : carry (columnSum d1358 563) 563 = 0 := by
  exact actual_exit_from_widths 1358 563 563 d1358 d1359
    canonical_1358 canonical_1359

private theorem exit_1359 : carry (columnSum d1359 563) 563 = 0 := by
  exact actual_exit_from_widths 1359 563 563 d1359 d1360
    canonical_1359 canonical_1360

private theorem exit_1360 : carry (columnSum d1360 563) 563 = 1 := by
  exact actual_exit_from_widths 1360 563 564 d1360 d1361
    canonical_1360 canonical_1361

private theorem exit_1361 : carry (columnSum d1361 564) 564 = 1 := by
  exact actual_exit_from_widths 1361 564 565 d1361 d1362
    canonical_1361 canonical_1362

private theorem exit_1362 : carry (columnSum d1362 565) 565 = 1 := by
  exact actual_exit_from_widths 1362 565 566 d1362 d1363
    canonical_1362 canonical_1363

private theorem exit_1363 : carry (columnSum d1363 566) 566 = 0 := by
  exact actual_exit_from_widths 1363 566 566 d1363 d1364
    canonical_1363 canonical_1364

private theorem exit_1364 : carry (columnSum d1364 566) 566 = 0 := by
  exact actual_exit_from_widths 1364 566 566 d1364 d1365
    canonical_1364 canonical_1365

private theorem exit_1365 : carry (columnSum d1365 566) 566 = 0 := by
  exact actual_exit_from_widths 1365 566 566 d1365 d1366
    canonical_1365 canonical_1366

/-- Both older port rows and the entire retained actual window use exact times. -/
theorem window1356_actual_rows :
    RowAt 1353 562 d1353 [2,12,17,3] ∧
    RowAt 1354 562 d1354 [5,5,15,8] ∧
    RowAt 1355 562 d1355 [10,11,10,17] ∧
    RowAt 1356 563 d1356 [1,3,3,9] ∧
    RowAt 1357 563 d1357 [2,6,6,18] ∧
    RowAt 1358 563 d1358 [4,12,13,17] ∧
    RowAt 1359 563 d1359 [9,5,8,16] ∧
    RowAt 1360 563 d1360 [18,10,17,13] ∧
    RowAt 1361 564 d1361 [9,10,9,12] ∧
    RowAt 1362 565 d1362 [10,0,1,3] ∧
    RowAt 1363 566 d1363 [1,1,1,4] ∧
    RowAt 1364 566 d1364 [2,2,2,8] ∧
    RowAt 1365 566 d1365 [4,4,4,17] ∧
    RowAt 1366 566 d1366 [8,8,9,14] ∧
    [carry (columnSum d1353 562) 562,
     carry (columnSum d1354 562) 562,
     carry (columnSum d1355 562) 562,
     carry (columnSum d1356 563) 563,
     carry (columnSum d1357 563) 563,
     carry (columnSum d1358 563) 563,
     carry (columnSum d1359 563) 563,
     carry (columnSum d1360 563) 563,
     carry (columnSum d1361 564) 564,
     carry (columnSum d1362 565) 565,
     carry (columnSum d1363 566) 566,
     carry (columnSum d1364 566) 566,
     carry (columnSum d1365 566) 566] =
      [0,0,1,0,0,0,0,1,1,1,0,0,0] := by
  refine ⟨row_1353,row_1354,row_1355,row_1356,row_1357,row_1358,row_1359,row_1360,row_1361,row_1362,row_1363,row_1364,row_1365,row_1366,?_⟩
  simp only [exit_1353,exit_1354,exit_1355,exit_1356,exit_1357,exit_1358,exit_1359,exit_1360,exit_1361,exit_1362,exit_1363,exit_1364,exit_1365]

/-- The outer small coefficients do not satisfy the complete low-word condition. -/
theorem window1356_outer_small_not_full :
    Canonical (orbit 196 1366) d1366 566 ∧
      (∀ i, i < 3 → columnSum d1366 566 i ≤ 9) ∧
      columnSum d1366 566 3 = 14 ∧
      ¬ (∀ i, i < 566 → columnSum d1366 566 i ≤ 9) := by
  refine ⟨canonical_1366,?_,by decide +kernel,?_⟩
  · intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel
  · intro hsmall
    have hs := hsmall 3 (by decide)
    have hb : columnSum d1366 566 3 = 14 := by decide +kernel
    omega

end Actual196OneThreeOccurrence

#print axioms Actual196OneThreeOccurrence.window1356_actual_rows
#print axioms Actual196OneThreeOccurrence.window1356_outer_small_not_full
