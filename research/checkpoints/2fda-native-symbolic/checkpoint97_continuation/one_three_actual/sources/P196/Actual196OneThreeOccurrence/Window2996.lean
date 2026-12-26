import P196.Actual196OneThreeOccurrence.At3006
import P196.Actual196OneThreeOccurrence.Profile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Actual196OneThreeOccurrence

open Lychrel196 DecimalDigits FoldedDecimal

/-! Exact actual-row controls. These observations do not assert a complete
small coefficient word, a first palindrome time, or a global exclusion. -/

def d2993 : Nat → Nat := literalDigit n2993

private theorem value_2993 : value d2993 1267 = n2993 := by
  decide +kernel

private theorem canonical_2993 :
    Canonical (orbit 196 2993) d2993 1267 := by
  rw [orbit196_2993]
  exact literal_canonical n2993 1267
    (by decide) (by decide +kernel) value_2993

private theorem row_2993 : RowAt 2993 1267 d2993 [2,12,14,13] := by
  exact ⟨canonical_2993,by decide +kernel⟩

def d2994 : Nat → Nat := literalDigit n2994

private theorem value_2994 : value d2994 1267 = n2994 := by
  decide +kernel

private theorem canonical_2994 :
    Canonical (orbit 196 2994) d2994 1267 := by
  rw [orbit196_2994]
  exact literal_canonical n2994 1267
    (by decide) (by decide +kernel) value_2994

private theorem row_2994 : RowAt 2994 1267 d2994 [5,5,10,7] := by
  exact ⟨canonical_2994,by decide +kernel⟩

def d2995 : Nat → Nat := literalDigit n2995

private theorem value_2995 : value d2995 1267 = n2995 := by
  decide +kernel

private theorem canonical_2995 :
    Canonical (orbit 196 2995) d2995 1267 := by
  rw [orbit196_2995]
  exact literal_canonical n2995 1267
    (by decide) (by decide +kernel) value_2995

private theorem row_2995 : RowAt 2995 1267 d2995 [10,11,0,16] := by
  exact ⟨canonical_2995,by decide +kernel⟩

def d2996 : Nat → Nat := literalDigit n2996

private theorem value_2996 : value d2996 1268 = n2996 := by
  decide +kernel

private theorem canonical_2996 :
    Canonical (orbit 196 2996) d2996 1268 := by
  rw [orbit196_2996]
  exact literal_canonical n2996 1268
    (by decide) (by decide +kernel) value_2996

private theorem row_2996 : RowAt 2996 1268 d2996 [1,3,2,7] := by
  exact ⟨canonical_2996,by decide +kernel⟩

def d2997 : Nat → Nat := literalDigit n2997

private theorem value_2997 : value d2997 1268 = n2997 := by
  decide +kernel

private theorem canonical_2997 :
    Canonical (orbit 196 2997) d2997 1268 := by
  rw [orbit196_2997]
  exact literal_canonical n2997 1268
    (by decide) (by decide +kernel) value_2997

private theorem row_2997 : RowAt 2997 1268 d2997 [2,6,4,15] := by
  exact ⟨canonical_2997,by decide +kernel⟩

def d2998 : Nat → Nat := literalDigit n2998

private theorem value_2998 : value d2998 1268 = n2998 := by
  decide +kernel

private theorem canonical_2998 :
    Canonical (orbit 196 2998) d2998 1268 := by
  rw [orbit196_2998]
  exact literal_canonical n2998 1268
    (by decide) (by decide +kernel) value_2998

private theorem row_2998 : RowAt 2998 1268 d2998 [4,12,9,11] := by
  exact ⟨canonical_2998,by decide +kernel⟩

def d2999 : Nat → Nat := literalDigit n2999

private theorem value_2999 : value d2999 1268 = n2999 := by
  decide +kernel

private theorem canonical_2999 :
    Canonical (orbit 196 2999) d2999 1268 := by
  rw [orbit196_2999]
  exact literal_canonical n2999 1268
    (by decide) (by decide +kernel) value_2999

private theorem row_2999 : RowAt 2999 1268 d2999 [9,5,0,3] := by
  exact ⟨canonical_2999,by decide +kernel⟩

def d3000 : Nat → Nat := literalDigit n3000

private theorem value_3000 : value d3000 1268 = n3000 := by
  decide +kernel

private theorem canonical_3000 :
    Canonical (orbit 196 3000) d3000 1268 := by
  rw [orbit196_3000]
  exact literal_canonical n3000 1268
    (by decide) (by decide +kernel) value_3000

private theorem row_3000 : RowAt 3000 1268 d3000 [18,10,0,7] := by
  exact ⟨canonical_3000,by decide +kernel⟩

def d3001 : Nat → Nat := literalDigit n3001

private theorem value_3001 : value d3001 1269 = n3001 := by
  decide +kernel

private theorem canonical_3001 :
    Canonical (orbit 196 3001) d3001 1269 := by
  rw [orbit196_3001]
  exact literal_canonical n3001 1269
    (by decide) (by decide +kernel) value_3001

private theorem row_3001 : RowAt 3001 1269 d3001 [9,10,1,7] := by
  exact ⟨canonical_3001,by decide +kernel⟩

def d3002 : Nat → Nat := literalDigit n3002

private theorem value_3002 : value d3002 1270 = n3002 := by
  decide +kernel

private theorem canonical_3002 :
    Canonical (orbit 196 3002) d3002 1270 := by
  rw [orbit196_3002]
  exact literal_canonical n3002 1270
    (by decide) (by decide +kernel) value_3002

private theorem row_3002 : RowAt 3002 1270 d3002 [10,0,2,8] := by
  exact ⟨canonical_3002,by decide +kernel⟩

def d3003 : Nat → Nat := literalDigit n3003

private theorem value_3003 : value d3003 1271 = n3003 := by
  decide +kernel

private theorem canonical_3003 :
    Canonical (orbit 196 3003) d3003 1271 := by
  rw [orbit196_3003]
  exact literal_canonical n3003 1271
    (by decide) (by decide +kernel) value_3003

private theorem row_3003 : RowAt 3003 1271 d3003 [1,1,2,10] := by
  exact ⟨canonical_3003,by decide +kernel⟩

def d3004 : Nat → Nat := literalDigit n3004

private theorem value_3004 : value d3004 1271 = n3004 := by
  decide +kernel

private theorem canonical_3004 :
    Canonical (orbit 196 3004) d3004 1271 := by
  rw [orbit196_3004]
  exact literal_canonical n3004 1271
    (by decide) (by decide +kernel) value_3004

private theorem row_3004 : RowAt 3004 1271 d3004 [2,2,5,1] := by
  exact ⟨canonical_3004,by decide +kernel⟩

def d3005 : Nat → Nat := literalDigit n3005

private theorem value_3005 : value d3005 1271 = n3005 := by
  decide +kernel

private theorem canonical_3005 :
    Canonical (orbit 196 3005) d3005 1271 := by
  rw [orbit196_3005]
  exact literal_canonical n3005 1271
    (by decide) (by decide +kernel) value_3005

private theorem row_3005 : RowAt 3005 1271 d3005 [4,4,10,2] := by
  exact ⟨canonical_3005,by decide +kernel⟩

def d3006 : Nat → Nat := literalDigit n3006

private theorem value_3006 : value d3006 1271 = n3006 := by
  decide +kernel

private theorem canonical_3006 :
    Canonical (orbit 196 3006) d3006 1271 := by
  rw [orbit196_3006]
  exact literal_canonical n3006 1271
    (by decide) (by decide +kernel) value_3006

private theorem row_3006 : RowAt 3006 1271 d3006 [8,9,0,6] := by
  exact ⟨canonical_3006,by decide +kernel⟩

private theorem exit_2993 : carry (columnSum d2993 1267) 1267 = 0 := by
  exact actual_exit_from_widths 2993 1267 1267 d2993 d2994
    canonical_2993 canonical_2994

private theorem exit_2994 : carry (columnSum d2994 1267) 1267 = 0 := by
  exact actual_exit_from_widths 2994 1267 1267 d2994 d2995
    canonical_2994 canonical_2995

private theorem exit_2995 : carry (columnSum d2995 1267) 1267 = 1 := by
  exact actual_exit_from_widths 2995 1267 1268 d2995 d2996
    canonical_2995 canonical_2996

private theorem exit_2996 : carry (columnSum d2996 1268) 1268 = 0 := by
  exact actual_exit_from_widths 2996 1268 1268 d2996 d2997
    canonical_2996 canonical_2997

private theorem exit_2997 : carry (columnSum d2997 1268) 1268 = 0 := by
  exact actual_exit_from_widths 2997 1268 1268 d2997 d2998
    canonical_2997 canonical_2998

private theorem exit_2998 : carry (columnSum d2998 1268) 1268 = 0 := by
  exact actual_exit_from_widths 2998 1268 1268 d2998 d2999
    canonical_2998 canonical_2999

private theorem exit_2999 : carry (columnSum d2999 1268) 1268 = 0 := by
  exact actual_exit_from_widths 2999 1268 1268 d2999 d3000
    canonical_2999 canonical_3000

private theorem exit_3000 : carry (columnSum d3000 1268) 1268 = 1 := by
  exact actual_exit_from_widths 3000 1268 1269 d3000 d3001
    canonical_3000 canonical_3001

private theorem exit_3001 : carry (columnSum d3001 1269) 1269 = 1 := by
  exact actual_exit_from_widths 3001 1269 1270 d3001 d3002
    canonical_3001 canonical_3002

private theorem exit_3002 : carry (columnSum d3002 1270) 1270 = 1 := by
  exact actual_exit_from_widths 3002 1270 1271 d3002 d3003
    canonical_3002 canonical_3003

private theorem exit_3003 : carry (columnSum d3003 1271) 1271 = 0 := by
  exact actual_exit_from_widths 3003 1271 1271 d3003 d3004
    canonical_3003 canonical_3004

private theorem exit_3004 : carry (columnSum d3004 1271) 1271 = 0 := by
  exact actual_exit_from_widths 3004 1271 1271 d3004 d3005
    canonical_3004 canonical_3005

private theorem exit_3005 : carry (columnSum d3005 1271) 1271 = 0 := by
  exact actual_exit_from_widths 3005 1271 1271 d3005 d3006
    canonical_3005 canonical_3006

/-- Both older port rows and the entire retained actual window use exact times. -/
theorem window2996_actual_rows :
    RowAt 2993 1267 d2993 [2,12,14,13] ∧
    RowAt 2994 1267 d2994 [5,5,10,7] ∧
    RowAt 2995 1267 d2995 [10,11,0,16] ∧
    RowAt 2996 1268 d2996 [1,3,2,7] ∧
    RowAt 2997 1268 d2997 [2,6,4,15] ∧
    RowAt 2998 1268 d2998 [4,12,9,11] ∧
    RowAt 2999 1268 d2999 [9,5,0,3] ∧
    RowAt 3000 1268 d3000 [18,10,0,7] ∧
    RowAt 3001 1269 d3001 [9,10,1,7] ∧
    RowAt 3002 1270 d3002 [10,0,2,8] ∧
    RowAt 3003 1271 d3003 [1,1,2,10] ∧
    RowAt 3004 1271 d3004 [2,2,5,1] ∧
    RowAt 3005 1271 d3005 [4,4,10,2] ∧
    RowAt 3006 1271 d3006 [8,9,0,6] ∧
    [carry (columnSum d2993 1267) 1267,
     carry (columnSum d2994 1267) 1267,
     carry (columnSum d2995 1267) 1267,
     carry (columnSum d2996 1268) 1268,
     carry (columnSum d2997 1268) 1268,
     carry (columnSum d2998 1268) 1268,
     carry (columnSum d2999 1268) 1268,
     carry (columnSum d3000 1268) 1268,
     carry (columnSum d3001 1269) 1269,
     carry (columnSum d3002 1270) 1270,
     carry (columnSum d3003 1271) 1271,
     carry (columnSum d3004 1271) 1271,
     carry (columnSum d3005 1271) 1271] =
      [0,0,1,0,0,0,0,1,1,1,0,0,0] := by
  refine ⟨row_2993,row_2994,row_2995,row_2996,row_2997,row_2998,row_2999,row_3000,row_3001,row_3002,row_3003,row_3004,row_3005,row_3006,?_⟩
  simp only [exit_2993,exit_2994,exit_2995,exit_2996,exit_2997,exit_2998,exit_2999,exit_3000,exit_3001,exit_3002,exit_3003,exit_3004,exit_3005]

/-- The outer small coefficients do not satisfy the complete low-word condition. -/
theorem window2996_outer_small_not_full :
    Canonical (orbit 196 3006) d3006 1271 ∧
      (∀ i, i < 4 → columnSum d3006 1271 i ≤ 9) ∧
      columnSum d3006 1271 4 = 11 ∧
      ¬ (∀ i, i < 1271 → columnSum d3006 1271 i ≤ 9) := by
  refine ⟨canonical_3006,?_,by decide +kernel,?_⟩
  · intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro hsmall
    have hs := hsmall 4 (by decide)
    have hb : columnSum d3006 1271 4 = 11 := by decide +kernel
    omega

end Actual196OneThreeOccurrence

#print axioms Actual196OneThreeOccurrence.window2996_actual_rows
#print axioms Actual196OneThreeOccurrence.window2996_outer_small_not_full
