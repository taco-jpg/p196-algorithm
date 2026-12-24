import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.ResetTiles
import P196.Boundaries.Seam76.LiteralBridge.AlternatingTransport
import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-! Exact two-edge charge constraints at the selected spatial-eight cap root.
All raw frames and complete collar words are explicit. The later RootCharge
adapter connects these constants to the actual original228-clock tables.
The existing frame_charge, reset-collar exits, and accepted_shape_width are
reused; no normalization or width theorem is re-proved here. -/
namespace N228SpatialEightB.RootChargeLocal
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge
open PeriodicCapGluing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def right226Word : List Nat := [16, 5, 6, 2, 14, 1, 16, 0]

def right226Tile : ResetTile where
  word := right226Word
  first := 16
  second := 5
  last := 0
  rest := [6, 2, 14, 1, 16, 0]
  init := [16, 5, 6, 2, 14, 1, 16]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [right226Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide

def right226Frame : LiteralFrame where

  lowIn := 0

  highIn := 1

  move := 0

  lowHead0 := [0]

  highLeft0 := [1]

  highRight0 := []

  prefix0 := true

  suffix0 := true

  lowHead1 := [1]

  highLeft1 := [1]

  highRight1 := []

  prefix1 := true

  suffix1 := true

  targetLeft := []

  targetRight := [2]

theorem right226_shape : N76UniformCapGluing.Shape right226Frame := by
  constructor <;> decide

def right227Word : List Nat := [7, 12, 11, 8, 7, 6, 8, 7]

def right227Tile : ResetTile where
  word := right227Word
  first := 7
  second := 12
  last := 7
  rest := [11, 8, 7, 6, 8, 7]
  init := [7, 12, 11, 8, 7, 6, 8]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [right227Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide

def right227Frame : LiteralFrame where

  lowIn := 0

  highIn := 0

  move := 1

  lowHead0 := [2]

  highLeft0 := []

  highRight0 := [2]

  prefix0 := true

  suffix0 := true

  lowHead1 := [3]

  highLeft1 := []

  highRight1 := [2]

  prefix1 := true

  suffix1 := true

  targetLeft := [15]

  targetRight := []

theorem right227_shape : N76UniformCapGluing.Shape right227Frame := by
  constructor <;> decide

def right228Word : List Nat := [5, 3, 17, 14, 12, 16, 14, 15]

def right228Tile : ResetTile where
  word := right228Word
  first := 5
  second := 3
  last := 15
  rest := [17, 14, 12, 16, 14, 15]
  init := [5, 3, 17, 14, 12, 16, 14]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [right228Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide

def left226Word : List Nat := [14, 1, 16, 0, 16, 5, 6, 2]

def left226Tile : ResetTile where
  word := left226Word
  first := 14
  second := 1
  last := 2
  rest := [16, 0, 16, 5, 6, 2]
  init := [14, 1, 16, 0, 16, 5, 6]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [left226Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide

def left226Frame : LiteralFrame where

  lowIn := 0

  highIn := 1

  move := 0

  lowHead0 := [4]

  highLeft0 := [5]

  highRight0 := []

  prefix0 := true

  suffix0 := true

  lowHead1 := [4]

  highLeft1 := [6]

  highRight1 := []

  prefix1 := true

  suffix1 := true

  targetLeft := []

  targetRight := [7]

theorem left226_shape : N76UniformCapGluing.Shape left226Frame := by
  constructor <;> decide

def left227Word : List Nat := [7, 6, 8, 7, 7, 12, 11, 8]

def left227Tile : ResetTile where
  word := left227Word
  first := 7
  second := 6
  last := 8
  rest := [8, 7, 7, 12, 11, 8]
  init := [7, 6, 8, 7, 7, 12, 11]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [left227Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide

def left227Frame : LiteralFrame where

  lowIn := 1

  highIn := 0

  move := 1

  lowHead0 := [7]

  highLeft0 := []

  highRight0 := [7]

  prefix0 := true

  suffix0 := true

  lowHead1 := [7]

  highLeft1 := []

  highRight1 := [7]

  prefix1 := false

  suffix1 := true

  targetLeft := [13]

  targetRight := []

theorem left227_shape : N76UniformCapGluing.Shape left227Frame := by
  constructor <;> decide

def left228Word : List Nat := [12, 16, 14, 15, 5, 3, 17, 14]

def left228Tile : ResetTile where
  word := left228Word
  first := 12
  second := 16
  last := 14
  rest := [14, 15, 5, 3, 17, 14]
  init := [12, 16, 14, 15, 5, 3, 17]
  head_form := rfl
  last_form := rfl
  bound := by
    intro x hx
    simp only [left228Word,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  first_reset := by decide
  second_reset := by decide
  last_reset := by decide


end N228SpatialEightB.RootChargeLocal
