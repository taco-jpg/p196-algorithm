import P196.Direct196Nongrowth.KFourUnitFourASevenP22Physical

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourASevenP22Physical

set_option autoImplicit false
set_option Elab.async false

example (s i : Nat) : coefficient s i =
    (match s with
      | 0 => ([6, 9, 0, 2, 0, 9, 3, 9, 9, 9, 15, 15, 9, 9, 9, 3, 9, 0, 2, 0, 9, 6] : List Nat).getD i 0
      | 1 => ([12, 18, 0, 4, 0, 18, 7, 9, 9, 9, 11, 11, 9, 9, 9, 7, 18, 0, 4, 0, 18, 12] : List Nat).getD i 0
      | 2 => ([3, 12, 9, 4, 4, 9, 16, 17, 9, 9, 1, 4, 1, 9, 9, 17, 16, 9, 4, 4, 9, 12, 3] : List Nat).getD i 0
      | 3 => ([7, 4, 9, 9, 9, 9, 13, 15, 9, 9, 3, 8, 3, 9, 9, 15, 13, 9, 9, 9, 9, 4, 7] : List Nat).getD i 0
      | 4 => ([14, 9, 9, 9, 9, 9, 7, 11, 9, 9, 7, 16, 7, 9, 9, 11, 7, 9, 9, 9, 9, 9, 14] : List Nat).getD i 0
      | 5 => ([5, 4, 9, 9, 9, 9, 17, 9, 1, 9, 17, 14, 14, 17, 9, 1, 9, 17, 9, 9, 9, 9, 4, 5] : List Nat).getD i 0
      | 6 => ([10, 9, 9, 9, 9, 9, 14, 9, 4, 9, 15, 10, 10, 15, 9, 4, 9, 14, 9, 9, 9, 9, 9, 10] : List Nat).getD i 0
      | 7 => ([1, 1, 0, 0, 0, 0, 5, 4, 14, 14, 5, 7, 2, 7, 5, 14, 14, 4, 5, 0, 0, 0, 0, 1, 1] : List Nat).getD i 0
      | 8 => ([2, 2, 0, 0, 0, 0, 10, 9, 9, 9, 11, 14, 4, 14, 11, 9, 9, 9, 10, 0, 0, 0, 0, 2, 2] : List Nat).getD i 0
      | 9 => ([4, 4, 0, 0, 0, 1, 1, 0, 0, 0, 4, 9, 10, 9, 4, 0, 0, 0, 1, 1, 0, 0, 0, 4, 4] : List Nat).getD i 0
      | 10 => ([8, 8, 0, 0, 0, 2, 2, 0, 0, 0, 9, 9, 0, 9, 9, 0, 0, 0, 2, 2, 0, 0, 0, 8, 8] : List Nat).getD i 0
      | 11 => ([16, 16, 0, 0, 0, 4, 4, 0, 0, 0, 18, 18, 0, 18, 18, 0, 0, 0, 4, 4, 0, 0, 0, 16, 16] : List Nat).getD i 0
      | _ => 0) := rfl

example (s : Nat) : width s =
    (([22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 25, 25] : List Nat).getD s 0) := rfl

example (s : Nat) : integer s =
    (([3600000000699993902033, 6902094000659993902096, 13804188000219998804192, 42945077991420086945023, 75000045993840063999947, 149999981998680018000004, 550000792085579207999945, 1100000495061159505000000, 1100005554572765445000011, 2200011000245520000000022, 4400011000500940001100044, 8800022000990990002200088] : List Nat).getD s 0) := rfl

example (s i : Nat) : digit s i =
    (match s with
      | 0 => ([3, 3, 0, 2, 0, 9, 3, 9, 9, 9, 9, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3] : List Nat).getD i 0
      | 1 => ([6, 9, 0, 2, 0, 9, 3, 9, 9, 9, 5, 6, 0, 0, 0, 4, 9, 0, 2, 0, 9, 6] : List Nat).getD i 0
      | 2 => ([2, 9, 1, 4, 0, 8, 8, 9, 9, 9, 1, 2, 0, 0, 0, 8, 8, 1, 4, 0, 8, 3, 1] : List Nat).getD i 0
      | 3 => ([3, 2, 0, 5, 4, 9, 6, 8, 0, 0, 2, 4, 1, 9, 9, 7, 7, 0, 5, 4, 9, 2, 4] : List Nat).getD i 0
      | 4 => ([7, 4, 9, 9, 9, 9, 3, 6, 0, 0, 4, 8, 3, 9, 9, 5, 4, 0, 0, 0, 0, 5, 7] : List Nat).getD i 0
      | 5 => ([4, 0, 0, 0, 0, 0, 8, 1, 0, 0, 8, 6, 8, 9, 9, 1, 8, 9, 9, 9, 9, 9, 4, 1] : List Nat).getD i 0
      | 6 => ([5, 4, 9, 9, 9, 9, 7, 0, 2, 9, 7, 5, 5, 8, 0, 2, 9, 7, 0, 0, 0, 0, 5, 5] : List Nat).getD i 0
      | 7 => ([0, 0, 0, 0, 0, 0, 5, 0, 5, 9, 5, 1, 1, 6, 0, 5, 9, 4, 0, 0, 0, 0, 0, 1, 1] : List Nat).getD i 0
      | 8 => ([1, 1, 0, 0, 0, 0, 5, 4, 4, 5, 6, 7, 2, 7, 5, 4, 5, 5, 5, 0, 0, 0, 0, 1, 1] : List Nat).getD i 0
      | 9 => ([2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2] : List Nat).getD i 0
      | 10 => ([4, 4, 0, 0, 0, 1, 1, 0, 0, 0, 4, 9, 0, 0, 5, 0, 0, 0, 1, 1, 0, 0, 0, 4, 4] : List Nat).getD i 0
      | 11 => ([8, 8, 0, 0, 0, 2, 2, 0, 0, 0, 9, 9, 0, 9, 9, 0, 0, 0, 2, 2, 0, 0, 0, 8, 8] : List Nat).getD i 0
      | _ => 0) := rfl

example (s : Nat) : mode s =
    (([0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0] : List Nat).getD s 0) := rfl

example : PhysicalCertificate ↔
  ((∀ s : Fin 12, Canonical (integer s.val) (digit s.val) (width s.val)) ∧
  (∀ s : Fin 12, Admissible (width s.val) (coefficient s.val)) ∧
  (∀ s : Fin 12, ∀ i, i < width s.val →
    columnSum (digit s.val) (width s.val) i = coefficient s.val i) ∧
  (∀ s : Fin 11, carry (coefficient s.val) (width s.val) = mode s.val ∧
    nextWidth (coefficient s.val) (width s.val) = width (s.val + 1) ∧
    ∀ i, i < width (s.val + 1) →
      nextColumns (coefficient s.val) (width s.val) i = coefficient (s.val + 1) i) ∧
  (∀ s : Fin 11, step (integer s.val) = integer (s.val + 1)) ∧
  (∀ s : Fin 11, ¬ Palindrome (integer s.val)) ∧
  Palindrome (integer 11) ∧
  (∀ i, i < 25 → coefficient 10 i ≤ 9) ∧
  integer 0 = 3600000000699993902033 ∧ integer 0 % 99 = 44 ∧
  integer 11 = 8800022000990990002200088) := Iff.rfl

example : PhysicalCertificate := physical_certificate

example (i : Nat) (hi : i ≤ 11) : orbit (integer 0) i = integer i :=
  local_orbit i hi

example :
    coefficient 0 6 = 3 ∧ coefficient 1 5 = 18 ∧ coefficient 1 6 = 7 ∧
    coefficient 2 6 = 16 ∧ coefficient 3 6 = 13 ∧ coefficient 4 6 = 7 ∧
    coefficient 5 6 = 17 ∧ coefficient 6 6 = 14 ∧ coefficient 7 6 = 5 ∧
    coefficient 3 7 = 15 ∧ carry (coefficient 3) (23 - 8) = 0 ∧
    coefficient 7 8 = 14 ∧ coefficient 0 10 = 15 ∧
    (∀ i, i < 10 → coefficient 0 i ≤ 9) ∧
    6 < 10 ∧ 8 < 10 ∧ 2 * 10 < 22 ∧ 2 * 8 < 25 :=
  a7_coordinates

example :
    coefficient 0 10 = 15 ∧ coefficient 1 10 = 11 ∧
    coefficient 2 10 = 1 ∧ coefficient 3 10 = 3 ∧
    coefficient 4 10 = 7 ∧ coefficient 5 10 = 17 ∧ coefficient 6 10 = 15 ∧
    coefficient 7 10 = 5 ∧ coefficient 8 10 = 11 ∧
    coefficient 9 10 = 4 ∧ coefficient 10 10 = 9 ∧
    backCarry (coefficient 9) 25 10 = 0 ∧
    carry (coefficient 7) 10 = 1 ∧ backCarry (coefficient 7) 25 10 = 0 ∧
    carry (coefficient 8) 10 = 1 ∧ backCarry (coefficient 8) 25 10 = 1 ∧
    carry (coefficient 9) 10 = 0 ∧ 2 * 10 < 25 :=
  reset_coordinates

#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.coefficient
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.width
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.integer
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.digit
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.mode
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.PhysicalCertificate
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.physical_certificate
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.local_orbit
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.a7_coordinates
#print axioms Direct196Nongrowth.KFourUnitFourASevenP22Physical.reset_coordinates
