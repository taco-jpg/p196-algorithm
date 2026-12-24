import P196.Boundaries.UniformCaps.UniformCapGluing.RightLowNineCells
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication

/-! Original low-frame nine-cell consequences as clauses on existing
five-bit coefficient variables. The physical theorem retains all exterior
carries and the actual crop; this module only translates its conclusions. -/
namespace N76RightLowNineEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightZeroTripleCoherence N76RightLowNineCells
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def nineCube (x : Nat) : Bool :=
  x.testBit 0 && Bool.not (x.testBit 1) && Bool.not (x.testBit 2) &&
    x.testBit 3 && Bool.not (x.testBit 4)

theorem nineCube_exact : ∀ x : Fin 19, nineCube x.val=true ↔ x.val=9 := by
  decide +kernel

def nineImageLiteral (x : Nat) (k : Fin 6) : Bool :=
  match k.val with
  | 0 => Bool.not (x.testBit 2)
  | 1 => Bool.not (x.testBit 0) || x.testBit 3
  | 2 => x.testBit 0 || Bool.not (x.testBit 3)
  | 3 => Bool.not (x.testBit 1) || x.testBit 4
  | 4 => x.testBit 1 || Bool.not (x.testBit 4)
  | _ => Bool.not (x.testBit 0) || Bool.not (x.testBit 1)

theorem nineImageLiterals_exact : ∀ x : Fin 32,
    (∀ k : Fin 6, nineImageLiteral x.val k=true) ↔
      x.val=0 ∨ x.val=9 ∨ x.val=18 := by
  decide +kernel

def bitEqualityLiteral (x y : Nat) (k : Fin 5) (direction : Bool) : Bool :=
  if direction then Bool.not (x.testBit k.val) || y.testBit k.val
  else x.testBit k.val || Bool.not (y.testBit k.val)

theorem bitEqualityLiteral_refl (x : Nat) (k : Fin 5) (direction : Bool) :
    bitEqualityLiteral x x k direction=true := by
  unfold bitEqualityLiteral
  cases x.testBit k.val <;> cases direction <;> rfl

def capNineImageClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 6) : Bool :=
  Bool.not (nineCube (coeff (R t) (j+1))) ||
  nineImageLiteral (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) k

def capNinePairClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 5) (direction : Bool) : Bool :=
  Bool.not (nineCube (coeff (R t) (j+1))) ||
  Bool.not (nineCube (coeff (R t) (j+2))) ||
  bitEqualityLiteral
    (coeff (R (nextPhase t)) (if Six.moving t then j else j+1))
    (coeff (R (nextPhase t)) (if Six.moving t then j+1 else j+2)) k direction

private theorem clause_of_guard (a out : Bool)
    (h : a=true → out=true) : (Bool.not a || out)=true := by
  cases a <;> simp_all

private theorem clause_of_guards (a b out : Bool)
    (h : a=true → b=true → out=true) :
    (Bool.not a || Bool.not b || out)=true := by
  cases a <;> cases b <;> simp_all

theorem right228_low_nine_image_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length) (k : Fin 6) :
    capNineImageClause R t j k=true := by
  unfold capNineImageClause
  apply clause_of_guard
  intro hg
  have hs := right228_coefficient_le18 R rotation h t (j+1)
  have h9 := (nineCube_exact (⟨coeff (R t) (j+1),by omega⟩ : Fin 19)).mp hg
  have he := (right228_low_nine_cells R rotation h t j hH hw h9).1
  have ht := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact (nineImageLiterals_exact
    (⟨coeff (R (nextPhase t)) (if Six.moving t then j else j+1),by omega⟩ :
      Fin 32)).mpr he k

theorem right228_low_nine_pair_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (k : Fin 5) (direction : Bool) :
    capNinePairClause R t j k direction=true := by
  unfold capNinePairClause
  apply clause_of_guards
  intro ha hb
  have hba := right228_coefficient_le18 R rotation h t (j+1)
  have hbb := right228_coefficient_le18 R rotation h t (j+2)
  have h9a := (nineCube_exact (⟨coeff (R t) (j+1),by omega⟩ : Fin 19)).mp ha
  have h9b := (nineCube_exact (⟨coeff (R t) (j+2),by omega⟩ : Fin 19)).mp hb
  have he := (right228_low_nine_cells R rotation h t j hH hw h9a).2 h9b
  simpa only [he] using bitEqualityLiteral_refl
    (coeff (R (nextPhase t)) (if Six.moving t then j+1 else j+2)) k direction

#print axioms nineCube_exact
#print axioms nineImageLiterals_exact
#print axioms bitEqualityLiteral_refl
#print axioms right228_low_nine_image_clause
#print axioms right228_low_nine_pair_clause
end N76RightLowNineEncoding
