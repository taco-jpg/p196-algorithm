import P196.Boundaries.UniformCaps.UniformCapGluing.RightLowNineOneSided
import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParityEncoding
import P196.Boundaries.UniformCaps.UniformCapGluing.RightLowNineEncoding

/-! Five source-cube clauses encode the accepted one-sided nine-image
restriction on existing coefficient bits. The source neighbour on the right
is unrestricted. Combined with the prior image-set and parity facts, these
clauses recover the exact two-neighbour image whenever both differ from nine. -/
namespace N76RightLowNineOneSidedEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightZeroTripleCoherence N76RightAlignedParityEncoding
open N76RightLowNineEncoding N76RightLowNineOneSided

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def oneSidedImageLiteral (x : Nat) (k : Fin 5) : Bool :=
  if cubeClass k=0 then x.testBit 0 || x.testBit 1
  else Bool.not (x.testBit 1)

theorem oneSidedImageLiteral_of_sum : ∀ x : Fin 19, ∀ k : Fin 5,
    (x.val+9*cubeClass k=9 ∨ x.val+9*cubeClass k=18) →
    oneSidedImageLiteral x.val k=true := by
  decide +kernel

/-- The old image set, neighbour parity, and a single one-sided literal
already determine the exact image. No thirteen-pair enumeration is needed. -/
theorem nine_image_one_sided_basis : ∀ x : Fin 19, ∀ a c : Fin 2,
    (x.val=0 ∨ x.val=9 ∨ x.val=18) →
    x.val%2=(a.val+c.val)%2 →
    (if a.val=0 then x.val.testBit 0 || x.val.testBit 1
      else Bool.not (x.val.testBit 1))=true →
    x.val=18-9*(a.val+c.val) := by
  decide +kernel

def capNineOneSidedClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 5) : Bool :=
  Bool.not (neighbourCube (coeff (R t) j) k) ||
  Bool.not (nineCube (coeff (R t) (j+1))) ||
  oneSidedImageLiteral
    (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) k

private theorem clause_of_guards (a b out : Bool)
    (h : a=true → b=true → out=true) :
    (Bool.not a || Bool.not b || out)=true := by
  cases a <;> cases b <;> simp_all

/-- Five clauses for every actual low frame. At width seventeen the
two-cell premise allows all sixteen left-neighbour/middle-nine windows.
There is no extra condition on the actual right neighbour. -/
theorem right228_low_nine_one_sided_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) (k : Fin 5) :
    capNineOneSidedClause R t j k=true := by
  unfold capNineOneSidedClause
  apply clause_of_guards
  intro ha hm
  have hba := right228_coefficient_le18 R rotation h t j
  have hbm := right228_coefficient_le18 R rotation h t (j+1)
  have hleft := neighbourCube_sound (⟨coeff (R t) j,by omega⟩ : Fin 19) k ha
  have h9 := (nineCube_exact (⟨coeff (R t) (j+1),by omega⟩ : Fin 19)).mp hm
  have he := right228_low_nine_left_neighbour R rotation h t j hH hw h9 hleft.1
  rw [hleft.2] at he
  have ht := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact oneSidedImageLiteral_of_sum
    (⟨coeff (R (nextPhase t)) (if Six.moving t then j else j+1),by omega⟩ : Fin 19) k he

#print axioms oneSidedImageLiteral_of_sum
#print axioms nine_image_one_sided_basis
#print axioms right228_low_nine_one_sided_clause
end N76RightLowNineOneSidedEncoding
