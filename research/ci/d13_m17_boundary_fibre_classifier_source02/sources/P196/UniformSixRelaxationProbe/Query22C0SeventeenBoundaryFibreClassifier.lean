import Lean

/-! A finite necessary boundary-fibre classifier for the six retained M17
depth-fourteen fibres. All literal data below come from the one saved
48-tuple diagnostic. This module contains no physical attachment.

The phase index p : Fin 4 denotes the actual even phase 2*p.val.
The fibre index is zero-based. The fourteen retained triples are explicit.
A successful finite predicate is not a physical realizability claim. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Coordinates in the exact original Fibre order:
A15,14; L15,14; A16,14; A17,13; L17,13; A18,13; L18,12; H18,13; A19,12. -/
structure FibreData where
  s : Nat
  e : Nat
  z : Nat
  a : Nat
  l : Nat
  x : Nat
  b : Nat
  h : Nat
  y : Nat
  deriving DecidableEq, Repr

def outerLastTable : List Nat := [13,11,4,10,1,10,1,6]
def boundaryInletTable : List Nat := [1,1,0,1,0,1,0,0]

def fibreTable : List FibreData :=
  [⟨10,1,1,11,0,2,0,0,9⟩,
   ⟨11,1,3,13,1,7,0,0,14⟩,
   ⟨12,0,4,14,0,8,0,0,15⟩,
   ⟨12,1,5,15,1,11,1,1,9⟩,
   ⟨14,0,8,18,0,16,1,1,14⟩,
   ⟨14,0,8,18,1,17,1,1,15⟩]

def outerLast (index : Fin 8) : Nat := outerLastTable.get index
def boundaryInlet (index : Fin 8) : Nat := boundaryInletTable.get index
def fibreData (index : Fin 6) : FibreData := fibreTable.get index

def phaseAt (phase : Fin 4) (offset : Nat) : Fin 8 :=
  ⟨(2*phase.val+offset)%8, Nat.mod_lt _ (by decide)⟩

def inletAt (rotation : Fin 2) (phase : Fin 4) (offset : Nat) : Nat :=
  let value := boundaryInlet (phaseAt phase offset)
  if rotation.val=0 then value else 1-value

def outerAt (rotation : Fin 2) (phase : Fin 4) (offset : Nat) : Nat :=
  let value := outerLast (phaseAt phase offset)
  if rotation.val=0 then value else 18-value

/-- Trace coordinates are offsets from row16 and its source-origin column.
In particular, high32 is H19 at depth12, not H19 at depth11. -/
structure Trace where
  a10 : Nat
  low11 : Nat
  a20 : Nat
  low21 : Nat
  high20 : Nat
  a30 : Nat
  a31 : Nat
  low31 : Nat
  low32 : Nat
  high32 : Nat
  high31 : Nat
  a40 : Nat
  a41 : Nat
  low41 : Nat
  low42 : Nat
  a42 : Nat
  deriving DecidableEq, Repr

def trace (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6) : Trace :=
  let input := fibreData fibre
  let a10 := (input.z+inletAt rotation phase 0)%10+(outerAt rotation phase 0)%10
  let low11 := (a10+inletAt rotation phase 1)/10
  let a20 := (a10+inletAt rotation phase 1)%10+(a10+1)%10
  let low21 := (a20+inletAt rotation phase 2)/10
  let high20 := (a20+input.b)/10
  let a30 := (a20+inletAt rotation phase 2)%10+(outerAt rotation phase 2+high20)%10
  let a31 := (input.x+low21)%10+(a20+input.b)%10
  let low31 := (a30+inletAt rotation phase 3)/10
  let low32 := (a31+low31)/10
  let high32 := input.y/10
  let high31 := (a31+high32)/10
  let a40 := (a30+inletAt rotation phase 3)%10+(a30+high31)%10
  let a41 := (a31+low31)%10+(a31+high32)%10
  let low41 := (a40+inletAt rotation phase 4)/10
  let low42 := (a41+low41)/10
  let a42 := (input.y+low32)%10+input.y%10
  ⟨a10,low11,a20,low21,high20,a30,a31,low31,low32,
    high32,high31,a40,a41,low41,low42,a42⟩

/-- Exactly the eight saved necessary cuts. The physical attachment must
supply source-origin equality, the flat four-step window and the same-array
fibre/recurrence transport before applying this finite classifier. -/
def Necessary (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6) : Prop :=
  let input := fibreData fibre
  let tr := trace rotation phase fibre
  (input.z+inletAt rotation phase 0)/10=0 ∧
  (input.z+1)/10=0 ∧
  tr.low11=input.l ∧
  input.a/10=1 ∧
  (input.x+tr.low21)/10=input.b ∧
  (input.x+1)/10=input.b ∧
  (input.y+tr.low32)/10=1 ∧
  (tr.a42+tr.low42)/10=1

instance (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6) :
    Decidable (Necessary rotation phase fibre) := by
  unfold Necessary
  infer_instance

/-- Triples are (rotation parity, even-phase index, zero-based fibre index).
The physical even phase is twice the middle coordinate. -/
def survivorTriples : List (Nat × Nat × Nat) :=
  [(0,0,2),(0,0,5),
   (0,1,2),(0,1,5),
   (0,2,2),(0,2,5),
   (0,3,2),
   (1,0,2),(1,0,5),
   (1,1,2),(1,1,5),
   (1,2,3),(1,2,5),
   (1,3,5)]

def Classified (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6) : Prop :=
  (rotation.val,phase.val,fibre.val) ∈ survivorTriples

instance (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6) :
    Decidable (Classified rotation phase fibre) := by
  unfold Classified
  infer_instance

/-- A local computable finite-universal decision procedure. This avoids
reliance on any classical or project-specific finite-quantifier instance. -/
private def finiteForallDecision :
    (n : Nat) → (p : Fin n → Prop) →
      ((i : Fin n) → Decidable (p i)) → Decidable (∀ i, p i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n+1, p, inst =>
    match inst 0 with
    | isFalse missing => isFalse (fun all => missing (all 0))
    | isTrue zero =>
      match finiteForallDecision n (fun i => p i.succ) (fun i => inst i.succ) with
      | isFalse missing => isFalse (fun all => missing (fun i => all i.succ))
      | isTrue rest => isTrue (Fin.cases zero rest)

local instance (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) :=
  finiteForallDecision n p (fun _i => inferInstance)

/-- Three cuts follow from the literal six-fibre table alone. -/
theorem intrinsic_cuts :
    ∀ fibre : Fin 6,
      ((fibreData fibre).z+1)/10=0 ∧
      (fibreData fibre).a/10=1 ∧
      ((fibreData fibre).x+1)/10=(fibreData fibre).b := by
  decide +kernel

/-- Kernel-checkable classification of the 2*4*6 finite inputs.
This classifies Necessary only; no physical sufficiency is asserted. -/
theorem classification :
    ∀ (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6),
      Necessary rotation phase fibre ↔ Classified rotation phase fibre := by
  decide +kernel

private theorem classified_indices :
    ∀ (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6),
      Classified rotation phase fibre →
      (fibre.val=2 ∨ fibre.val=3 ∨ fibre.val=5) ∧
      (fibre.val≠0 ∧ fibre.val≠1 ∧ fibre.val≠4) ∧
      (fibre.val=3 → rotation.val=1 ∧ 2*phase.val=4) := by
  decide +kernel

/-- Only the one-based third, fourth and sixth fibres remain. -/
theorem allowed_fibres (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6)
    (necessary : Necessary rotation phase fibre) :
    fibre.val=2 ∨ fibre.val=3 ∨ fibre.val=5 := by
  exact (classified_indices rotation phase fibre
    ((classification rotation phase fibre).mp necessary)).1

/-- The one-based first, second and fifth fibres are excluded. -/
theorem excluded_fibres (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6)
    (necessary : Necessary rotation phase fibre) :
    fibre.val≠0 ∧ fibre.val≠1 ∧ fibre.val≠4 := by
  exact (classified_indices rotation phase fibre
    ((classification rotation phase fibre).mp necessary)).2.1

/-- The one-based fourth fibre needs rotation parity1 and actual even phase4. -/
theorem fourth_fibre_phase (rotation : Fin 2) (phase : Fin 4) (fibre : Fin 6)
    (necessary : Necessary rotation phase fibre) (fourth : fibre.val=3) :
    rotation.val=1 ∧ 2*phase.val=4 := by
  exact (classified_indices rotation phase fibre
    ((classification rotation phase fibre).mp necessary)).2.2 fourth

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier.intrinsic_cuts
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier.classification
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier.allowed_fibres
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier.excluded_fibres
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier.fourth_fibre_phase
end UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier
