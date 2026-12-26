import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication

/-! A five-cube cover of bounded non-nine source coefficients.
Each of the twenty-five cube pairs gives one original target-bit clause.
The accepted actual low-frame parity theorem supplies the physical relation;
its moving-index shift, arbitrary rotation, and full Right228 contract remain.
The earlier public coefficient-bound helper is reused unchanged. -/
namespace N76RightAlignedParityEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph
open N76RightInteriorCoherence N76RightZeroTripleCoherence N76RightAlignedParity

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Cubes0/1 are low, cubes2/3/4 are high.
The second low cube intentionally overlaps the first at zero. -/
def neighbourCube (x : Nat) (k : Fin 5) : Bool :=
  match k.val with
  | 0 => Bool.not (x.testBit 4) && Bool.not (x.testBit 3)
  | 1 => Bool.not (x.testBit 4) && Bool.not (x.testBit 2) &&
      Bool.not (x.testBit 1) && Bool.not (x.testBit 0)
  | 2 => x.testBit 4
  | 3 => x.testBit 3 && x.testBit 2
  | _ => x.testBit 3 && x.testBit 1

def cubeClass (k : Fin 5) : Nat := if k.val<2 then 0 else 1

theorem neighbourCube_sound : ∀ x : Fin 19, ∀ k : Fin 5,
    neighbourCube x.val k=true → x.val≠9 ∧ x.val/10=cubeClass k := by
  decide +kernel

theorem neighbourCube_cover : ∀ x : Fin 19,
    (∃ k : Fin 5, neighbourCube x.val k=true) ↔ x.val≠9 := by
  have checked : ∀ x : Fin 19,
      (neighbourCube x.val 0=true ∨ neighbourCube x.val 1=true ∨
        neighbourCube x.val 2=true ∨ neighbourCube x.val 3=true ∨
        neighbourCube x.val 4=true) ↔ x.val≠9 := by
    decide +kernel
  intro x
  rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_two]
  exact checked x

/-- Each fixed pair selects one target bit or its negation, according to
the XOR of the two carry classes. No auxiliary Boolean variable is needed. -/
def parityLiteral (x : Nat) (k l : Fin 5) : Bool :=
  if cubeClass k=cubeClass l then Bool.not (x.testBit 0) else x.testBit 0

theorem parityLiteral_exact : ∀ x : Fin 19, ∀ k l : Fin 5,
    parityLiteral x.val k l=true ↔ x.val%2=(cubeClass k+cubeClass l)%2 := by
  decide +kernel

def capAlignedParityClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k l : Fin 5) : Bool :=
  Bool.not (neighbourCube (coeff (R t) j) k) ||
  Bool.not (neighbourCube (coeff (R t) (j+2)) l) ||
  parityLiteral (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) k l

private theorem clause_of_guards (a b out : Bool)
    (h : a=true → b=true → out=true) :
    (Bool.not a || Bool.not b || out)=true := by
  cases a <;> cases b <;> simp_all

/-- All25 fixed cube-pair clauses for every actual low frame. Source bits
are at free columns j and j+2; the target bit is at j+1 when stationary and
j when moving. No output-zero or additional branch restriction is assumed. -/
theorem right228_low_neighbour_parity_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length) (k l : Fin 5) :
    capAlignedParityClause R t j k l=true := by
  unfold capAlignedParityClause
  apply clause_of_guards
  intro ha hc
  have hba := right228_coefficient_le18 R rotation h t j
  have hbc := right228_coefficient_le18 R rotation h t (j+2)
  have hleft := neighbourCube_sound (⟨coeff (R t) j,by omega⟩ : Fin 19) k ha
  have hright := neighbourCube_sound (⟨coeff (R t) (j+2),by omega⟩ : Fin 19) l hc
  have hp := right228_low_neighbour_parity R rotation h t j hH hw hleft.1 hright.1
  rw [hleft.2,hright.2] at hp
  have htarget := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact (parityLiteral_exact
    (⟨coeff (R (nextPhase t)) (if Six.moving t then j else j+1),by omega⟩ : Fin 19) k l).mpr hp

#print axioms neighbourCube_sound
#print axioms neighbourCube_cover
#print axioms parityLiteral_exact
#print axioms right228_low_neighbour_parity_clause
end N76RightAlignedParityEncoding
