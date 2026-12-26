import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication
import P196.Boundaries.UniformCaps.UniformCapGluing.InteriorEncodingReflection

/-! Guarded Boolean clauses for the checked zero-triple restriction.
All row references retain their original modulo228 indices. -/
namespace N76RightZeroTripleEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph
open N76RightInteriorCoherence N76RightZeroTripleCoherence
open P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- There are 102 high-stationary original phases. The predicate keeps
their original even indices and excludes exactly the moving even residues. -/
theorem high_stationary_clock_exact : ∀ t : Fin 228,
    (Six.high t=true ∧ Six.moving t=false) ↔
    (t.val%2=0 ∧ t.val%76≠22 ∧ t.val%76≠30 ∧
      t.val%76≠60 ∧ t.val%76≠68) := by
  decide +kernel

/-- Seven clauses for one selected source coefficient b and anchor a.
The two equality clauses for the anchor itself are tautologies. -/
def sourceClause (a b : Nat) (k : Fin 7) : Bool :=
  match k.val with
  | 0 => !(b.testBit 4)
  | 1 => !(b.testBit 2)
  | 2 => !(b.testBit 1)
  | 3 => !(b.testBit 3) || b.testBit 0
  | 4 => b.testBit 3 || !(b.testBit 0)
  | 5 => !(a.testBit 0) || b.testBit 0
  | _ => a.testBit 0 || !(b.testBit 0)

theorem uniform_source_clauses : ∀ k : Fin 7,
    sourceClause 0 0 k=true ∧ sourceClause 9 9 k=true := by
  decide +kernel

def zeroTripletGuard (z1 z2 z3 : Nat) : Bool :=
  eqFiveBits z1 0 && eqFiveBits z2 0 && eqFiveBits z3 0

def capZeroTripleClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (i : Fin 4) (k : Fin 7) : Bool :=
  !(zeroTripletGuard
    (coeff (R (nextPhase t)) (j+1))
    (coeff (R (nextPhase t)) (j+2))
    (coeff (R (nextPhase t)) (j+3))) ||
  sourceClause (coeff (R t) j) (coeff (R t) (j+i.val)) k

private theorem eqFiveBits_zero_of_bound (a : Nat) (ha : a≤18)
    (h : eqFiveBits a 0=true) : a=0 := by
  have he := eqFiveBits_exact (⟨a,by omega⟩ : Fin 32) (0 : Fin 32)
  change eqFiveBits a 0=decide (a=0) at he
  rw [he] at h
  exact of_decide_eq_true h

/-- All 4*7 guarded clauses at every eligible source position of every
actual high-stationary cap phase. Coefficient bounds are derived from
actual accepted rows rather than added as independent premises. -/
theorem right228_zero_triple_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (i : Fin 4) (k : Fin 7) :
    capZeroTripleClause R t j i k=true := by
  let guard := zeroTripletGuard
    (coeff (R (nextPhase t)) (j+1))
    (coeff (R (nextPhase t)) (j+2))
    (coeff (R (nextPhase t)) (j+3))
  change (!guard || sourceClause (coeff (R t) j) (coeff (R t) (j+i.val)) k)=true
  by_cases hg : guard=true
  · have hz : eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=true ∧
        eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0=true ∧
        eqFiveBits (coeff (R (nextPhase t)) (j+3)) 0=true := by
      simpa only [guard,zeroTripletGuard,Bool.and_eq_true_iff,and_assoc] using hg
    have bound (n : Nat) : coeff (R (nextPhase t)) n≤18 :=
      right228_coefficient_le18 R rotation h (nextPhase t) n
    have z1 := eqFiveBits_zero_of_bound _ (bound (j+1)) hz.1
    have z2 := eqFiveBits_zero_of_bound _ (bound (j+2)) hz.2.1
    have z3 := eqFiveBits_zero_of_bound _ (bound (j+3)) hz.2.2
    have uniform := right228_high_stationary_zero_triple R rotation h t j hH hM hw z1 z2 z3
    rcases uniform with hzero|hnine
    · have anchor : coeff (R t) j=0 := by simpa using hzero (0 : Fin 4)
      have cell := hzero i
      have clause : sourceClause (coeff (R t) j) (coeff (R t) (j+i.val)) k=true := by
        rw [anchor,cell]
        exact (uniform_source_clauses k).1
      simpa only [hg,Bool.not_true,Bool.false_or] using clause
    · have anchor : coeff (R t) j=9 := by simpa using hnine (0 : Fin 4)
      have cell := hnine i
      have clause : sourceClause (coeff (R t) j) (coeff (R t) (j+i.val)) k=true := by
        rw [anchor,cell]
        exact (uniform_source_clauses k).2
      simpa only [hg,Bool.not_true,Bool.false_or] using clause
  · have hf : guard=false := Bool.eq_false_iff.mpr hg
    simp only [hf,Bool.not_false,Bool.true_or]

#print axioms high_stationary_clock_exact
#print axioms uniform_source_clauses
#print axioms right228_zero_triple_clause
end N76RightZeroTripleEncoding
