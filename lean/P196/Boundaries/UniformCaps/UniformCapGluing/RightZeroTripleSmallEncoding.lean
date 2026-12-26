import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleCarry
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleEncoding

/-! Guarded anchor-bit consequences of the checked carry-aware zero-triple rules.
The physical results are imported unchanged. Each small-neighbor test is split
into two finite Boolean cubes; existing zero-triple clauses propagate the zero
anchor to the other three source cells. No CNF-removal equivalence is claimed. -/
namespace N76RightZeroTripleSmallEncoding
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightZeroTripleCoherence P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Two cubes covering the bounded values at most8.
Only soundness of each cube is needed by the exported clauses. -/
def leEightCube (x : Nat) (k : Fin 2) : Bool :=
  match k.val with
  | 0 => !(x.testBit 4) && !(x.testBit 3)
  | _ => !(x.testBit 4) && !(x.testBit 2) && !(x.testBit 1) && !(x.testBit 0)

theorem leEightCube_sound : ∀ x : Fin 19, ∀ k : Fin 2,
    leEightCube x.val k=true → x.val≤8 := by
  decide +kernel

private theorem disj_of_guards (g0 g1 g2 g3 out : Bool)
    (h : g0=true → g1=true → g2=true → g3=true → out=true) :
    (!g0 || !g1 || !g2 || !g3 || out)=true := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> simp_all

private theorem zero_of_guard
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (n : Nat)
    (hg : eqFiveBits (coeff (R (nextPhase t)) n) 0=true) :
    coeff (R (nextPhase t)) n=0 := by
  have hb := right228_coefficient_le18 R rotation h (nextPhase t) n
  have he := eqFiveBits_exact
    (⟨coeff (R (nextPhase t)) n,by omega⟩ : Fin 32) (0 : Fin 32)
  change eqFiveBits (coeff (R (nextPhase t)) n) 0=
    decide (coeff (R (nextPhase t)) n=0) at he
  rw [he] at hg
  exact of_decide_eq_true hg

/-- A small source cell at j precedes the forced zero source block.
The anchor is j+1 and the target zero cells are j+2,j+3,j+4. -/
def capZeroTripleAfterSmallClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 2) : Bool :=
  !(leEightCube (coeff (R t) j) k) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+3)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+4)) 0) ||
  !((coeff (R t) (j+1)).testBit 0)

/-- A small source cell at j+4 follows the forced zero source block.
The anchor is j and the target zero cells are j+1,j+2,j+3. -/
def capZeroTripleBeforeSmallClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 2) : Bool :=
  !(leEightCube (coeff (R t) (j+4)) k) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+3)) 0) ||
  !((coeff (R t) j).testBit 0)

theorem right228_zero_triple_after_small_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+5≤(R p).length) (k : Fin 2) :
    capZeroTripleAfterSmallClause R t j k=true := by
  unfold capZeroTripleAfterSmallClause
  apply disj_of_guards
  intro hs hg1 hg2 hg3
  have hb := right228_coefficient_le18 R rotation h t j
  have hsmall := leEightCube_sound
    (⟨coeff (R t) j,by omega⟩ : Fin 19) k hs
  have result := right228_zero_triple_after_small R rotation h t j hH hM hw hsmall
    (zero_of_guard R rotation h t (j+2) hg1)
    (zero_of_guard R rotation h t (j+3) hg2)
    (zero_of_guard R rotation h t (j+4) hg3)
  have hz : coeff (R t) (j+1)=0 := by
    simpa only [Nat.add_zero] using result (⟨0,by decide⟩ : Fin 4)
  rw [hz]
  decide

theorem right228_zero_triple_before_small_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+5≤(R p).length) (k : Fin 2) :
    capZeroTripleBeforeSmallClause R t j k=true := by
  unfold capZeroTripleBeforeSmallClause
  apply disj_of_guards
  intro hs hg1 hg2 hg3
  have hb := right228_coefficient_le18 R rotation h t (j+4)
  have hsmall := leEightCube_sound
    (⟨coeff (R t) (j+4),by omega⟩ : Fin 19) k hs
  have result := right228_zero_triple_before_small R rotation h t j hH hM hw hsmall
    (zero_of_guard R rotation h t (j+1) hg1)
    (zero_of_guard R rotation h t (j+2) hg2)
    (zero_of_guard R rotation h t (j+3) hg3)
  have hz : coeff (R t) j=0 := by
    simpa only [Nat.add_zero] using result (⟨0,by decide⟩ : Fin 4)
  rw [hz]
  decide

#print axioms leEightCube_sound
#print axioms right228_zero_triple_after_small_clause
#print axioms right228_zero_triple_before_small_clause
end N76RightZeroTripleSmallEncoding
