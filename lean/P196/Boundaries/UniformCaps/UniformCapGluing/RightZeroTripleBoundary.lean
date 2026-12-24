import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleSmallEncoding

/-! Boundary instances of the accepted actual-port zero-triple restriction.
The scalar classification and leading-small-collar result are reused unchanged.
The new tail consequence retains the actual terminal port and exact row length.
The Boolean clauses are intended for the original-ID cap construction model. -/
namespace N76RightZeroTripleBoundary
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightZeroTripleCoherence P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- At the actual right edge, a zero terminal normalization port rules out
the all-nine source alternative. No neighboring source cell is assumed. -/
theorem right228_trailing_zero_triple_zero_port
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (he : (R t).length=j+4)
    (hp : (tableFrame (t.val%76)).highIn=0)
    (z1 : coeff (R (nextPhase t)) (j+1)=0)
    (z2 : coeff (R (nextPhase t)) (j+2)=0)
    (z3 : coeff (R (nextPhase t)) (j+3)=0) :
    ∀ i : Fin 4, coeff (R t) (j+i.val)=0 := by
  have result := right228_high_stationary_zero_triple_ports
    R rotation h t j hH hM hw z1 z2 z3
  have hd : (R t).drop (j+4)=[] := by
    rw [←he]
    simp
  have hz : actualSuffixCarry R t j=0 := by
    unfold actualSuffixCarry
    rw [hd]
    exact hp
  rcases result with hzero|hnine
  · exact hzero
  · have hn := hnine.2.2
    omega

private theorem guard3 (g1 g2 g3 out : Bool)
    (h : g1=true → g2=true → g3=true → out=true) :
    (!g1 || !g2 || !g3 || out)=true := by
  cases g1 <;> cases g2 <;> cases g3 <;> simp_all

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

/-- The first free source cell is the anchor; the target zero block begins
at free index1. The physical two-cell collar is not counted as a free cell. -/
def leadingZeroTripleClause (R : Nat → List Nat) (t : Fin 228) : Bool :=
  !(eqFiveBits (coeff (R (nextPhase t)) 1) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) 2) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) 3) 0) ||
  !((coeff (R t) 0).testBit 0)

/-- The last four source cells start at j; their anchor is j. -/
def trailingZeroTripleClause (R : Nat → List Nat) (t : Fin 228) (j : Nat) : Bool :=
  !(eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+3)) 0) ||
  !((coeff (R t) j).testBit 0)

theorem right228_leading_zero_triple_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, 4≤(R p).length)
    (hsmall : sixValue rotation t.val≤8) :
    leadingZeroTripleClause R t=true := by
  unfold leadingZeroTripleClause
  apply guard3
  intro hg1 hg2 hg3
  have result := right228_leading_zero_triple_small_collar
    R rotation h t hH hM hw hsmall
    (zero_of_guard R rotation h t 1 hg1)
    (zero_of_guard R rotation h t 2 hg2)
    (zero_of_guard R rotation h t 3 hg3)
  have hz : coeff (R t) 0=0 := result (⟨0,by decide⟩ : Fin 4)
  rw [hz]
  decide

theorem right228_trailing_zero_triple_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (he : (R t).length=j+4)
    (hp : (tableFrame (t.val%76)).highIn=0) :
    trailingZeroTripleClause R t j=true := by
  unfold trailingZeroTripleClause
  apply guard3
  intro hg1 hg2 hg3
  have result := right228_trailing_zero_triple_zero_port
    R rotation h t j hH hM hw he hp
    (zero_of_guard R rotation h t (j+1) hg1)
    (zero_of_guard R rotation h t (j+2) hg2)
    (zero_of_guard R rotation h t (j+3) hg3)
  have hz : coeff (R t) j=0 := by
    simpa only [Nat.add_zero] using result (⟨0,by decide⟩ : Fin 4)
  rw [hz]
  decide

#print axioms right228_trailing_zero_triple_zero_port
#print axioms right228_leading_zero_triple_clause
#print axioms right228_trailing_zero_triple_clause
end N76RightZeroTripleBoundary
