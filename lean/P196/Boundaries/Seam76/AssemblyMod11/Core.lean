import P196.Bands.MovingWall.Cert
import P196.Boundaries.PeriodicCaps.RootedAllPhaseMod11.Core
import P196.DigitCarry.Charges.FoldedWordsMod11.Words

/-! Support for the exact N76 assembly application. Existing modular laws,
folded-word identities, 和 complete moving-wall checker semantics are imported. -/
namespace N76AssemblyMod11

open Agent120.Neutral Agent2Exterior LatticeBand MovingWall

structure Pieces where
  B : List Nat
  U : List Nat
  left : List Nat
  right : List Nat
  V : List Nat
  C : List Nat
  deriving Repr

structure Trims where
  pB : Nat
  pJL : Nat
  pJR : Nat
  pC : Nat
  deriving Repr

def junction (p : Pieces) (Q : List Nat) := p.left ++ Q ++ p.right
def word (p : Pieces) (Q : List Nat) (a k : Nat) :=
  mwtm p.B p.U (junction p Q) p.V p.C a k
def leftWord (p : Pieces) (a : Nat) := p.B ++ rp p.U a ++ p.left
def rightWord (p : Pieces) (k : Nat) := p.right ++ rp p.V k

def advanceA (r : Trims) (a : Nat) := a + r.pB + r.pJL - 2
def advanceK (r : Trims) (k : Nat) := k + r.pJR + r.pC - 2

def makeEdge (p q : Pieces) (Q Q' : List Nat) (r : Trims) : MWEdge :=
  ⟨p.B, p.U, junction p Q, p.V, p.C,
   q.B, q.U, junction q Q', q.V, q.C, r.pB, r.pJL, r.pJR, r.pC⟩

theorem word_folded (p : Pieces) (Q : List Nat) (a k : Nat) :
    word p Q a k = PaperMod11.folded (leftWord p a ++ Q ++ rightWord p k) p.C := by
  simp only [word, junction, mwtm, PaperMod11.folded, leftWord, rightWord,
    List.reverse_append, reverse_rp, List.append_assoc]

theorem even_word_zero (p : Pieces) (Q : List Nat) (a k : Nat)
    (hpal : p.C.reverse = p.C) (heven : p.C.length % 2 = 0) :
    alternatingSum (word p Q a k) = 0 := by
  rw [word_folded]
  exact PaperMod11.folded_even _ _ hpal heven

def chargeOffset (p : Pieces) (a k : Nat) : Int :=
  2 * (alternatingSum (leftWord p a) +
    paritySign ((leftWord p a).length + 18) * alternatingSum (rightWord p k)) +
  paritySign ((leftWord p a).length + 18 + (rightWord p k).length) * alternatingSum p.C

def chargeSlope (p : Pieces) (a : Nat) : Int :=
  2 * paritySign (leftWord p a).length

theorem odd_word_charge (p : Pieces) (Q : List Nat) (a k : Nat)
    (hQ : Q.length = 18) (hodd : p.C.length % 2 = 1) :
    alternatingSum (word p Q a k) =
      chargeOffset p a k + chargeSlope p a * alternatingSum Q := by
  rw [word_folded, PaperMod11.folded_odd _ _ hodd]
  simp only [alternatingSum_append, List.length_append, hQ, chargeOffset,
    chargeSlope, Int.mul_add, Int.mul_assoc]
  omega

theorem extract_residue (p : Pieces) (Q : List Nat) (a k r : Nat)
    (hQ : Q.length = 18) (hodd : p.C.length % 2 = 1) (hr : r < 11)
    (hc : (chargeOffset p a k + chargeSlope p a * (r : Int)) % 11 = 0)
    (hz : alternatingSum (word p Q a k) % 11 = 0) :
    alternatingSum Q % 11 = r := by
  rw [odd_word_charge p Q a k hQ hodd] at hz
  rcases paritySign_cases (leftWord p a).length with hs | hs <;>
    simp only [chargeSlope, hs] at hc hz <;> omega

theorem checked_edge_zero (p q : Pieces) (Q Q' : List Nat) (r : Trims)
    (hE : mwedgeOK 10 (makeEdge p q Q Q' r) = true) (a k : Nat)
    (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hz : alternatingSum (word p Q a k) % 11 = 0) :
    alternatingSum (word q Q' (advanceA r a) (advanceK r k)) % 11 = 0 := by
  have hn : (val 10 (word p Q a k) : Int) % 11 = 0 := by
    rw [RootedAllPhaseMod11.value_alternating_mod11]
    exact hz
  have hs := RootedAllPhaseMod11.step_preserves_zero _ hn
  have he := (mwedge_step hE a k ha hk).2
  change step 10 (val 10 (word p Q a k)) =
    val 10 (word q Q' (advanceA r a) (advanceK r k)) at he
  rw [he, RootedAllPhaseMod11.value_alternating_mod11] at hs
  exact hs

end N76AssemblyMod11
