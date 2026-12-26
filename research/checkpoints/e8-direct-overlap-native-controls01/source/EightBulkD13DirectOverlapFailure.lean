import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

A direct physical obstruction to the exact saved phase-one overlap.
The original saved history records preceding coefficient10, preceding
inlet0, and next preceding coefficient8. The hypotheses identify these
three fields with actual complete-row readouts. No new history or hidden
inlet is chosen.

The accepted odd-column equation bounds that actual target coefficient
by1. Uniform upper cells, target graph validity, and a graph-edge adapter
are unnecessary. The conclusion is local: it neither excludes complete
physical returns nor asserts a physical realization of the saved history.
-/
namespace NeutralNineCap.EightBulkD13DirectOverlapFailure

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingDirectOverlapHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingDirectOverlapFrameBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

/-- An odd actual edge sends a source coefficient10 with actual forward
carry0 to at most1 at the correctly cropped target coordinate. The reverse
carry is the actual suffix scan of the SAME source and is merely bounded,
never selected independently. Ordinary interior/crop margins suffice. -/
theorem odd_ten_zero_target_le_one (u j : Nat) (Q Z : List Nat)
    (h : Accept (rightFrameAt u) Q Z) (hodd : u%2=1)
    (hpos : 0<j) (hsource : j<Q.length)
    (hleft : (rightFrameAt u).targetLeft.length≤j)
    (htarget : j-(rightFrameAt u).targetLeft.length<Z.length)
    (hcell : cell Q j=10) (hlow : lowAt Q (rightFrameAt u).lowIn j=0) :
    cell Z (j-(rightFrameAt u).targetLeft.length)≤1 := by
  have hhigh : highAt Q (rightFrameAt u).highIn (j+1)≤1 :=
    existingDirectOverlapHighBound Q h.1 (rightFrameAt u).highIn (j+1)
      (existingDirectOverlapFrameBound u)
  have hout := right_cap_interior_step u j Q Z h hpos hsource hleft htarget
  have hne : ¬u%2=0 := by omega
  simp only [hne,ite_false,hcell,hlow,Nat.add_zero] at hout
  change Z.getD (j-(rightFrameAt u).targetLeft.length) 0≤1
  omega

/-- The three displayed fields are forced by the exact SAME saved
overlap: precedingVertex(sameRows1)=<10,8,4,0> and
precedingVertex(sameRows2)=<8,17,8,0>. This stronger corollary retains
only source cell10, its actual forward carry0, and target cell8.

The saved Row/Step theorem, uniform cells, target validity, and the target
inlet are not premises. Consequently no pending or failed graph-witness
object is needed to compile this local physical obstruction. -/
theorem same_saved_overlap_no_accept (Q Z : List Nat) (j : Nat)
    (hpos : 0<j) (hsource : j<Q.length)
    (hleft : (rightFrameAt 1).targetLeft.length≤j)
    (htarget : j-(rightFrameAt 1).targetLeft.length<Z.length)
    (hQ : cell Q j=10 ∧ lowAt Q (rightFrameAt 1).lowIn j=0)
    (hZ : cell Z (j-(rightFrameAt 1).targetLeft.length)=8) :
    ¬ Accept (rightFrameAt 1) Q Z := by
  intro hA
  have hle := odd_ten_zero_target_le_one 1 j Q Z hA (by decide)
    hpos hsource hleft htarget hQ.1 hQ.2
  rw [hZ] at hle
  omega

#print axioms odd_ten_zero_target_le_one
#print axioms same_saved_overlap_no_accept

end NeutralNineCap.EightBulkD13DirectOverlapFailure
