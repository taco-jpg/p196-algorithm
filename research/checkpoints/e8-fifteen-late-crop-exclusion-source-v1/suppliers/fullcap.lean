import P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
import P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
import P196.NeutralNineCap.EightBulkRightBoundaryPorts

/-!
SOURCE ONLY, UNCOMPILED.

This composition attaches the actual LEFT and RIGHT boundary statements
to the finite anchored FourEdge exclusion. All statements concern the
same positive 304*k return. The entire phase-six cap must still have
alternating residues. No occurrence theorem, arbitrary interval extension,
positive return, original196 entry, or global exclusion is asserted.

No finite search or certificate table is repeated. The imported pending
providers must compile and pass kernel replay and axioms audit before this
module can be accepted.
-/
namespace NeutralNineCap.EightBulkFullCapAlternatingExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkRightBoundaryPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The complete-cap LEFT tuple is the certificate seed for this witness. -/
theorem returning_four_edge_left_seed
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    actualFourEdgeState k R 0=seed := by
  have hcoords := (returning_first_shifted_coordinates k R hk h).1
  have e0 := congrArg (fun xs : List Nat => xs.getD 0 0) hcoords
  change cell (fullRow k R 2) 6=14 at e0
  have e1 := congrArg (fun xs : List Nat => xs.getD 1 0) hcoords
  change lowAt (fullRow k R 2) (rightFrameAt 2).lowIn 6=1 at e1
  have e2 := congrArg (fun xs : List Nat => xs.getD 2 0) hcoords
  change highAt (fullRow k R 2) (rightFrameAt 2).highIn 6=1 at e2
  have e3 := congrArg (fun xs : List Nat => xs.getD 3 0) hcoords
  change cell (fullRow k R 3) 7=4 at e3
  have e4 := congrArg (fun xs : List Nat => xs.getD 4 0) hcoords
  change lowAt (fullRow k R 3) (rightFrameAt 3).lowIn 7=0 at e4
  have e5 := congrArg (fun xs : List Nat => xs.getD 5 0) hcoords
  change highAt (fullRow k R 3) (rightFrameAt 3).highIn 8=1 at e5
  have e6 := congrArg (fun xs : List Nat => xs.getD 6 0) hcoords
  change lowAt (fullRow k R 4) (rightFrameAt 4).lowIn 7=1 at e6
  have e7 := congrArg (fun xs : List Nat => xs.getD 7 0) hcoords
  change highAt (fullRow k R 4) (rightFrameAt 4).highIn 7=0 at e7
  have e8 := congrArg (fun xs : List Nat => xs.getD 8 0) hcoords
  change lowAt (fullRow k R 5) (rightFrameAt 5).lowIn 8=0 at e8
  have e9 := congrArg (fun xs : List Nat => xs.getD 9 0) hcoords
  change highAt (fullRow k R 5) (rightFrameAt 5).highIn 8=1 at e9
  simp only [actualFourEdgeState,seed,Nat.add_zero,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]

/-- The actual complete-cap RIGHT profile satisfies the terminal predicate.
No omitted suffix is discarded and no reverse inlet is chosen. -/
theorem returning_four_edge_right_terminal
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    terminalState (actualFourEdgeState k R (R 0).length) := by
  rcases returning_phase_two_four_terminal_state k R hk h hw with
    ⟨_low2,_low4,high3,low5,high5,alternatives⟩
  simpa only [terminalState,actualFourEdgeState,
    tailCell,tailLow,endHigh,endLow] using
      (And.intro high3 (And.intro low5 (And.intro high5 alternatives)))

/-- Positive width identifies the last phase-six cap coefficient. -/
theorem returning_phase_six_last_cap_coefficient
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    cell (fullRow k R 6) (8+((R 0).length-1))=4 ∨
    cell (fullRow k R 6) (8+((R 0).length-1))=13 := by
  rcases returning_phase_two_six_terminal_profile k R hk h hw with
    ⟨_pair2,_exit3,_pair34,_exit5,pair56,_highs⟩
  have last : tailCell k R 6=4 ∨ tailCell k R 6=13 :=
    pair56.elim (fun q => Or.inl q.2.2.1)
      (fun q => Or.inr q.2.2.1)
  have index : 8+((R 0).length-1)=7+(R 0).length := by omega
  simpa only [tailCell,index] using last

/-- An actual nonempty returning cap cannot have the specified phase-six
alternating residue pattern over its entire width. Boundary hypotheses
are derived from the same return; the whole-cap pattern stays explicit. -/
theorem returning_full_cap_alternating_residues_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (d : Nat) (hw : 0<(R 0).length)
    (hpattern : ∀ i, i<(R 0).length →
      cell (fullRow k R 6) (8+i)%9=(if i%2=0 then d else 9-d)) : False := by
  exact returning_full_cap_anchored_four_edge_exclusion k R hk h d hw
    (returning_four_edge_left_seed k R hk h)
    (returning_four_edge_right_terminal k R hk h hw)
    hpattern
    (returning_phase_six_last_cap_coefficient k R hk h hw)

end NeutralNineCap.EightBulkFullCapAlternatingExclusion

#print axioms NeutralNineCap.EightBulkFullCapAlternatingExclusion.returning_four_edge_left_seed
#print axioms NeutralNineCap.EightBulkFullCapAlternatingExclusion.returning_four_edge_right_terminal
#print axioms NeutralNineCap.EightBulkFullCapAlternatingExclusion.returning_phase_six_last_cap_coefficient
#print axioms NeutralNineCap.EightBulkFullCapAlternatingExclusion.returning_full_cap_alternating_residues_impossible
