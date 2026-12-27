import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

Two adjacent coefficients equal to eighteen in the target of one actual
odd E8 edge have a correlated predecessor: both source coefficients are
nine with the displayed outer scan bits zero, or both are eighteen with
those bits one. The low and high recurrences use the SAME source row.

The phase-seven specialization retains the SAME positive 304*k return,
the actual crop of one, and explicit room for both interior source cells.
It supplies no phase-one six-cycle block, projected-history realization,
complete return witness, or all-width exclusion.
-/
namespace NeutralNineCap.EightBulkOddEighteenPredecessor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingEighteenCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingEighteenLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingEighteenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingEighteenLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingEighteenHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingEighteenFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingEighteenEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingEighteenWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingEighteenPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

/-- The two middle carries are the actual successor quotients, not
independent bits. Each output eighteen forces both decimal remainders
to be nine. The mismatched quotient branches would force a coefficient
nineteen and are excluded by the original coefficient bound. -/
private theorem adjacent_eighteen_scalar
    (a b l h : Nat) (ha : a<=18) (hb : b<=18)
    (hl : l<=1) (hh : h<=1)
    (e0 : (a+l)%10+(a+(b+h)/10)%10=18)
    (e1 : (b+(a+l)/10)%10+(b+h)%10=18) :
    (a=9 ∧ b=9 ∧ l=0 ∧ h=0) ∨
    (a=18 ∧ b=18 ∧ l=1 ∧ h=1) := by
  have r0 : (a+l)%10=9 := by omega
  have r1 : (a+(b+h)/10)%10=9 := by omega
  have r2 : (b+(a+l)/10)%10=9 := by omega
  have r3 : (b+h)%10=9 := by omega
  have p : (a+l)/10<=1 := by omega
  have q : (b+h)/10<=1 := by omega
  have low_match : l=(b+h)/10 := by omega
  have high_match : h=(a+l)/10 := by omega
  have same : (a+l)/10=(b+h)/10 := by omega
  have bit : (a+l)/10=0 ∨ (a+l)/10=1 := by omega
  rcases bit with hp | hp
  · left
    omega
  · right
    omega

/-- Inverse of two adjacent target-eighteen cells on one complete actual
odd edge. The returned bits are the actual low scan at j and the actual
reverse scan at j+2 of the SAME source Q. All crop and interior margins
remain explicit. -/
theorem odd_adjacent_eighteen_predecessor
    (u j : Nat) (Q Z : List Nat)
    (hu : ¬u%2=0) (h : Accept (rightFrameAt u) Q Z)
    (hj : 0<j) (hsource : j+1<Q.length)
    (hleft : (rightFrameAt u).targetLeft.length<=j)
    (htarget : j+1-(rightFrameAt u).targetLeft.length<Z.length)
    (hz0 : cell Z (j-(rightFrameAt u).targetLeft.length)=18)
    (hz1 : cell Z (j+1-(rightFrameAt u).targetLeft.length)=18) :
    (cell Q j=9 ∧ cell Q (j+1)=9 ∧
      lowAt Q (rightFrameAt u).lowIn j=0 ∧
      highAt Q (rightFrameAt u).highIn (j+2)=0) ∨
    (cell Q j=18 ∧ cell Q (j+1)=18 ∧
      lowAt Q (rightFrameAt u).lowIn j=1 ∧
      highAt Q (rightFrameAt u).highIn (j+2)=1) := by
  have hs0 := right_cap_interior_step u j Q Z h hj
    (by omega) hleft (by omega)
  have hs1 := right_cap_interior_step u (j+1) Q Z h
    (by omega) hsource (by omega) htarget
  rw [if_neg hu] at hs0 hs1
  have e0 :
      (cell Q j+lowAt Q (rightFrameAt u).lowIn j)%10+
      (cell Q j+highAt Q (rightFrameAt u).highIn (j+1))%10=18 :=
    hs0.symm.trans hz0
  have e1 :
      (cell Q (j+1)+lowAt Q (rightFrameAt u).lowIn (j+1))%10+
      (cell Q (j+1)+highAt Q (rightFrameAt u).highIn (j+2))%10=18 := by
    simpa only [Nat.add_assoc] using hs1.symm.trans hz1
  have hlo :
      lowAt Q (rightFrameAt u).lowIn (j+1)=
        (cell Q j+lowAt Q (rightFrameAt u).lowIn j)/10 :=
    existingEighteenLowSucc Q (rightFrameAt u).lowIn j (by omega)
  have hhi :
      highAt Q (rightFrameAt u).highIn (j+1)=
        (cell Q (j+1)+highAt Q (rightFrameAt u).highIn (j+2))/10 := by
    simpa only [Nat.add_assoc] using
      existingEighteenHighSucc Q (rightFrameAt u).highIn (j+1) hsource
  rw [hhi] at e0
  rw [hlo] at e1
  exact adjacent_eighteen_scalar
    (cell Q j) (cell Q (j+1))
    (lowAt Q (rightFrameAt u).lowIn j)
    (highAt Q (rightFrameAt u).highIn (j+2))
    (existingEighteenCellBound Q h.1 j)
    (existingEighteenCellBound Q h.1 (j+1))
    (existingEighteenLowBound Q h.1 (rightFrameAt u).lowIn j (low_in_le u))
    (existingEighteenHighBound Q h.1 (rightFrameAt u).highIn (j+2)
      (existingEighteenFrameHigh u))
    e0 e1

/-- The actual phase-seven crop is one. A phase-eight target pair at
complete-row coordinates 8+r and 8+r+1 therefore comes from phase-seven
coordinates 8+r+1 and 8+r+2. The scan after the second source coefficient
is at 8+r+3. The original positive 304*k return is retained unchanged. -/
theorem returning_phase_eight_eighteen_pair_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+2<(R 0).length)
    (hpair : cell (fullRow k R 8) (8+r)=18 ∧
      cell (fullRow k R 8) (8+r+1)=18) :
    (cell (fullRow k R 7) (8+r+1)=9 ∧
      cell (fullRow k R 7) (8+r+2)=9 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∨
    (cell (fullRow k R 7) (8+r+1)=18 ∧
      cell (fullRow k R 7) (8+r+2)=18 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) := by
  have hedge : Accept (rightFrameAt 7)
      (fullRow k R 7) (fullRow k R 8) :=
    existingEighteenEdge k R hk h 7
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have hc : (rightFrameAt 7).targetLeft.length=1 := rfl
  have index0 : 8+r+1-(rightFrameAt 7).targetLeft.length=8+r := by
    rw [hc] <;> omega
  have index1 : 8+r+1+1-(rightFrameAt 7).targetLeft.length=8+r+1 := by
    rw [hc] <;> omega
  have pair0 : cell (fullRow k R 8)
      (8+r+1-(rightFrameAt 7).targetLeft.length)=18 := by
    rw [index0]
    exact hpair.1
  have pair1 : cell (fullRow k R 8)
      (8+r+1+1-(rightFrameAt 7).targetLeft.length)=18 := by
    rw [index1]
    exact hpair.2
  have hs := odd_adjacent_eighteen_predecessor 7 (8+r+1)
    (fullRow k R 7) (fullRow k R 8) (by decide) hedge
    (by omega) (by rw [hlen] <;> omega) (by rw [hc] <;> omega)
    (by rw [index1,hlen] <;> omega) pair0 pair1
  simpa only [Nat.add_assoc] using hs

#print axioms odd_adjacent_eighteen_predecessor
#print axioms returning_phase_eight_eighteen_pair_predecessor

end NeutralNineCap.EightBulkOddEighteenPredecessor
