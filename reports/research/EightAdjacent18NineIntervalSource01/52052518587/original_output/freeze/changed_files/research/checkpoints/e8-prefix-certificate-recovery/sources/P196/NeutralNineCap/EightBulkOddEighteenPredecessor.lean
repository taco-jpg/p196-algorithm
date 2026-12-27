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

/-!
Backward continuation through the preceding even edge. This is a different
fiber from the odd-edge fiber above: the even update couples three source
coefficients, and the middle-eight alternative must remain explicit.
-/

/-- Exact necessary even-edge fiber. The four displayed quotients are the
shared low and high recurrences on one source triple. -/
private theorem even_adjacent_eighteen_scalar
    (a b c l h p q r s : Nat)
    (ha : a<=18) (hb : b<=18) (hc : c<=18)
    (hl : l<=1) (hh : h<=1)
    (lo0 : p=(a+l)/10) (lo1 : r=(b+p)/10)
    (hi1 : q=(b+s)/10) (hi2 : s=(c+h)/10)
    (e0 : (b+p)%10+(a+q)%10=18)
    (e1 : (c+r)%10+(b+s)%10=18) :
    (a=9 ∧ b=9 ∧ c=9 ∧ l=0 ∧ h=0) ∨
    (a=9 ∧ b=8 ∧ c=9 ∧ l=1 ∧ h=1) ∨
    (a=18 ∧ b=18 ∧ c=18) := by
  have hp : p<=1 := by omega
  have hs : s<=1 := by omega
  have hq : q<=1 := by omega
  have mbp : (b+p)%10=9 := by omega
  have maq : (a+q)%10=9 := by omega
  have mcr : (c+r)%10=9 := by omega
  have mbs : (b+s)%10=9 := by omega
  have ps : p=s := by omega
  have qr : q=r := by rw [hi1,lo1,ps]
  have branches :
      (q=0 ∧ p=0) ∨ (q=0 ∧ p=1) ∨ (q=1 ∧ p=1) := by omega
  rcases branches with h00 | h01 | h11
  · left
    omega
  · right
    left
    omega
  · right
    right
    omega

/-- Two adjacent target-eighteen coefficients on an actual even edge
pull back to one of three correlated source triples. The target positions
are j+1-crop and j+2-crop; the source positions are j, j+1, j+2.
The low scan at j and reverse scan at j+3 are actual scans of the SAME Q. -/
theorem even_adjacent_eighteen_predecessor
    (u j : Nat) (Q Z : List Nat)
    (hu : u%2=0) (h : Accept (rightFrameAt u) Q Z)
    (hsource : j+2<Q.length)
    (hleft : (rightFrameAt u).targetLeft.length<=j+1)
    (htarget : j+2-(rightFrameAt u).targetLeft.length<Z.length)
    (hz0 : cell Z (j+1-(rightFrameAt u).targetLeft.length)=18)
    (hz1 : cell Z (j+2-(rightFrameAt u).targetLeft.length)=18) :
    (cell Q j=9 ∧ cell Q (j+1)=9 ∧ cell Q (j+2)=9 ∧
      lowAt Q (rightFrameAt u).lowIn j=0 ∧
      highAt Q (rightFrameAt u).highIn (j+3)=0) ∨
    (cell Q j=9 ∧ cell Q (j+1)=8 ∧ cell Q (j+2)=9 ∧
      lowAt Q (rightFrameAt u).lowIn j=1 ∧
      highAt Q (rightFrameAt u).highIn (j+3)=1) ∨
    (cell Q j=18 ∧ cell Q (j+1)=18 ∧ cell Q (j+2)=18) := by
  have hs0 := right_cap_interior_step u (j+1) Q Z h
    (by omega) (by omega) hleft (by omega)
  have hs1 := right_cap_interior_step u (j+2) Q Z h
    (by omega) hsource (by omega) htarget
  rw [if_pos hu] at hs0 hs1
  have predecessor0 : j+1-1=j := by omega
  have predecessor1 : j+2-1=j+1 := by omega
  have e0 :
      (cell Q (j+1)+lowAt Q (rightFrameAt u).lowIn (j+1))%10+
      (cell Q j+highAt Q (rightFrameAt u).highIn (j+1))%10=18 := by
    simpa only [predecessor0] using hs0.symm.trans hz0
  have e1 :
      (cell Q (j+2)+lowAt Q (rightFrameAt u).lowIn (j+2))%10+
      (cell Q (j+1)+highAt Q (rightFrameAt u).highIn (j+2))%10=18 := by
    simpa only [predecessor1] using hs1.symm.trans hz1
  have lo0 :
      lowAt Q (rightFrameAt u).lowIn (j+1)=
        (cell Q j+lowAt Q (rightFrameAt u).lowIn j)/10 :=
    existingEighteenLowSucc Q (rightFrameAt u).lowIn j (by omega)
  have lo1 :
      lowAt Q (rightFrameAt u).lowIn (j+2)=
        (cell Q (j+1)+lowAt Q (rightFrameAt u).lowIn (j+1))/10 := by
    simpa only [Nat.add_assoc] using
      existingEighteenLowSucc Q (rightFrameAt u).lowIn (j+1) (by omega)
  have hi1 :
      highAt Q (rightFrameAt u).highIn (j+1)=
        (cell Q (j+1)+highAt Q (rightFrameAt u).highIn (j+2))/10 := by
    simpa only [Nat.add_assoc] using
      existingEighteenHighSucc Q (rightFrameAt u).highIn (j+1) (by omega)
  have hi2 :
      highAt Q (rightFrameAt u).highIn (j+2)=
        (cell Q (j+2)+highAt Q (rightFrameAt u).highIn (j+3))/10 := by
    simpa only [Nat.add_assoc] using
      existingEighteenHighSucc Q (rightFrameAt u).highIn (j+2) hsource
  exact even_adjacent_eighteen_scalar
    (cell Q j) (cell Q (j+1)) (cell Q (j+2))
    (lowAt Q (rightFrameAt u).lowIn j)
    (highAt Q (rightFrameAt u).highIn (j+3))
    (lowAt Q (rightFrameAt u).lowIn (j+1))
    (highAt Q (rightFrameAt u).highIn (j+1))
    (lowAt Q (rightFrameAt u).lowIn (j+2))
    (highAt Q (rightFrameAt u).highIn (j+2))
    (existingEighteenCellBound Q h.1 j)
    (existingEighteenCellBound Q h.1 (j+1))
    (existingEighteenCellBound Q h.1 (j+2))
    (existingEighteenLowBound Q h.1 (rightFrameAt u).lowIn j (low_in_le u))
    (existingEighteenHighBound Q h.1 (rightFrameAt u).highIn (j+3)
      (existingEighteenFrameHigh u))
    lo0 lo1 hi1 hi2 e0 e1

/-- Two actual backward edges on the original positive return. The
phase-seven all-nine branch remains explicit. In the phase-seven
all-eighteen branch, the actual even phase-six edge has the displayed
three-source-cell fiber. No independent row or carry witness is chosen. -/
theorem returning_phase_eight_eighteen_pair_two_edge_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+2<(R 0).length)
    (hpair : cell (fullRow k R 8) (8+r)=18 ∧
      cell (fullRow k R 8) (8+r+1)=18) :
    (cell (fullRow k R 7) (8+r+1)=9 ∧
      cell (fullRow k R 7) (8+r+2)=9 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∨
    ((cell (fullRow k R 7) (8+r+1)=18 ∧
      cell (fullRow k R 7) (8+r+2)=18 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) ∧
     ((cell (fullRow k R 6) (8+r)=9 ∧
       cell (fullRow k R 6) (8+r+1)=9 ∧
       cell (fullRow k R 6) (8+r+2)=9 ∧
       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=0 ∧
       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+3)=0) ∨
      (cell (fullRow k R 6) (8+r)=9 ∧
       cell (fullRow k R 6) (8+r+1)=8 ∧
       cell (fullRow k R 6) (8+r+2)=9 ∧
       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=1 ∧
       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+3)=1) ∨
      (cell (fullRow k R 6) (8+r)=18 ∧
       cell (fullRow k R 6) (8+r+1)=18 ∧
       cell (fullRow k R 6) (8+r+2)=18))) := by
  rcases returning_phase_eight_eighteen_pair_predecessor
    k R hk h r hmargin hpair with h9 | h18
  · exact Or.inl h9
  · apply Or.inr
    refine ⟨h18, ?_⟩
    have hedge : Accept (rightFrameAt 6)
        (fullRow k R 6) (fullRow k R 7) :=
      existingEighteenEdge k R hk h 6
    have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
      have hw : (word u).length=8 := (existingEighteenPorts u).1
      have hr := existingEighteenWidth k R hk h u
      simp only [fullRow,List.length_append,hw,hr]
    have hc : (rightFrameAt 6).targetLeft.length=0 := rfl
    have target0 : cell (fullRow k R 7)
        (8+r+1-(rightFrameAt 6).targetLeft.length)=18 := by
      simpa only [hc,Nat.sub_zero] using h18.1
    have target1 : cell (fullRow k R 7)
        (8+r+2-(rightFrameAt 6).targetLeft.length)=18 := by
      simpa only [hc,Nat.sub_zero] using h18.2.1
    exact even_adjacent_eighteen_predecessor 6 (8+r)
      (fullRow k R 6) (fullRow k R 7) (by decide) hedge
      (by rw [hlen] <;> omega) (by rw [hc] <;> omega)
      (by rw [hc, Nat.sub_zero, hlen] <;> omega) target0 target1

#print axioms even_adjacent_eighteen_predecessor
#print axioms returning_phase_eight_eighteen_pair_two_edge_predecessor

#print axioms odd_adjacent_eighteen_predecessor
#print axioms returning_phase_eight_eighteen_pair_predecessor

end NeutralNineCap.EightBulkOddEighteenPredecessor
