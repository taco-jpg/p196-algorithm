import P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
import P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile

/-!
An actual three-eighteen prefix cannot be followed by a coefficient other
than zero or nine when the cap width is at least six. The proof weakens
the old fourth-eighteen premise only where it was used to establish the
next phase-nine reverse carry. It reuses the exact phase11--15 scalar
contradictions from EightBulkArbitraryEighteenEntry.

The right-anchored interval therefore cannot begin at the second cap
cell, including its previously uncovered length-three/width-seven case.
Every equation and endpoint uses the same positive304*k returning word.
No interval occurrence, independent phase states, or realizability is
asserted. All new endpoints are SOURCE ONLY and UNCOMPILED.
-/
namespace NeutralNineCap.EightBulkThreeEighteenEntry

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightPredecessorTransition
open NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThreeEntrySmallScan" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.small_scan))

macro "existingThreeEntryEighteenScan" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.eighteen_scan))

macro "existingThreeEntryFirstEightPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.first_eight_pair))

macro "existingThreeEntryNextNineScan" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.next_nine_scan))

macro "existingThreeEntryFourSevenCases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.four_to_seven_cases))

macro "existingThreeEntryNineTenFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.nine_to_ten_fiber))

macro "existingThreeEntryTenElevenFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.ten_to_eleven_fiber))

macro "existingThreeEntryTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.BoundaryTrace))

macro "existingThreeEntryActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.actual_boundary_trace))

macro "existingThreeEntryOneEightSixteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.one_eight_sixteen_impossible))

macro "existingThreeEntryFiveSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.five_seven_impossible))

macro "existingThreeEntryThreeThreeNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.three_three_nine_eighteen_impossible))

macro "existingThreeEntrySevenElevenThirteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
    `NeutralNineCap.EightBulkArbitraryEighteenEntry.seven_eleven_thirteen_eighteen_impossible))

/-- The single new scalar transition. The next reverse inlet is the
same actual bit used by the even8 equation and the high8 recurrence. -/
private theorem next_nonzero_high9
    (a b q y v s : Nat)
    (ha : (1<=a ∧ a<=8) ∨ (10<=a ∧ a<=18))
    (hb : b<=1) (hv : v<=1)
    (hq : q=(a+b)/10)
    (hy : y=(a+1)%10+(18+q)%10)
    (hs : s=(y+v)/10) : s=1 := by
  rcases ha with small | large
  · have hq0 : q=0 := by omega
    have hyexact : y=a+9 := by omega
    omega
  · have hq1 : q=1 := by omega
    have hyexact : y=a := by omega
    omega

/-- The old first-four phase11 alternatives now require only three
eighteens and the explicitly restricted next coefficient. All seven
low/high carries remain fields of the same adjacent-column relation. -/
private theorem prefix_four_rows_from_three_eighteens
    (C : Nat → StripColumn)
    (s : ∀ i, i<=5 → PredecessorStep (C i) (C (i+1)))
    (h0 : C 0=bulkBoundaryColumn)
    (a81 : (C 1).a8<=7 ∨ (10<=(C 1).a8 ∧ (C 1).a8<=16))
    (a82 : (C 2).a8=18) (a83 : (C 3).a8=18)
    (a84 : (C 4).a8=18)
    (a85 : (1<=(C 5).a8 ∧ (C 5).a8<=8) ∨
      (10<=(C 5).a8 ∧ (C 5).a8<=18))
    (h9clock :
      ((C 1).a9<=3 ∧ (C 2).h9=0) ∨
      (4<=(C 1).a9 ∧ (C 1).a9<=7 ∧ (C 2).h9=1)) :
    ((C 1).a11=1 ∧ (C 2).a11=8 ∧ (C 3).a11=16 ∧ (C 4).a11=18) ∨
    ((C 1).a11=3 ∧ (C 2).a11=3 ∧ (C 3).a11=9 ∧ (C 4).a11=18) ∨
    ((C 1).a11=5 ∧ (C 2).a11=7 ∧ (C 3).a11=11 ∧ (C 4).a11=18) ∨
    ((C 1).a11=7 ∧ (C 2).a11=11 ∧ (C 3).a11=13 ∧ (C 4).a11=18) := by
  have s0 := s 0 (by decide)
  have s1 := s 1 (by decide)
  have s2 := s 2 (by decide)
  have s3 := s 3 (by decide)
  have s4 := s 4 (by decide)
  have s5 := s 5 (by decide)
  have h82 : (C 2).h8=1 :=
    existingThreeEntryEighteenScan (C 3).h8 (C 2).h8 s2.right_bounds.h8_le
      (by simpa only [a82] using s2.high8)
  have h83 : (C 3).h8=1 :=
    existingThreeEntryEighteenScan (C 4).h8 (C 3).h8 s3.right_bounds.h8_le
      (by simpa only [a83] using s3.high8)
  have h84 : (C 4).h8=1 :=
    existingThreeEntryEighteenScan (C 5).h8 (C 4).h8 s4.right_bounds.h8_le
      (by simpa only [a84] using s4.high8)
  have l81 : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have h81 : (C 1).h8=((C 1).a8+1)/10 := by
    simpa only [h82] using s1.high8
  have a91 : (C 1).a9=(C 1).a8%10+(C 1).h8 := by
    have hb : (C 1).h8<10 :=
      Nat.lt_of_le_of_lt s1.left_bounds.h8_le (by decide)
    simpa only [h0,bulkBoundaryColumn,l81,Nat.add_zero,Nat.zero_add,
      Nat.mod_eq_of_lt hb] using s0.even8
  have l82 : (C 2).l8=(C 1).a8/10 := by
    simpa only [l81,Nat.add_zero] using s1.low8
  have a92raw :
      (C 2).a9=(18+(C 1).a8/10)%10+((C 1).a8+1)%10 := by
    simpa only [a82,l82,h82] using s1.even8
  obtain ⟨xbound,a92⟩ :=
    existingThreeEntryFirstEightPair (C 1).a8 (C 1).h8 (C 1).a9 (C 2).a9
      a81 h81 a91 a92raw
  have l83 : (C 3).l8=1 :=
    existingThreeEntryEighteenScan (C 2).l8 (C 3).l8 s2.left_bounds.l8_le
      (by simpa only [a82] using s2.low8)
  have a93 : (C 3).a9=18 := by
    simpa only [a83,l83,a82,h83] using s2.even8
  have l84 : (C 4).l8=1 := by
    simpa only [a83,l83] using s3.low8
  have a94 : (C 4).a9=18 := by
    simpa only [a84,l84,a83,h84] using s3.even8
  have l85 : (C 5).l8=1 := by
    simpa only [a84,l84] using s4.low8
  have h93 : (C 3).h9=1 :=
    existingThreeEntryEighteenScan (C 4).h9 (C 3).h9 s3.right_bounds.h9_le
      (by simpa only [a93] using s3.high9)
  have h94 : (C 4).h9=1 :=
    existingThreeEntryEighteenScan (C 5).h9 (C 4).h9 s4.right_bounds.h9_le
      (by simpa only [a94] using s4.high9)
  have h95 : (C 5).h9=1 :=
    next_nonzero_high9 (C 5).a8 (C 6).h8 (C 5).h8
      (C 5).a9 (C 6).h9 (C 5).h9 a85
      s5.right_bounds.h8_le s5.right_bounds.h9_le
      s5.high8 (by simpa only [l85,a84] using s4.even8) s5.high9
  have h92 : (C 2).h9=1 :=
    existingThreeEntryNextNineScan (C 1).a9 (C 2).h9 xbound
      (by simpa only [a92,h93] using s2.high9)
  have xlower : 4<=(C 1).a9 := by
    rcases h9clock with hz | ho
    · have hn : (0 : Nat)=1 := hz.2.symm.trans h92
      omega
    · exact ho.1
  have xvalues : (C 1).a9=4 ∨ (C 1).a9=5 ∨ (C 1).a9=6 ∨ (C 1).a9=7 :=
    existingThreeEntryFourSevenCases (C 1).a9 xlower xbound
  have l91 : (C 1).l9=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low9
  obtain ⟨a101,a102,a103,a104⟩ :=
    existingThreeEntryNineTenFiber (C 1).a9 (C 2).l9 (C 3).l9 (C 4).l9
      (C 1).a10 (C 2).a10 (C 3).a10 (C 4).a10
      xlower xbound
      (by simpa only [l91] using s1.low9)
      (by simpa only [a92] using s2.low9)
      (by simpa only [a93] using s3.low9)
      (by simpa only [l91,h92] using s1.odd9)
      (by simpa only [a92,h93] using s2.odd9)
      (by simpa only [a93,h94] using s3.odd9)
      (by simpa only [a94,h95] using s4.odd9)
  have h103 : (C 3).h10=1 :=
    existingThreeEntryEighteenScan (C 4).h10 (C 3).h10 s3.right_bounds.h10_le
      (by simpa only [a103] using s3.high10)
  have h104 : (C 4).h10=1 :=
    existingThreeEntryEighteenScan (C 5).h10 (C 4).h10 s4.right_bounds.h10_le
      (by simpa only [a104] using s4.high10)
  have l101 : (C 1).l10=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low10
  have l104 : (C 4).l10=1 :=
    existingThreeEntryEighteenScan (C 3).l10 (C 4).l10 s3.left_bounds.l10_le
      (by simpa only [a103] using s3.low10)
  have a114 : (C 4).a11=18 := by
    simpa only [a104,l104,a103,h104] using s3.even10
  exact existingThreeEntryTenElevenFiber (C 1).a9 (C 1).h10 (C 2).h10
    (C 2).l10 (C 3).l10 (C 1).a11 (C 2).a11 (C 3).a11 (C 4).a11
    xvalues
    (by simpa only [a102,h103] using s2.high10)
    (by simpa only [a101] using s1.high10)
    (by simpa only [a101,l101,Nat.add_zero] using s1.low10)
    (by simpa only [a102] using s2.low10)
    (by
      have hb : (C 1).h10<10 :=
        Nat.lt_of_le_of_lt s1.left_bounds.h10_le (by decide)
      simpa only [h0,bulkBoundaryColumn,a101,l101,Nat.add_zero,Nat.zero_add,
        Nat.mod_eq_of_lt hb] using s0.even10)
    (by simpa only [a101,a102] using s1.even10)
    (by simpa only [a103,a102,h103] using s2.even10)
    a114


/-- After the actual first cap coefficient and three eighteens, the next
coefficient can only be zero or nine. The width-six margin supplies the
actual sixth column needed by both reverse recurrences. -/
theorem returning_three_eighteen_entry_next_zero_or_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length)
    (h9 : cell (fullRow k R 8) 9=18)
    (h10 : cell (fullRow k R 8) 10=18)
    (h11 : cell (fullRow k R 8) 11=18) :
    cell (fullRow k R 8) 12=0 ∨ cell (fullRow k R 8) 12=9 := by
  by_cases hz : cell (fullRow k R 8) 12=0
  · exact Or.inl hz
  by_cases hn : cell (fullRow k R 8) 12=9
  · exact Or.inr hn
  exfalso
  let C := fun i => actualStripColumn k R (7+i)
  have s (i : Nat) (hi : i<=5) :
      PredecessorStep (C i) (C (i+1)) := by
    simpa only [C,Nat.add_assoc] using
      returning_adjacent_predecessor_step k R hk h (7+i)
        (by omega) (by omega)
  have h0 : C 0=bulkBoundaryColumn :=
    returning_bulk_boundary_column k R hk h
  have a82 : (C 2).a8=18 := h9
  have a83 : (C 3).a8=18 := h10
  have a84 : (C 4).a8=18 := h11
  have a85b : (C 5).a8<=18 := (s 5 (by decide)).left_bounds.a8_le
  have a85 :
      (1<=(C 5).a8 ∧ (C 5).a8<=8) ∨
      (10<=(C 5).a8 ∧ (C 5).a8<=18) := by
    change cell (fullRow k R 8) 12<=18 at a85b
    change (1<=cell (fullRow k R 8) 12 ∧ cell (fullRow k R 8) 12<=8) ∨
      (10<=cell (fullRow k R 8) 12 ∧ cell (fullRow k R 8) 12<=18)
    omega
  have early := returning_phase_eight_first_cap_range k R hk h (by omega)
  have arange :
      (C 1).a8<=7 ∨ (10<=(C 1).a8 ∧ (C 1).a8<=16) := by
    simpa only [C,actualStripColumn] using early.1
  have ninth :
      ((C 1).a9<=3 ∧ (C 2).h9=0) ∨
      (4<=(C 1).a9 ∧ (C 1).a9<=7 ∧ (C 2).h9=1) := by
    simpa only [C,actualStripColumn] using early.2
  have four := prefix_four_rows_from_three_eighteens C s h0 arange a82 a83 a84 a85 ninth
  let A := fun u i => cell (fullRow k R u) (8+i)
  let L := fun u i => lowAt (fullRow k R u) (rightFrameAt u).lowIn (8+i)
  let H := fun u i => highAt (fullRow k R u) (rightFrameAt u).highIn (8+i)
  have tr : existingThreeEntryTrace A L H :=
    existingThreeEntryActualTrace k R hk h hw
  have later := returning_first_cap_before_crop_profile k R hk h (by omega)
  have h15 : H 15 1=1 := later.2.1
  have h13 :
      (A 13 0=3 ∧ H 13 1=0) ∨
      (A 13 0=7 ∧ H 13 1=1) := later.2.2.2.1
  have hprofile11 :
      (A 11 0=1 ∧ H 11 1=0) ∨
      (A 11 0=3 ∧ H 11 1=0) ∨
      (A 11 0=5 ∧ H 11 1=1) ∨
      (A 11 0=7 ∧ H 11 1=1) := later.2.2.2.2.2
  have patterns :
      (A 11 0=1 ∧ A 11 1=8 ∧ A 11 2=16 ∧ A 11 3=18) ∨
      (A 11 0=3 ∧ A 11 1=3 ∧ A 11 2=9 ∧ A 11 3=18) ∨
      (A 11 0=5 ∧ A 11 1=7 ∧ A 11 2=11 ∧ A 11 3=18) ∨
      (A 11 0=7 ∧ A 11 1=11 ∧ A 11 2=13 ∧ A 11 3=18) := by
    simpa only [C,actualStripColumn,A] using four
  rcases patterns with h1 | h3 | h5 | h7
  · exact existingThreeEntryOneEightSixteen A L H tr
      h1.1 h1.2.1 h1.2.2.1 h13
  · exact existingThreeEntryThreeThreeNine A L H tr
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 h15
  · exact existingThreeEntryFiveSeven A L H tr h5.1 h5.2.1 hprofile11
  · exact existingThreeEntrySevenElevenThirteen A L H tr
      h7.1 h7.2.1 h7.2.2.1 h7.2.2.2 h15

/-- The exact second-cell, length-three right anchor has width seven.
Its actual next coefficient is four or fourteen, contradicting the
zero-or-nine conclusion above. -/
theorem returning_right_anchored_three_eighteen_second_entry_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hanchor : 1+3+3=(R 0).length)
    (hrun : ∀ i, i<3 → cell (fullRow k R 8) (8+1+i)=18) : False := by
  have width : (R 0).length=7 := by omega
  have a9 := hrun 0 (by decide)
  have a10 := hrun 1 (by decide)
  have a11 := hrun 2 (by decide)
  change cell (fullRow k R 8) 9=18 at a9
  change cell (fullRow k R 8) 10=18 at a10
  change cell (fullRow k R 8) 11=18 at a11
  have next := returning_three_eighteen_entry_next_zero_or_nine
    k R hk h (by omega) a9 a10 a11
  have last18 : rightCell k R 8 0=18 := by
    simpa only [rightCell,width,Nat.add_zero] using a11
  have profile := returning_fourth_last_eighteen_terminal_profile
    k R hk h (by omega) last18
  have following : cell (fullRow k R 8) 12=4 ∨
      cell (fullRow k R 8) 12=14 := by
    rcases profile.2.2.2.2 with small | large
    · left
      simpa only [rightCell,width] using small.2.2.1
    · right
      simpa only [rightCell,width] using large.2.2.1
  omega

/-- Every supplied right-anchored all18 interval of length at least three
leaves at least two actual cap cells before it. No occurrence is claimed. -/
theorem returning_right_anchored_eighteen_left_margin
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) : 2<=r := by
  by_contra hsmall
  have alternatives : r=0 ∨ r=1 := by omega
  rcases alternatives with rfl | rfl
  · have first := hrun 0 (by omega)
    change cell (fullRow k R 8) 8=18 at first
    have range := (returning_phase_eight_first_cap_range k R hk h (by omega)).1
    rcases range with small | large <;> omega
  · by_cases exact_three : n=3
    · subst n
      exact returning_right_anchored_three_eighteen_second_entry_impossible
        k R hk h hanchor hrun
    · have hn4 : 4<=n := by omega
      have a9 := hrun 0 (by omega)
      have a10 := hrun 1 (by omega)
      have a11 := hrun 2 (by omega)
      have a12 := hrun 3 (by omega)
      change cell (fullRow k R 8) 9=18 at a9
      change cell (fullRow k R 8) 10=18 at a10
      change cell (fullRow k R 8) 11=18 at a11
      change cell (fullRow k R 8) 12=18 at a12
      have next := returning_three_eighteen_entry_next_zero_or_nine
        k R hk h (by omega) a9 a10 a11
      omega

#print axioms returning_three_eighteen_entry_next_zero_or_nine
#print axioms returning_right_anchored_three_eighteen_second_entry_impossible
#print axioms returning_right_anchored_eighteen_left_margin

end NeutralNineCap.EightBulkThreeEighteenEntry
