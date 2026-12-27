import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY; uncompiled extraction of the already reviewed adjacent-column
projection. All physical columns retain the SAME positive304*k return.
Only the accepted LocalColumns closure is imported. The exported namespace
and all extracted declaration types are preserved.

The all18/carry1 loop and its fifth-column anchor are statements about
the necessary projected relation. Neither gives an Accept witness, a
returning history, an occurrence supplier, or an all-path exclusion.
-/
namespace NeutralNineCap.EightBulkPhaseEightPredecessorTransition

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

macro "existingPredecessorCorePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingPredecessorCoreWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingPredecessorCoreEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingPredecessorCoreCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingPredecessorCoreLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingPredecessorCoreLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingPredecessorCoreHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingPredecessorCoreHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

structure StripColumn where
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  l8 : Nat
  l9 : Nat
  l10 : Nat
  l11 : Nat
  h8 : Nat
  h9 : Nat
  h10 : Nat

structure ColumnBounded (C : StripColumn) : Prop where
  a8_le : C.a8≤18
  a9_le : C.a9≤18
  a10_le : C.a10≤18
  a11_le : C.a11≤18
  l8_le : C.l8≤1
  l9_le : C.l9≤1
  l10_le : C.l10≤1
  l11_le : C.l11≤1
  h8_le : C.h8≤1
  h9_le : C.h9≤1
  h10_le : C.h10≤1

/-- X is immediately LEFT of Y. Odd9 updates X; even8/even10 update Y. -/
structure PredecessorStep (X Y : StripColumn) : Prop where
  left_bounds : ColumnBounded X
  right_bounds : ColumnBounded Y
  low8 : Y.l8=(X.a8+X.l8)/10
  high8 : X.h8=(X.a8+Y.h8)/10
  even8 : Y.a9=(Y.a8+Y.l8)%10+(X.a8+Y.h8)%10
  low9 : Y.l9=(X.a9+X.l9)/10
  high9 : X.h9=(X.a9+Y.h9)/10
  odd9 : X.a10=(X.a9+X.l9)%10+(X.a9+Y.h9)%10
  low10 : Y.l10=(X.a10+X.l10)/10
  high10 : X.h10=(X.a10+Y.h10)/10
  even10 : Y.a11=(Y.a10+Y.l10)%10+(X.a10+Y.h10)%10
  low11 : Y.l11=(X.a11+X.l11)/10

def actualStripColumn (k : Nat) (R : Nat → List Nat) (j : Nat) : StripColumn :=
  { a8 := cell (fullRow k R 8) j
    a9 := cell (fullRow k R 9) j
    a10 := cell (fullRow k R 10) j
    a11 := cell (fullRow k R 11) j
    l8 := lowAt (fullRow k R 8) (rightFrameAt 8).lowIn j
    l9 := lowAt (fullRow k R 9) (rightFrameAt 9).lowIn j
    l10 := lowAt (fullRow k R 10) (rightFrameAt 10).lowIn j
    l11 := lowAt (fullRow k R 11) (rightFrameAt 11).lowIn j
    h8 := highAt (fullRow k R 8) (rightFrameAt 8).highIn j
    h9 := highAt (fullRow k R 9) (rightFrameAt 9).highIn j
    h10 := highAt (fullRow k R 10) (rightFrameAt 10).highIn j }

private theorem actual_column_bounded
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (j : Nat) :
    ColumnBounded (actualStripColumn k R j) := by
  exact {
    a8_le := existingPredecessorCoreCellBound (fullRow k R 8)
      (existingPredecessorCoreEdge k R hk h 8).1 j
    a9_le := existingPredecessorCoreCellBound (fullRow k R 9)
      (existingPredecessorCoreEdge k R hk h 9).1 j
    a10_le := existingPredecessorCoreCellBound (fullRow k R 10)
      (existingPredecessorCoreEdge k R hk h 10).1 j
    a11_le := existingPredecessorCoreCellBound (fullRow k R 11)
      (existingPredecessorCoreEdge k R hk h 11).1 j
    l8_le := existingPredecessorCoreLowBound (fullRow k R 8)
      (existingPredecessorCoreEdge k R hk h 8).1 (rightFrameAt 8).lowIn j (low_in_le 8)
    l9_le := existingPredecessorCoreLowBound (fullRow k R 9)
      (existingPredecessorCoreEdge k R hk h 9).1 (rightFrameAt 9).lowIn j (low_in_le 9)
    l10_le := existingPredecessorCoreLowBound (fullRow k R 10)
      (existingPredecessorCoreEdge k R hk h 10).1 (rightFrameAt 10).lowIn j (low_in_le 10)
    l11_le := existingPredecessorCoreLowBound (fullRow k R 11)
      (existingPredecessorCoreEdge k R hk h 11).1 (rightFrameAt 11).lowIn j (low_in_le 11)
    h8_le := existingPredecessorCoreHighBound (fullRow k R 8)
      (existingPredecessorCoreEdge k R hk h 8).1 (rightFrameAt 8).highIn j
      ((table_shape (8%76) (Nat.mod_lt _ (by decide))).highIn)
    h9_le := existingPredecessorCoreHighBound (fullRow k R 9)
      (existingPredecessorCoreEdge k R hk h 9).1 (rightFrameAt 9).highIn j
      ((table_shape (9%76) (Nat.mod_lt _ (by decide))).highIn)
    h10_le := existingPredecessorCoreHighBound (fullRow k R 10)
      (existingPredecessorCoreEdge k R hk h 10).1 (rightFrameAt 10).highIn j
      ((table_shape (10%76) (Nat.mod_lt _ (by decide))).highIn) }

/-- The SAME history supplies this relation at every positive interior
complete-row coordinate. All three outgoing edges have actual crop0. -/
theorem returning_adjacent_predecessor_step
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j : Nat) (hj : 0<j) (hmargin : j+1<8+(R 0).length) :
    PredecessorStep (actualStripColumn k R j)
      (actualStripColumn k R (j+1)) := by
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw := (existingPredecessorCorePorts u).1
    have hr := existingPredecessorCoreWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have hlow (u : Nat) :
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (j+1)=
        (cell (fullRow k R u) j+
          lowAt (fullRow k R u) (rightFrameAt u).lowIn j)/10 :=
    existingPredecessorCoreLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [hlen]; omega)
  have hhigh (u : Nat) :
      highAt (fullRow k R u) (rightFrameAt u).highIn j=
        (cell (fullRow k R u) j+
          highAt (fullRow k R u) (rightFrameAt u).highIn (j+1))/10 :=
    existingPredecessorCoreHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [hlen]; omega)
  have crop8 : (rightFrameAt 8).targetLeft.length=0 := rfl
  have crop9 : (rightFrameAt 9).targetLeft.length=0 := rfl
  have crop10 : (rightFrameAt 10).targetLeft.length=0 := rfl
  have parity8 : 8%2=0 := by decide
  have parity9 : ¬9%2=0 := by decide
  have parity10 : 10%2=0 := by decide
  have sub : j+1-1=j := by omega
  have step8 := right_cap_interior_step 8 (j+1)
    (fullRow k R 8) (fullRow k R 9) (existingPredecessorCoreEdge k R hk h 8)
    (by omega) (by rw [hlen]; omega)
    (by rw [crop8]; omega) (by rw [crop8,Nat.sub_zero,hlen]; omega)
  have step9 := right_cap_interior_step 9 j
    (fullRow k R 9) (fullRow k R 10) (existingPredecessorCoreEdge k R hk h 9)
    hj (by rw [hlen]; omega)
    (by rw [crop9]; omega) (by rw [crop9,Nat.sub_zero,hlen]; omega)
  have step10 := right_cap_interior_step 10 (j+1)
    (fullRow k R 10) (fullRow k R 11) (existingPredecessorCoreEdge k R hk h 10)
    (by omega) (by rw [hlen]; omega)
    (by rw [crop10]; omega) (by rw [crop10,Nat.sub_zero,hlen]; omega)
  refine {
    left_bounds := actual_column_bounded k R hk h j
    right_bounds := actual_column_bounded k R hk h (j+1)
    low8 := hlow 8
    high8 := hhigh 8
    even8 := ?_
    low9 := hlow 9
    high9 := hhigh 9
    odd9 := ?_
    low10 := hlow 10
    high10 := hhigh 10
    even10 := ?_
    low11 := hlow 11 }
  · simpa only [actualStripColumn,cell,crop8,Nat.sub_zero,parity8,ite_true,sub]
      using step8
  · simpa only [actualStripColumn,cell,crop9,Nat.sub_zero,parity9,ite_false]
      using step9
  · simpa only [actualStripColumn,cell,crop10,Nat.sub_zero,parity10,ite_true,sub]
      using step10

/-- Iteration keeps one actual row family, rather than independently
choosing columns that satisfy the projected relation. -/
theorem returning_predecessor_chain
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j n : Nat) (hj : 0<j) (hmargin : j+n<8+(R 0).length) :
    ∀ i, i<n → PredecessorStep (actualStripColumn k R (j+i))
      (actualStripColumn k R (j+i+1)) := by
  intro i hi
  exact returning_adjacent_predecessor_step k R hk h (j+i)
    (by omega) (by omega)

def eighteenColumn : StripColumn :=
  { a8 := 18, a9 := 18, a10 := 18, a11 := 18,
    l8 := 1, l9 := 1, l10 := 1, l11 := 1,
    h8 := 1, h9 := 1, h10 := 1 }

/-- Only the finite necessary relation is asserted to have this loop. -/
theorem eighteen_local_fixed_point :
    PredecessorStep eighteenColumn eighteenColumn := by
  exact {
    left_bounds := by constructor <;> decide
    right_bounds := by constructor <;> decide
    low8 := by rfl
    high8 := by rfl
    even8 := by rfl
    low9 := by rfl
    high9 := by rfl
    odd9 := by rfl
    low10 := by rfl
    high10 := by rfl
    even10 := by rfl
    low11 := by rfl }

/-- A stronger physical invariant or restricted reachable relation is
needed for a strict-ranking argument. This is not a return example. -/
theorem no_strict_rank_for_all_projected_steps (rank : StripColumn → Nat) :
    ¬(∀ X Y, PredecessorStep X Y → rank X<rank Y) := by
  intro hr
  have hh := hr eighteenColumn eighteenColumn eighteen_local_fixed_point
  omega

/-- This column is only the projected fifth-cell data in the z10 branch. -/
def fifthAnchorColumn : StripColumn :=
  { a8 := 10, a9 := 10, a10 := 1, a11 := 10,
    l8 := 1, l9 := 1, l10 := 1, l11 := 1,
    h8 := 1, h9 := 1, h10 := 0 }

/-- The local all18 loop can feed the branch's projected fifth column.
Neither this edge nor the loop supplies a complete physical history. -/
theorem eighteen_feeds_fifth_anchor :
    PredecessorStep eighteenColumn fifthAnchorColumn := by
  exact {
    left_bounds := by constructor <;> decide
    right_bounds := by constructor <;> decide
    low8 := by rfl
    high8 := by rfl
    even8 := by rfl
    low9 := by rfl
    high9 := by rfl
    odd9 := by rfl
    low10 := by rfl
    high10 := by rfl
    even10 := by rfl
    low11 := by rfl }

/-- Arbitrarily many projected predecessor steps can reach this anchor.
No actual row, fixed bulk prefix, later phase, or Accept is constructed. -/
theorem arbitrary_projected_chain_to_fifth_anchor (n : Nat) :
    ∃ C : Nat → StripColumn,
      C (n+1)=fifthAnchorColumn ∧
      (∀ i, i≤n → C i=eighteenColumn) ∧
      (∀ i, i≤n → PredecessorStep (C i) (C (i+1))) := by
  refine ⟨fun i => if i≤n then eighteenColumn else fifthAnchorColumn,?_,?_,?_⟩
  · have hnot : ¬n+1≤n := by omega
    simp only [hnot,ite_false]
  · intro i hi
    simp only [hi,ite_true]
  · intro i hi
    by_cases last : i=n
    · subst i
      have hnot : ¬n+1≤n := by omega
      simpa only [Nat.le_refl,hnot,ite_true,ite_false] using
        eighteen_feeds_fifth_anchor
    · have hn : i+1≤n := by omega
      simpa only [hi,hn,ite_true] using eighteen_local_fixed_point

#print axioms returning_adjacent_predecessor_step
#print axioms returning_predecessor_chain
#print axioms eighteen_local_fixed_point
#print axioms no_strict_rank_for_all_projected_steps
#print axioms eighteen_feeds_fifth_anchor
#print axioms arbitrary_projected_chain_to_fifth_anchor

end NeutralNineCap.EightBulkPhaseEightPredecessorTransition
