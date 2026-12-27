import P196.NeutralNineCap.EightBulkPhaseEightPredecessorCore
import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY; uncompiled. The fixed eight-cell bulk supplies the actual
left boundary of the reviewed four-row projection. Its first three cap
columns cannot equal the all18/carry1 state, but four projected steps
from that same boundary reach the state. Arbitrarily many copies of the
projected loop can then precede the existing fifth-column anchor.

The conditional physical supplier below uses one SAME positive304*k
return and an explicitly stated Phase8 prefix. Every inlet is obtained
from the actual scans; the prefix is not proved to occur. A separate
four-row, width9 calculation realizes the left boundary and the interior
window projection with actual scans, and explicitly fails the Phase8
terminal equality. It is not an Accept or returning-cap witness.

The pending CropClock theorem rules out the displayed entry on a SAME
actual return from its first Phase11 cap cell alone. Its independent
Phase8 prefix theorem already excludes the first two displayed cap cells. Thus weak projected reachability cannot by itself rule out the
loop, while this particular projected entry fails longer-time physical
constraints. No all-entry-path exclusion is claimed.

No new time or space periodicity, freely chosen physical inlet, merged
executable input, proof acceptance, or repeated finite-window census is
claimed. The two direct imports are the extracted projection core and unchanged
CropClock. Their closure contains exactly the same 100 accepted records
plus these two pending providers, with no suffix-chain or Phase8 object
admission. All 13 original public types are retained.
-/
namespace NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightPredecessorTransition

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Complete-row index7, immediately before the first actual cap cell. -/
def bulkBoundaryColumn : StripColumn :=
  { a8 := 0, a9 := 10, a10 := 0, a11 := 10,
    l8 := 1, l9 := 0, l10 := 1, l11 := 0,
    h8 := 0, h9 := 1, h10 := 0 }

def entryOne : StripColumn :=
  { a8 := 10, a9 := 1, a10 := 4, a11 := 4,
    l8 := 0, l9 := 1, l10 := 0, l11 := 1,
    h8 := 1, h9 := 0, h10 := 0 }

def entryTwo : StripColumn :=
  { a8 := 18, a9 := 10, a10 := 1, a11 := 5,
    l8 := 1, l9 := 0, l10 := 0, l11 := 0,
    h8 := 1, h9 := 1, h10 := 0 }

def entryThree : StripColumn :=
  { a8 := 18, a9 := 18, a10 := 18, a11 := 10,
    l8 := 1, l9 := 1, l10 := 0, l11 := 0,
    h8 := 1, h9 := 1, h10 := 1 }

private theorem strip_eq (X Y : StripColumn)
    (a8 : X.a8=Y.a8) (a9 : X.a9=Y.a9)
    (a10 : X.a10=Y.a10) (a11 : X.a11=Y.a11)
    (l8 : X.l8=Y.l8) (l9 : X.l9=Y.l9)
    (l10 : X.l10=Y.l10) (l11 : X.l11=Y.l11)
    (h8 : X.h8=Y.h8) (h9 : X.h9=Y.h9)
    (h10 : X.h10=Y.h10) : X=Y := by
  cases X
  cases Y
  simp_all

private theorem high_one (a b c : Nat)
    (ha : 10<=a) (hA : a<=18) (hb : b<=1)
    (hc : c=(a+b)/10) : c=1 := by omega

private theorem high_zero (a b c : Nat)
    (ha : a<=8) (hb : b<=1)
    (hc : c=(a+b)/10) : c=0 := by omega

/-- The reverse carries here are derived from the SAME bounded full rows.
No reverse inlet at the first cap cell is guessed. -/
theorem returning_bulk_boundary_column
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    actualStripColumn k R 7=bulkBoundaryColumn := by
  have hlen (u : Nat) : 7<(fullRow k R u).length := by
    have hp := (existingPredecessorCorePorts u).1
    simp only [fullRow,List.length_append,hp]
    omega
  have hb (u : Nat) :
      highAt (fullRow k R u) (rightFrameAt u).highIn 8<=1 :=
    existingPredecessorCoreHighBound (fullRow k R u)
      (existingPredecessorCoreEdge k R hk h u).1 (rightFrameAt u).highIn 8
      ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have a8 : cell (fullRow k R 8) 7=0 := rfl
  have a9 : cell (fullRow k R 9) 7=10 := rfl
  have a10 : cell (fullRow k R 10) 7=0 := rfl
  have h8 := existingPredecessorCoreHighSucc (fullRow k R 8)
    (rightFrameAt 8).highIn 7 (hlen 8)
  have h9 := existingPredecessorCoreHighSucc (fullRow k R 9)
    (rightFrameAt 9).highIn 7 (hlen 9)
  have h10 := existingPredecessorCoreHighSucc (fullRow k R 10)
    (rightFrameAt 10).highIn 7 (hlen 10)
  have v8 : highAt (fullRow k R 8) (rightFrameAt 8).highIn 7=0 :=
    high_zero (cell (fullRow k R 8) 7)
      (highAt (fullRow k R 8) (rightFrameAt 8).highIn 8)
      (highAt (fullRow k R 8) (rightFrameAt 8).highIn 7)
      (by rw [a8] <;> decide) (hb 8) h8
  have v9 : highAt (fullRow k R 9) (rightFrameAt 9).highIn 7=1 :=
    high_one (cell (fullRow k R 9) 7)
      (highAt (fullRow k R 9) (rightFrameAt 9).highIn 8)
      (highAt (fullRow k R 9) (rightFrameAt 9).highIn 7)
      (by rw [a9] <;> decide) (by rw [a9] <;> decide) (hb 9) h9
  have v10 : highAt (fullRow k R 10) (rightFrameAt 10).highIn 7=0 :=
    high_zero (cell (fullRow k R 10) 7)
      (highAt (fullRow k R 10) (rightFrameAt 10).highIn 8)
      (highAt (fullRow k R 10) (rightFrameAt 10).highIn 7)
      (by rw [a10] <;> decide) (hb 10) h10
  simp only [actualStripColumn,bulkBoundaryColumn,v8,v9,v10] <;> rfl

/-- The first cap cell is complete-row index8. Its reverse carry at
Phase9 is forced by the fixed bulk cell's actual odd9 output. -/
theorem returning_first_cap_ports
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    (actualStripColumn k R 8).l8=0 ∧
    (actualStripColumn k R 8).l9=1 ∧
    (actualStripColumn k R 8).l10=0 ∧
    (actualStripColumn k R 8).l11=1 ∧
    (actualStripColumn k R 8).h9=0 := by
  have s := returning_adjacent_predecessor_step k R hk h 7
    (by decide) (by omega)
  have q := s.odd9
  rw [returning_bulk_boundary_column k R hk h] at q
  change 0=(10+0)%10+(10+(actualStripColumn k R 8).h9)%10 at q
  have hb : (actualStripColumn k R 8).h9<=1 := s.right_bounds.h9_le
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  omega

/-- This is an exact path in the necessary projection only. -/
theorem projected_entry_path :
    PredecessorStep bulkBoundaryColumn entryOne ∧
    PredecessorStep entryOne entryTwo ∧
    PredecessorStep entryTwo entryThree ∧
    PredecessorStep entryThree eighteenColumn := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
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

/-- Reachability starts at the genuine fixed-bulk tuple, but retains only
the reviewed necessary adjacent relation. It is not physical reachability. -/
inductive BulkReachable : StripColumn → Prop
  | start : BulkReachable bulkBoundaryColumn
  | step {X Y : StripColumn} :
      BulkReachable X → PredecessorStep X Y → BulkReachable Y

theorem eighteen_reachable_from_bulk : BulkReachable eighteenColumn := by
  obtain ⟨s0,s1,s2,s3⟩ := projected_entry_path
  exact BulkReachable.step
    (BulkReachable.step (BulkReachable.step
      (BulkReachable.step BulkReachable.start s0) s1) s2) s3

/-- Every actual column is in this weak boundary-reachable over-approximation.
The converse is deliberately absent. -/
theorem returning_bulk_reachable_column
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 7+n<8+(R 0).length) :
    BulkReachable (actualStripColumn k R (7+n)) := by
  revert hn
  induction n with
  | zero =>
    intro hn
    simpa only [Nat.add_zero,returning_bulk_boundary_column k R hk h]
      using BulkReachable.start
  | succ n ih =>
    intro hn
    have hp := ih (by omega)
    have hs := returning_adjacent_predecessor_step k R hk h (7+n)
      (by omega) (by omega)
    simpa only [Nat.add_assoc] using BulkReachable.step hp hs

/-- A forward invariant using only this relation and this bulk start
must include the all18 state. Extra physical information is necessary. -/
theorem bulk_step_invariant_contains_eighteen
    (I : StripColumn → Prop) (hstart : I bulkBoundaryColumn)
    (hstep : ∀ X Y, I X → PredecessorStep X Y → I Y) :
    I eighteenColumn := by
  obtain ⟨s0,s1,s2,s3⟩ := projected_entry_path
  exact hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ hstart s0) s1) s2) s3

/-- Even restriction to boundary-reachable projected states does not
permit a strict natural-number rank on every projected edge. -/
theorem no_bulk_reachable_strict_rank (rank : StripColumn → Nat) :
    ¬(∀ X Y, BulkReachable X → PredecessorStep X Y →
      rank X<rank Y) := by
  intro hr
  have hh := hr eighteenColumn eighteenColumn
    eighteen_reachable_from_bulk eighteen_local_fixed_point
  omega

def entryColumn : Nat → StripColumn
  | 0 => bulkBoundaryColumn
  | 1 => entryOne
  | 2 => entryTwo
  | 3 => entryThree
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => eighteenColumn

private theorem entry_later (i : Nat) (hi : 4<=i) :
    entryColumn i=eighteenColumn := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  rfl

private theorem entry_step (i : Nat) :
    PredecessorStep (entryColumn i) (entryColumn (i+1)) := by
  by_cases hi : i<4
  · have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact projected_entry_path.1
    · exact projected_entry_path.2.1
    · exact projected_entry_path.2.2.1
    · exact projected_entry_path.2.2.2
  · rw [entry_later i (by omega),entry_later (i+1) (by omega)]
    exact eighteen_local_fixed_point

/-- Four boundary-entry edges, n loop edges, then the existing fifth
anchor edge. These remain projected columns, not a complete return. -/
theorem arbitrary_bulk_loop_to_fifth_anchor (n : Nat) :
    ∃ C : Nat → StripColumn,
      C 0=bulkBoundaryColumn ∧ C (n+5)=fifthAnchorColumn ∧
      (∀ i, 4<=i → i<=n+4 → C i=eighteenColumn) ∧
      (∀ i, i<n+5 → PredecessorStep (C i) (C (i+1))) := by
  let C := fun i => if i<=n+4 then entryColumn i else fifthAnchorColumn
  refine ⟨C,?_,?_,?_,?_⟩
  · simp only [C,show 0<=n+4 from by omega,ite_true,entryColumn]
  · simp only [C,show ¬n+5<=n+4 from by omega,ite_false]
  · intro i hi hn
    simp only [C,hn,ite_true,entry_later i hi]
  · intro i hi
    by_cases he : i=n+4
    · subst i
      have hn : ¬n+4+1<=n+4 := by omega
      simpa only [C,Nat.le_refl,hn,ite_true,ite_false,
        entry_later (n+4) (by omega)] using eighteen_feeds_fifth_anchor
    · have h0 : i<=n+4 := by omega
      have h1 : i+1<=n+4 := by omega
      simpa only [C,h0,h1,ite_true] using entry_step i

private theorem predecessor_eighteen (X : StripColumn)
    (s : PredecessorStep X eighteenColumn) :
    X.a8=18 ∧ X.a9=18 ∧ X.a10=18 ∧ X.h8=1 ∧ X.h9=1 := by
  have a8b := s.left_bounds.a8_le
  have a9b := s.left_bounds.a9_le
  have a10b := s.left_bounds.a10_le
  have l8b := s.left_bounds.l8_le
  have l9b := s.left_bounds.l9_le
  have l10b := s.left_bounds.l10_le
  have e8 := s.even8
  have e10 := s.even10
  have l8 := s.low8
  have l9 := s.low9
  have l10 := s.low10
  have o9 := s.odd9
  have h8 := s.high8
  have h9 := s.high9
  change 18=(18+1)%10+(X.a8+1)%10 at e8
  change 18=(18+1)%10+(X.a10+1)%10 at e10
  change 1=(X.a8+X.l8)/10 at l8
  change 1=(X.a9+X.l9)/10 at l9
  change 1=(X.a10+X.l10)/10 at l10
  change X.a10=(X.a9+X.l9)%10+(X.a9+1)%10 at o9
  change X.h8=(X.a8+1)/10 at h8
  change X.h9=(X.a9+1)/10 at h9
  have x8 : X.a8=18 := by omega
  have x10 : X.a10=18 := by omega
  have x9 : X.a9=18 := by
    have bit : X.l9=0 ∨ X.l9=1 := by omega
    rcases bit with hb | hb <;> omega
  exact ⟨x8,x9,x10,by omega,by omega⟩

private theorem three_steps_not_eighteen (C : Nat → StripColumn)
    (h0 : C 0=bulkBoundaryColumn)
    (s0 : PredecessorStep (C 0) (C 1))
    (s1 : PredecessorStep (C 1) (C 2))
    (s2 : PredecessorStep (C 2) (C 3)) :
    C 1≠eighteenColumn ∧ C 2≠eighteenColumn ∧ C 3≠eighteenColumn := by
  have firstLow : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have firstHigh : (C 1).h9=0 := by
    have q := s0.odd9
    have b := s0.right_bounds.h9_le
    rw [h0] at q
    change 0=(10+0)%10+(10+(C 1).h9)%10 at q
    omega
  refine ⟨?_,?_,?_⟩
  · intro he
    rw [he] at firstLow
    change 1=0 at firstLow
    omega
  · intro he
    rw [he] at s1
    have hp := predecessor_eighteen (C 1) s1
    omega
  · intro he
    rw [he] at s2
    obtain ⟨a82,a92,a102,h82,h92⟩ := predecessor_eighteen (C 2) s2
    have q8 := s1.even8
    have ql := s1.low8
    have qb := s1.left_bounds.a8_le
    have qlb := s1.left_bounds.l8_le
    have qrb := s1.right_bounds.l8_le
    rw [a82,a92,h82] at q8
    have a81 : (C 1).a8=18 := by omega
    have h81 := s1.high8
    rw [a81,h82] at h81
    have a91 := s0.even8
    rw [h0] at a91
    change (C 1).a9=((C 1).a8+(C 1).l8)%10+
      (0+(C 1).h8)%10 at a91
    rw [a81,firstLow,h81] at a91
    have hh := s1.high9
    rw [firstHigh,h92] at hh
    omega

/-- The projected entry distance is sharp: the first three cap columns
are excluded, while the explicit projected path reaches the fourth. -/
theorem returning_first_three_columns_not_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3<=(R 0).length) :
    actualStripColumn k R 8≠eighteenColumn ∧
    actualStripColumn k R 9≠eighteenColumn ∧
    actualStripColumn k R 10≠eighteenColumn := by
  let C := fun i => actualStripColumn k R (7+i)
  apply three_steps_not_eighteen C
  · exact returning_bulk_boundary_column k R hk h
  · exact returning_adjacent_predecessor_step k R hk h 7
      (by decide) (by omega)
  · exact returning_adjacent_predecessor_step k R hk h 8
      (by decide) (by omega)
  · exact returning_adjacent_predecessor_step k R hk h 9
      (by decide) (by omega)

private theorem five_cell_prefix_projection
    (C : Nat → StripColumn)
    (s : ∀ i, i<=5 → PredecessorStep (C i) (C (i+1)))
    (h0 : C 0=bulkBoundaryColumn)
    (a81 : (C 1).a8=10) (a82 : (C 2).a8=18)
    (a83 : (C 3).a8=18) (a84 : (C 4).a8=18)
    (a85 : (C 5).a8=18) :
    (C 1).a11=4 ∧ (C 2).a11=5 ∧ (C 3).a11=10 ∧
    C 4=eighteenColumn := by
  have s0 := s 0 (by decide)
  have s1 := s 1 (by decide)
  have s2 := s 2 (by decide)
  have s3 := s 3 (by decide)
  have s4 := s 4 (by decide)
  have s5 := s 5 (by decide)
  have h81 : (C 1).h8=1 :=
    high_one (C 1).a8 (C 2).h8 (C 1).h8
      (by rw [a81] <;> decide) s1.left_bounds.a8_le
      s1.right_bounds.h8_le s1.high8
  have h82 : (C 2).h8=1 :=
    high_one (C 2).a8 (C 3).h8 (C 2).h8
      (by rw [a82] <;> decide) s2.left_bounds.a8_le
      s2.right_bounds.h8_le s2.high8
  have h83 : (C 3).h8=1 :=
    high_one (C 3).a8 (C 4).h8 (C 3).h8
      (by rw [a83] <;> decide) s3.left_bounds.a8_le
      s3.right_bounds.h8_le s3.high8
  have h84 : (C 4).h8=1 :=
    high_one (C 4).a8 (C 5).h8 (C 4).h8
      (by rw [a84] <;> decide) s4.left_bounds.a8_le
      s4.right_bounds.h8_le s4.high8
  have h85 : (C 5).h8=1 :=
    high_one (C 5).a8 (C 6).h8 (C 5).h8
      (by rw [a85] <;> decide) s5.left_bounds.a8_le
      s5.right_bounds.h8_le s5.high8
  have l81 : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have a91 : (C 1).a9=1 := by
    simpa only [h0,bulkBoundaryColumn,a81,l81,h81] using s0.even8
  have l82 : (C 2).l8=1 := by
    simpa only [a81,l81] using s1.low8
  have a92 : (C 2).a9=10 := by
    simpa only [a82,l82,a81,h82] using s1.even8
  have l83 : (C 3).l8=1 := by
    simpa only [a82,l82] using s2.low8
  have a93 : (C 3).a9=18 := by
    simpa only [a83,l83,a82,h83] using s2.even8
  have l84 : (C 4).l8=1 := by
    simpa only [a83,l83] using s3.low8
  have a94 : (C 4).a9=18 := by
    simpa only [a84,l84,a83,h84] using s3.even8
  have l85 : (C 5).l8=1 := by
    simpa only [a84,l84] using s4.low8
  have a95 : (C 5).a9=18 := by
    simpa only [a85,l85,a84,h85] using s4.even8
  have h91 : (C 1).h9=0 :=
    high_zero (C 1).a9 (C 2).h9 (C 1).h9
      (by rw [a91] <;> decide) s1.right_bounds.h9_le s1.high9
  have h92 : (C 2).h9=1 :=
    high_one (C 2).a9 (C 3).h9 (C 2).h9
      (by rw [a92] <;> decide) s2.left_bounds.a9_le
      s2.right_bounds.h9_le s2.high9
  have h93 : (C 3).h9=1 :=
    high_one (C 3).a9 (C 4).h9 (C 3).h9
      (by rw [a93] <;> decide) s3.left_bounds.a9_le
      s3.right_bounds.h9_le s3.high9
  have h94 : (C 4).h9=1 :=
    high_one (C 4).a9 (C 5).h9 (C 4).h9
      (by rw [a94] <;> decide) s4.left_bounds.a9_le
      s4.right_bounds.h9_le s4.high9
  have h95 : (C 5).h9=1 :=
    high_one (C 5).a9 (C 6).h9 (C 5).h9
      (by rw [a95] <;> decide) s5.left_bounds.a9_le
      s5.right_bounds.h9_le s5.high9
  have l91 : (C 1).l9=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low9
  have a101 : (C 1).a10=4 := by
    simpa only [a91,l91,h92] using s1.odd9
  have l92 : (C 2).l9=0 := by
    simpa only [a91,l91] using s1.low9
  have a102 : (C 2).a10=1 := by
    simpa only [a92,l92,h93] using s2.odd9
  have l93 : (C 3).l9=1 := by
    simpa only [a92,l92] using s2.low9
  have a103 : (C 3).a10=18 := by
    simpa only [a93,l93,h94] using s3.odd9
  have l94 : (C 4).l9=1 := by
    simpa only [a93,l93] using s3.low9
  have a104 : (C 4).a10=18 := by
    simpa only [a94,l94,h95] using s4.odd9
  have h101 : (C 1).h10=0 :=
    high_zero (C 1).a10 (C 2).h10 (C 1).h10
      (by rw [a101] <;> decide) s1.right_bounds.h10_le s1.high10
  have h102 : (C 2).h10=0 :=
    high_zero (C 2).a10 (C 3).h10 (C 2).h10
      (by rw [a102] <;> decide) s2.right_bounds.h10_le s2.high10
  have h103 : (C 3).h10=1 :=
    high_one (C 3).a10 (C 4).h10 (C 3).h10
      (by rw [a103] <;> decide) s3.left_bounds.a10_le
      s3.right_bounds.h10_le s3.high10
  have h104 : (C 4).h10=1 :=
    high_one (C 4).a10 (C 5).h10 (C 4).h10
      (by rw [a104] <;> decide) s4.left_bounds.a10_le
      s4.right_bounds.h10_le s4.high10
  have l101 : (C 1).l10=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low10
  have a111 : (C 1).a11=4 := by
    simpa only [h0,bulkBoundaryColumn,a101,l101,h101] using s0.even10
  have l111 : (C 1).l11=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low11
  have l102 : (C 2).l10=0 := by
    simpa only [a101,l101] using s1.low10
  have a112 : (C 2).a11=5 := by
    simpa only [a102,l102,a101,h102] using s1.even10
  have l112 : (C 2).l11=0 := by
    simpa only [a111,l111] using s1.low11
  have l103 : (C 3).l10=0 := by
    simpa only [a102,l102] using s2.low10
  have a113 : (C 3).a11=10 := by
    simpa only [a103,l103,a102,h103] using s2.even10
  have l113 : (C 3).l11=0 := by
    simpa only [a112,l112] using s2.low11
  have l104 : (C 4).l10=1 := by
    simpa only [a103,l103] using s3.low10
  have a114 : (C 4).a11=18 := by
    simpa only [a104,l104,a103,h104] using s3.even10
  have l114 : (C 4).l11=1 := by
    simpa only [a113,l113] using s3.low11
  exact ⟨a111,a112,a113,
    strip_eq _ _ a84 a94 a104 a114 l84 l94 l104 l114 h84 h94 h104⟩

/-- Conditional occurrence at complete-row index11, the fourth cap cell.
Extra premises: width at least6 and the explicit SAME Phase8 prefix
[10,18,18,18,18]. No carry is a free premise, and no occurrence of this
prefix in a return is asserted. The sixth cap cell supplies only genuine
bounded successor scans at the edge of this five-cell calculation. -/
private theorem actual_five_cell_prefix_projection
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length)
    (hprefix : ∃ T : List Nat, R 8=[10,18,18,18,18]++T) :
    cell (fullRow k R 11) 8=4 ∧
    cell (fullRow k R 11) 9=5 ∧
    cell (fullRow k R 11) 10=10 ∧
    actualStripColumn k R 11=eighteenColumn := by
  obtain ⟨T,hprefix⟩ := hprefix
  have htime : 8<304*k := by omega
  have hp : periodicRow (304*k) R 8=[10,18,18,18,18]++T := by
    simpa only [periodicRow,Nat.mod_eq_of_lt htime] using hprefix
  let C := fun i => actualStripColumn k R (7+i)
  have s (i : Nat) (hi : i<=5) :
      PredecessorStep (C i) (C (i+1)) := by
    simpa only [C,Nat.add_assoc] using
      returning_adjacent_predecessor_step k R hk h (7+i)
        (by omega) (by omega)
  have h0 : C 0=bulkBoundaryColumn :=
    returning_bulk_boundary_column k R hk h
  have a81 : (C 1).a8=10 := by
    change (word 8++periodicRow (304*k) R 8).getD 8 0=10
    rw [hp] <;> rfl
  have a82 : (C 2).a8=18 := by
    change (word 8++periodicRow (304*k) R 8).getD 9 0=18
    rw [hp] <;> rfl
  have a83 : (C 3).a8=18 := by
    change (word 8++periodicRow (304*k) R 8).getD 10 0=18
    rw [hp] <;> rfl
  have a84 : (C 4).a8=18 := by
    change (word 8++periodicRow (304*k) R 8).getD 11 0=18
    rw [hp] <;> rfl
  have a85 : (C 5).a8=18 := by
    change (word 8++periodicRow (304*k) R 8).getD 12 0=18
    rw [hp] <;> rfl
  exact five_cell_prefix_projection C s h0 a81 a82 a83 a84 a85

/-- The original conditional projection, now retained together with its
longer-time obstruction. The prefix is an explicit premise. -/
theorem returning_eighteen_of_five_cell_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length)
    (hprefix : ∃ T : List Nat, R 8=[10,18,18,18,18]++T) :
    actualStripColumn k R 11=eighteenColumn :=
  (actual_five_cell_prefix_projection k R hk h hw hprefix).2.2.2

/-- The concrete projected path cannot be the first three actual cap
columns of a SAME positive return. CropClock's actual phase11--15 head
restriction excludes its first displayed phase11 cap value4. The statement
still concerns only these three displayed entry columns. -/
theorem returning_three_displayed_entry_columns_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3<=(R 0).length) :
    ¬(actualStripColumn k R 8=entryOne ∧
      actualStripColumn k R 9=entryTwo ∧
      actualStripColumn k R 10=entryThree) := by
  rintro ⟨h1,_,_⟩
  have ha : cell (fullRow k R 11) 8=4 :=
    congrArg StripColumn.a11 h1
  have hw1 : 1<=(R 0).length :=
    Nat.le_trans (by decide : 1<=3) hw
  have hc :=
    (EightBulkLeftBoundaryCropClock.returning_first_cap_before_crop_profile
      k R hk h hw1).2.2.2.2.2
  rcases hc with h1 | h3 | h5 | h7
  · exact (by decide : ¬((4 : Nat)=1)) (ha.symm.trans h1.1)
  · exact (by decide : ¬((4 : Nat)=3)) (ha.symm.trans h3.1)
  · exact (by decide : ¬((4 : Nat)=5)) (ha.symm.trans h5.1)
  · exact (by decide : ¬((4 : Nat)=7)) (ha.symm.trans h7.1)

/-- A direct SAME-return exclusion of this explicit Phase8 prefix. The
unchanged CropClock endpoint supplies the additional longer-time
constraint absent from PredecessorStep. No other entry prefix is excluded
by this statement. -/
theorem returning_five_cell_entry_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6<=(R 0).length) :
    ¬∃ T : List Nat, R 8=[10,18,18,18,18]++T := by
  rintro ⟨T,hprefix⟩
  exact (And.right ⟨hw,
    EightBulkLeftBoundaryCropClock.returning_phase_eight_ten_eighteen_prefix_impossible
      k R hk h⟩) ⟨[18,18,18]++T,hprefix⟩

/-- One selected finite row family, not a returning history. Only four
displayed times are used; no additional temporal periodicity is assumed. -/
def finiteCap : Nat → List Nat
  | 8 => [10,18,18,18,18,18,18,18,18]
  | 9 => [1,10,18,18,18,18,18,18,18]
  | 10 => [4,1,18,18,18,18,18,18,17]
  | 11 => [4,5,10,18,18,18,18,18,17]
  | _ => []

def finiteRow (u : Nat) : List Nat := word u++finiteCap u

/-- These are the actual scans of the four explicit finite rows. -/
def scannedFiniteColumn (j : Nat) : StripColumn :=
  { a8 := cell (finiteRow 8) j
    a9 := cell (finiteRow 9) j
    a10 := cell (finiteRow 10) j
    a11 := cell (finiteRow 11) j
    l8 := lowAt (finiteRow 8) (rightFrameAt 8).lowIn j
    l9 := lowAt (finiteRow 9) (rightFrameAt 9).lowIn j
    l10 := lowAt (finiteRow 10) (rightFrameAt 10).lowIn j
    l11 := lowAt (finiteRow 11) (rightFrameAt 11).lowIn j
    h8 := highAt (finiteRow 8) (rightFrameAt 8).highIn j
    h9 := highAt (finiteRow 9) (rightFrameAt 9).highIn j
    h10 := highAt (finiteRow 10) (rightFrameAt 10).highIn j }

/-- The actual scans and every nonterminal window coefficient of edges
8,9,10 agree with the four-row projection and fixed bulk. The omitted
Phase8 terminal is13, whereas complete Accept requires5 at that index.
This is a concrete obstruction to replacing full windows by this strip. -/
theorem finite_left_boundary_projection_has_terminal_gap :
    bounded (finiteRow 8) ∧ bounded (finiteRow 9) ∧
    bounded (finiteRow 10) ∧ bounded (finiteRow 11) ∧
    scannedFiniteColumn 7=bulkBoundaryColumn ∧
    scannedFiniteColumn 8=entryOne ∧
    scannedFiniteColumn 9=entryTwo ∧
    scannedFiniteColumn 10=entryThree ∧
    scannedFiniteColumn 11=eighteenColumn ∧
    (frameWindow (rightFrameAt 8) (finiteRow 8)).take 17=finiteRow 9 ∧
    (frameWindow (rightFrameAt 9) (finiteRow 9)).take 17=finiteRow 10 ∧
    (frameWindow (rightFrameAt 10) (finiteRow 10)).take 17=finiteRow 11 ∧
    (frameWindow (rightFrameAt 8) (finiteRow 8)).getD 17 0=13 ∧
    ¬Accept (rightFrameAt 8) (finiteRow 8) (finiteRow 9) := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · unfold bounded
    decide
  · unfold bounded
    decide
  · unfold bounded
    decide
  · unfold bounded
    decide
  · intro h
    have ht := congrArg (fun Q : List Nat => Q.getD 17 0) h.2.2.1
    change 13=5 at ht
    omega

#print axioms returning_bulk_boundary_column
#print axioms returning_first_cap_ports
#print axioms projected_entry_path
#print axioms eighteen_reachable_from_bulk
#print axioms returning_bulk_reachable_column
#print axioms bulk_step_invariant_contains_eighteen
#print axioms no_bulk_reachable_strict_rank
#print axioms arbitrary_bulk_loop_to_fifth_anchor
#print axioms returning_first_three_columns_not_eighteen
#print axioms returning_eighteen_of_five_cell_prefix
#print axioms finite_left_boundary_projection_has_terminal_gap
#print axioms returning_three_displayed_entry_columns_impossible
#print axioms returning_five_cell_entry_prefix_impossible
end NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability
