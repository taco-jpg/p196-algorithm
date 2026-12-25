import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl
import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven

/-!
SOURCE_ONLY_NATIVE_PENDING.
Fixed width48 consequences of the uniform minimum-gap obstructions.
The public state definitions are retained unchanged for API compatibility.
The finite carry certificates are imported through the uniform core.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFixedTargetFourthAncestor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

structure StackState where
  previous : Nat
  qLow : Nat
  qHigh : Nat
  aLow : Nat
  aHigh : Nat
  bLow : Nat
  bHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq, Repr

def actualStack (q a b p : Nat → Nat) (i : Nat) : StackState :=
  ⟨q (i-1), carry q i, carry q (47-i), carry a i, carry a (48-i),
    carry b i, carry b (48-i), carry p i, carry p (48-i)⟩

def rowA (s : StackState) (x : Nat) : Nat :=
  (x+s.qLow)%10+(s.previous+s.qHigh)%10

def rowB (s : StackState) (x an : Nat) : Nat :=
  (rowA s x+s.aLow)%10+(rowA s x+an)%10

def rowP (s : StackState) (x an bn : Nat) : Nat :=
  (rowB s x an+s.bLow)%10+(rowB s x an+bn)%10

def nextStack (s : StackState) (x qn an bn pn : Nat) : StackState :=
  ⟨x, (x+s.qLow)/10, qn, (rowA s x+s.aLow)/10, an,
    (rowB s x an+s.bLow)/10, bn, (rowP s x an bn+s.pLow)/10, pn⟩

def ValidCell (out : Nat) (s : StackState) (x qn an bn pn : Nat) : Prop :=
  s.qHigh = (x+qn)/10 ∧
  s.aHigh = (rowA s x+an)/10 ∧
  s.bHigh = (rowB s x an+bn)/10 ∧
  s.pHigh = (rowP s x an bn+pn)/10 ∧
  (rowP s x an bn+s.pLow)%10+(rowP s x an bn+pn)%10 = out

instance validCellDecidable (out : Nat) (s : StackState) (x qn an bn pn : Nat) :
    Decidable (ValidCell out s x qn an bn pn) := by
  unfold ValidCell
  infer_instance

private theorem fixed_target_shape
    (p : Nat → Nat)
    (hTarget : ∀ i, i < 48 → nextColumns p 48 i = sharedRow 0 i) :
    (nextColumns p 48 0 = 9 ∧
      nextColumns p 48 1 = 9 ∧ nextColumns p 48 2 = 10) ∧
    (∀ i, 3 ≤ i → i < 17 → nextColumns p 48 i = 9) ∧
    (nextColumns p 48 17 = 4 ∧
      nextColumns p 48 18 = 8 ∧
      nextColumns p 48 19 = 7 ∧
      nextColumns p 48 20 = 5 ∧
      nextColumns p 48 21 = 9 ∧
      nextColumns p 48 22 = 13 ∧
      nextColumns p 48 23 = 11) := by
  have hRefHead : sharedRow 0 0 = 9 ∧
      sharedRow 0 1 = 9 ∧ sharedRow 0 2 = 10 := by decide
  have hRefNines : (List.range 17).all
      (fun i => decide (3 ≤ i → sharedRow 0 i = 9)) = true := by decide
  have hRefTail : sharedRow 0 17 = 4 ∧
      sharedRow 0 18 = 8 ∧ sharedRow 0 19 = 7 ∧
      sharedRow 0 20 = 5 ∧ sharedRow 0 21 = 9 ∧
      sharedRow 0 22 = 13 ∧ sharedRow 0 23 = 11 := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(hTarget 0 (by decide)).trans hRefHead.1,
      (hTarget 1 (by decide)).trans hRefHead.2.1,
      (hTarget 2 (by decide)).trans hRefHead.2.2⟩
  · intro i hi0 hi
    have href : sharedRow 0 i = 9 :=
      (of_decide_eq_true
        ((List.all_eq_true.mp hRefNines) i (List.mem_range.mpr hi))) hi0
    exact (hTarget i (by omega)).trans href
  · exact ⟨(hTarget 17 (by decide)).trans hRefTail.1,
      (hTarget 18 (by decide)).trans hRefTail.2.1,
      (hTarget 19 (by decide)).trans hRefTail.2.2.1,
      (hTarget 20 (by decide)).trans hRefTail.2.2.2.1,
      (hTarget 21 (by decide)).trans hRefTail.2.2.2.2.1,
      (hTarget 22 (by decide)).trans hRefTail.2.2.2.2.2.1,
      (hTarget 23 (by decide)).trans hRefTail.2.2.2.2.2.2⟩

theorem growing_then_three_nongrowth_fixed_target_impossible
    (q a b p : Nat → Nat)
    (hq : Admissible 47 q) (ha : Admissible 48 a)
    (hb : Admissible 48 b) (hp : Admissible 48 p)
    (hqG : carry q 47 = 1)
    (haNG : carry a 48 = 0) (hbNG : carry b 48 = 0) (hpNG : carry p 48 = 0)
    (hqa : ∀ i, i < 48 → nextColumns q 47 i = a i)
    (hab : ∀ i, i < 48 → nextColumns a 48 i = b i)
    (hbp : ∀ i, i < 48 → nextColumns b 48 i = p i)
    (hpNine : p 1 = 9)
    (hTarget : ∀ i, i < 48 → nextColumns p 48 i = sharedRow 0 i) : False := by
  obtain ⟨hhead, hNines, hTail⟩ := fixed_target_shape p hTarget
  exact P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible
    q a b p 47 17 hq ha hb hp (by decide) (by decide)
    hqG haNG hbNG hpNG hqa hab hbp hpNine hhead hNines hTail

theorem nine_branch_fixed_target_has_no_four_predecessors
    (q a b p : Nat → Nat) (Q A B : Nat)
    (hq : Admissible Q q) (ha : Admissible A a)
    (hb : Admissible B b) (hp : Admissible 48 p)
    (hwQA : nextWidth q Q = A)
    (hwAB : nextWidth a A = B)
    (hwBP : nextWidth b B = 48)
    (hqa : ∀ i, i < A → nextColumns q Q i = a i)
    (hab : ∀ i, i < B → nextColumns a A i = b i)
    (hbp : ∀ i, i < 48 → nextColumns b B i = p i)
    (hpNG : carry p 48 = 0) (hpNine : p 1 = 9)
    (hTarget : ∀ i, i < 48 → nextColumns p 48 i = sharedRow 0 i) : False := by
  obtain ⟨hhead, hNines, hTail⟩ := fixed_target_shape p hTarget
  exact P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors
    q a b p Q A B 48 17 hq ha hb hp hwQA hwAB hwBP hqa hab hbp
    (by decide) (by decide) hpNG hpNine hhead hNines hTail


#print axioms growing_then_three_nongrowth_fixed_target_impossible
#print axioms nine_branch_fixed_target_has_no_four_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFixedTargetFourthAncestor
