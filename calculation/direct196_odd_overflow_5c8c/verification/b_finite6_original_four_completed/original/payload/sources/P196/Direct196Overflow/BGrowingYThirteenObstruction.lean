import P196.Direct196Overflow.BEleventhGrowthRelation

/-!
SOURCE_ONLY_UNCOMPILED.
If guarded-Y is growing, the preceding sources fix the first eleven
growth bits to00011101000. Whatever the next two predecessor growth bits,
the SAME first five D columns11,11,0,0,0 cannot occur.
No prefix guard, centre, gap, later column or additional clock is used.
The separate original-history consumer supplies the SAME thirteen rows.
-/
namespace Direct196Overflow.BGrowingYThirteenObstruction
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BEleventhGrowthRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def thirteenInitial (p q : Nat) : List State :=
  eleventhInitial 1 1 0 0 ++ [initial p,initial q]

def firstFive (p q : Nat) : List (List State) :=
  advance 0 (advance 0 (advance 0
    (advance 11 (advance 11 [thirteenInitial p q]))))

/-- These are all four possibilities for the next two older carry bits. -/
theorem finite_thirteen_growing_y_prefix_empty :
    firstFive 0 0=[] ∧ firstFive 0 1=[] ∧
    firstFive 1 0=[] ∧ firstFive 1 1=[] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide

private theorem five_prefix_member
    (p q : Nat) (a b c d e : List Nat × List State)
    (h0 : a∈productStep (thirteenInitial p q) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0)
    (h4 : e∈productStep d.2 0) :
    e.2∈firstFive p q := by
  have ha : a.2∈advance 11 [thirteenInitial p q] := by
    apply List.mem_flatMap.mpr
    refine ⟨thirteenInitial p q,by simp,?_⟩
    exact List.mem_map.mpr ⟨a,h0,rfl⟩
  have hb : b.2∈advance 11 (advance 11 [thirteenInitial p q]) := by
    apply List.mem_flatMap.mpr
    refine ⟨a.2,ha,?_⟩
    exact List.mem_map.mpr ⟨b,h1,rfl⟩
  have hc : c.2∈advance 0 (advance 11 (advance 11 [thirteenInitial p q])) := by
    apply List.mem_flatMap.mpr
    refine ⟨b.2,hb,?_⟩
    exact List.mem_map.mpr ⟨c,h2,rfl⟩
  have hd : d.2∈advance 0 (advance 0
      (advance 11 (advance 11 [thirteenInitial p q]))) := by
    apply List.mem_flatMap.mpr
    refine ⟨c.2,hc,?_⟩
    exact List.mem_map.mpr ⟨d,h3,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨d.2,hd,?_⟩
  exact List.mem_map.mpr ⟨e,h4,rfl⟩

/-- Growing Y cannot have these thirteen SAME predecessors and five
complete successive output columns, regardless of the two oldest carries. -/
theorem growing_y_thirteen_five_columns_impossible
    (p q : Nat) (hp : p≤1) (hq : q≤1)
    (a b c d e : List Nat × List State)
    (h0 : a∈productStep (thirteenInitial p q) 11)
    (h1 : b∈productStep a.2 11)
    (h2 : c∈productStep b.2 0)
    (h3 : d∈productStep c.2 0)
    (h4 : e∈productStep d.2 0) : False := by
  have member := five_prefix_member p q a b c d e h0 h1 h2 h3 h4
  have bp : p=0 ∨ p=1 := by omega
  have bq : q=0 ∨ q=1 := by omega
  have empty : firstFive p q=[] := by
    rcases bp with rfl | rfl <;> rcases bq with rfl | rfl
    · exact finite_thirteen_growing_y_prefix_empty.1
    · exact finite_thirteen_growing_y_prefix_empty.2.1
    · exact finite_thirteen_growing_y_prefix_empty.2.2.1
    · exact finite_thirteen_growing_y_prefix_empty.2.2.2
  rw [empty] at member
  simp at member

#print axioms finite_thirteen_growing_y_prefix_empty
#print axioms growing_y_thirteen_five_columns_impossible
end Direct196Overflow.BGrowingYThirteenObstruction
