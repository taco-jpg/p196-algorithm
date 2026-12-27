import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightTailPrefix4442698

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The complete original60 right boundary forces the fifth coefficient of
an original61 row beginning 2,6,9,8 to lie between four and fifteen.
The original60 Six data are u=2, lowIn=0, digit=2, v=4. The literal frame
has highIn=1, one target-left cell, and no target-right cells.
No global width, later positive fragment, or finite inverse search is used.
The original Right228 assumption supplies the actual bounded source word.
-/
namespace N76RightPhaseSixtyOnePrefix2698Fifth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Both fifth-coefficient bounds from the complete original60 edge.
The tail T may be empty, and no independent row-width premise is needed. -/
theorem right228_phase61_prefix2698_fifth_bounds
    (R : Nat → List Nat) (h : Right228 R 0) (d : Nat) (T : List Nat)
    (row61 : R 61=2::6::9::8::d::T) :
    4≤d ∧ d≤15 := by
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  have boundQ : ∀ x∈([2,2]++R 60),x≤18 := edge60.1
  have boundR : ∀ x∈R 60,x≤18 := by
    intro x hx
    exact boundQ x (by simp only [List.mem_append]; exact Or.inr hx)
  have reverseBound : exitCarry (R 60).reverse 1≤1 :=
    exit_bound (R 60).reverse 1 (by decide) (by simpa using boundR)
  have innerZero : (2+exitCarry (R 60).reverse 1)/10=0 := by omega
  have reverseFormula :
      exitCarry ([2,2]++R 60).reverse 1=
        (2+(2+exitCarry (R 60).reverse 1)/10)/10 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry]
  have reverseZero : exitCarry ([2,2]++R 60).reverse 1=0 := by
    simpa only [innerZero] using reverseFormula
  let L : Nat := if exitCarry ([2,2]++R 60) 0=0 then 0 else 1
  have whole60 : window ([2,2]++R 60) 0 1 [L] [2] []=
      [4,4,4]++R 61 := by
    have w := edge60.2.2.1
    change window ([2,2]++R 60) 0 1
      (if exitCarry ([2,2]++R 60) 0=0 then [0] else [1])
      (if exitCarry ([2,2]++R 60).reverse 1=0 then [2] else [2])
      (if exitCarry ([2,2]++R 60) 0=0 then [] else [])=
        ([4]++([4,4]++R 61))++[] at w
    by_cases hz : exitCarry ([2,2]++R 60) 0=0
    · have hL : L=0 := if_pos hz
      simp only [if_pos hz,ite_self] at w
      simpa only [hL,List.append_nil,List.cons_append,List.nil_append] using w
    · have hL : L=1 := if_neg hz
      simp only [if_neg hz,ite_self] at w
      simpa only [hL,List.append_nil,List.cons_append,List.nil_append] using w
  have literal : window ([2,2]++R 60) 0 1 [L] [2] []=
      [4,4,4,2,6,9,8,d]++T := by
    simpa only [row61,List.cons_append,List.nil_append] using whole60
  have Lbound : L≤1 := by
    by_cases hz : exitCarry ([2,2]++R 60) 0=0
    · have eq : L=0 := by simp only [L,if_pos hz]
      omega
    · have eq : L=1 := by simp only [L,if_neg hz]
      omega
  exact N76RightTailPrefix4442698.shifted_prefix4442698_next_bounds
    ([2,2]++R 60) T L d boundQ reverseZero Lbound literal

/-- The original lower-bound API is retained verbatim in type. -/
theorem right228_phase61_prefix2698_fifth_lower
    (R : Nat → List Nat) (h : Right228 R 0) (d : Nat) (T : List Nat)
    (row61 : R 61=2::6::9::8::d::T) :
    4≤d := by
  exact (right228_phase61_prefix2698_fifth_bounds R h d T row61).1

/-- The five-cell prefix 2,6,9,8,2 cannot occur at original61.
This is a local predecessor obstruction, not a fixed-width argument. -/
theorem right228_phase61_prefix26982_impossible
    (R : Nat → List Nat) (h : Right228 R 0) (T : List Nat)
    (row61 : R 61=[2,6,9,8,2]++T) :
    False := by
  have lower := right228_phase61_prefix2698_fifth_lower R h 2 T
    (by simpa only [List.cons_append,List.nil_append] using row61)
  omega

#print axioms right228_phase61_prefix2698_fifth_bounds
#print axioms right228_phase61_prefix2698_fifth_lower
#print axioms right228_phase61_prefix26982_impossible
end N76RightPhaseSixtyOnePrefix2698Fifth
