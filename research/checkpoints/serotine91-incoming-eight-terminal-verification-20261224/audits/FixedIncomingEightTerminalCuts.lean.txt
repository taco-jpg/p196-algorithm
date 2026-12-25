import P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (ps : List (List Nat)) (hne : ps ≠ [])
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      [columnSum (d i) (W i) 0,columnSum (d i) (W i) 1,columnSum (d i) (W i) 2,columnSum (d i) (W i) 3,columnSum (d i) (W i) 4,columnSum (d i) (W i) 5] = ps[i]!) :
    [columnSum (d (ps.length-1)) (W (ps.length-1)) 0,columnSum (d (ps.length-1)) (W (ps.length-1)) 1,columnSum (d (ps.length-1)) (W (ps.length-1)) 2,columnSum (d (ps.length-1)) (W (ps.length-1)) 3,columnSum (d (ps.length-1)) (W (ps.length-1)) 4,columnSum (d (ps.length-1)) (W (ps.length-1)) 5,columnSum (d (ps.length-1)) (W (ps.length-1)) 6,columnSum (d (ps.length-1)) (W (ps.length-1)) 7] ∈ P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.liftedEight ps :=
  P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.numeric_terminal_membership8 n t ps hne d W hc hw hp

example :
    P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.terminalCases.all P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.checkCase = true :=
  P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.checked_terminal_cases

example
    (n t : Nat) (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ ([([[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,6,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13]),([[10,11,8,5,15,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13])] : List (List (List Nat) × List Nat)))
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      [columnSum (d i) (W i) 0,columnSum (d i) (W i) 1,columnSum (d i) (W i) 2,columnSum (d i) (W i) 3,columnSum (d i) (W i) 4,columnSum (d i) (W i) 5] = ps[i]!) :
    columnSum (d (ps.length-1)) (W (ps.length-1)) 6 ∈ allowed :=
  P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.numeric_tightened_terminal_sum n t ps allowed hcase d W hc hw hp

#print axioms P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.numeric_terminal_membership8
#print axioms P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.checked_terminal_cases
#print axioms P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts.numeric_tightened_terminal_sum
