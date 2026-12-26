import P196.Actual196OneThreeOccurrence.Profile
import P196.Agent124ForwardInvariant.Agent124Forward
import P196.Agent124ForwardInvariant.A124W3Tree

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Actual196OneThreeGenericControls

open Lychrel196 DecimalDigits FoldedDecimal Actual196OneThreeOccurrence

/-!
These are the seven previously saved short-seed controls.
They retain complete coefficient words, every relative-time canonical row,
the first palindrome at relative time13, and membership of the thirteen
outer triples in the stored W3 set. Such membership is only a compatibility
test for these seeds. No equality with the orbit from196 is asserted.
Their initial widths are below28. They are controls for the method's scope,
not late canonical witnesses from the196 orbit. Strict checking is pending.
-/

def coefficientWord (n L : Nat) : List Nat :=
  (List.range L).map (fun i => columnSum (literalDigit n) L i)

def FirstHitAt (seed t : Nat) : Prop :=
  Palindrome (orbit seed t) ∧ ∀ i, i<t → ¬ Palindrome (orbit seed i)

/-- Finite statements that can be checked directly on the saved literals. -/
def ClosedTraceChecks (seed : Nat) (values widths : List Nat)
    (words : List (List Nat)) : Prop :=
  values.length=14 ∧ widths.length=14 ∧ words.length=13 ∧
  0<seed ∧ seed≠196 ∧ widths[0]!<28 ∧
  (∀ i : Fin 14, orbit seed i.val=values[i.val]!) ∧
  (∀ i : Fin 14,
    0<widths[i.val]! ∧
    0<literalDigit (values[i.val]!) (widths[i.val]! - 1) ∧
    value (literalDigit (values[i.val]!)) (widths[i.val]!) = values[i.val]!) ∧
  (∀ i : Fin 13,
    coefficientWord (values[i.val]!) (widths[i.val]!) = words[i.val]! ∧
    carry (columnSum (literalDigit (values[i.val]!)) (widths[i.val]!))
      (widths[i.val]!) = widths[i.val+1]! - widths[i.val]! ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset ((words[i.val]!).take 3)) ∧
  (∀ i : Fin (widths[12]!),
    columnSum (literalDigit (values[12]!)) (widths[12]!) i.val≤9) ∧
  Palindrome (values[13]!) ∧
  (∀ i : Fin 13, ¬ Palindrome (values[i.val]!))

/-- Complete same-seed evidence, with the exact saved rows retained. -/
def ControlEvidence (seed : Nat) (values widths : List Nat)
    (words : List (List Nat)) : Prop :=
  FirstHitAt seed 13 ∧
  (∀ i : Fin 14,
    Canonical (orbit seed i.val) (literalDigit (values[i.val]!)) (widths[i.val]!)) ∧
  (∀ i : Fin 13,
    coefficientWord (values[i.val]!) (widths[i.val]!) = words[i.val]! ∧
    carry (columnSum (literalDigit (values[i.val]!)) (widths[i.val]!))
      (widths[i.val]!) = widths[i.val+1]! - widths[i.val]! ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset ((words[i.val]!).take 3)) ∧
  (∀ i : Fin (widths[12]!),
    columnSum (literalDigit (values[12]!)) (widths[12]!) i.val≤9) ∧
  seed≠196 ∧ widths[0]!<28

/-- The finite checks give the canonical and first-hit statements. -/
theorem closed_trace_sound (seed : Nat) (values widths : List Nat)
    (words : List (List Nat)) (h : ClosedTraceChecks seed values widths words) :
    ControlEvidence seed values widths words := by
  rcases h with ⟨_hlen,_hwidths,_hwords,_hpos,hne,hshort,hvalues,hcanonical,
    hrows,hsmall,hpal,hnone⟩
  refine ⟨?_,?_,hrows,hsmall,hne,hshort⟩
  · refine ⟨?_,?_⟩
    · have he : orbit seed 13=values[13]! := hvalues ⟨13,by decide⟩
      rw [he]
      exact hpal
    · intro i hi
      have he : orbit seed i=values[i]! := hvalues ⟨i,by omega⟩
      rw [he]
      exact hnone ⟨i,hi⟩
  · intro i
    rw [hvalues i]
    exact literal_canonical (values[i.val]!) (widths[i.val]!)
      (hcanonical i).1 (hcanonical i).2.1 (hcanonical i).2.2

def values0 : List Nat := [51587900000,51588878515,103176767030,133944438331,267778887662,534567765424,959135530859,1917171062818,10099772780009,100108500579010,111083506380011,221167111760122,442234223521244,884359545953488]
def widths0 : List Nat := [11,11,12,12,12,12,12,13,14,15,15,15,15,15]
def words0 : List (List Nat) := [[5,1,5,8,7,18,7,8,5,1,5],[10,2,10,16,15,16,15,16,10,2,10],[1,3,3,8,13,13,13,13,8,3,3,1],[2,6,6,17,7,8,8,7,17,6,6,2],[4,12,13,14,15,16,16,15,14,13,12,4],[9,5,8,10,12,14,14,12,10,8,5,9],[18,10,17,1,6,10,10,6,1,17,10,18],[9,10,9,9,7,7,2,7,7,9,9,10,9],[10,0,0,9,17,14,9,9,14,17,9,0,0,10],[1,1,0,10,7,13,5,0,5,13,7,10,0,1,1],[2,2,1,0,16,6,11,0,11,6,16,0,1,2,2],[4,4,2,1,12,14,2,2,2,14,12,1,2,4,4],[8,8,4,3,5,9,5,4,5,9,5,3,4,8,8]]

private theorem checked0 :
    ClosedTraceChecks 51587900000 values0 widths0 words0 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case0; all times are relative to this explicit short seed. -/
theorem control0 :
    ControlEvidence 51587900000 values0 widths0 words0 := by
  exact closed_trace_sound 51587900000 values0 widths0 words0 checked0

def values1 : List Nat := [99790030,102799829,1031797030,1339768331,2678447662,5345896424,9592881859,19174764818,101021512009,1001236632110,1113602953111,2227195016222,4453300933444,8896690966988]
def widths1 : List Nat := [8,9,10,10,10,10,10,11,12,13,13,13,13,13]
def words1 : List (List Nat) := [[9,12,7,9,9,7,12,9],[10,2,10,16,18,16,10,2,10],[1,3,3,8,16,16,8,3,3,1],[2,6,6,17,13,13,17,6,6,2],[4,12,13,15,8,8,15,13,12,4],[9,5,8,11,17,17,11,8,5,9],[18,10,17,3,16,16,3,17,10,18],[9,10,9,11,10,14,10,11,9,10,9],[10,0,1,2,3,6,6,3,2,1,0,10],[1,1,1,3,5,9,12,9,5,3,1,1,1],[2,2,2,6,11,9,4,9,11,6,2,2,2],[4,4,4,13,2,9,10,9,2,13,4,4,4],[8,8,9,6,6,9,0,9,6,6,9,8,8]]

private theorem checked1 :
    ClosedTraceChecks 99790030 values1 widths1 words1 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case1; all times are relative to this explicit short seed. -/
theorem control1 :
    ControlEvidence 99790030 values1 widths1 words1 := by
  exact closed_trace_sound 99790030 values1 widths1 words1 checked1

def values2 : List Nat := [55934500100,56035044055,111079097120,132870067231,265630145462,530171182024,950452353059,1900805607118,10017870687209,100296478558210,113152353250211,225204706501522,450310313904044,890719626917098]
def widths2 : List Nat := [11,11,12,12,12,12,12,13,14,15,15,15,15,15]
def words2 : List (List Nat) := [[5,5,10,3,4,10,4,3,10,5,5],[10,11,0,7,9,0,9,7,0,11,10],[1,3,2,7,16,9,9,16,7,2,3,1],[2,6,4,15,13,0,0,13,15,4,6,2],[4,12,9,11,7,1,1,7,11,9,12,4],[9,5,0,3,15,2,2,15,3,0,5,9],[18,10,0,7,10,5,5,10,7,0,10,18],[9,10,1,7,8,6,10,6,8,7,1,10,9],[10,0,2,8,15,14,7,7,14,15,8,2,0,10],[1,1,2,10,14,11,12,14,12,11,14,10,2,1,1],[2,2,5,1,10,4,6,10,6,4,10,1,5,2,2],[4,4,10,3,0,9,13,0,13,9,0,3,10,4,4],[8,9,0,7,1,9,6,2,6,9,1,7,0,9,8]]

private theorem checked2 :
    ClosedTraceChecks 55934500100 values2 widths2 words2 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case2; all times are relative to this explicit short seed. -/
theorem control2 :
    ControlEvidence 55934500100 values2 widths2 words2 := by
  exact closed_trace_sound 55934500100 values2 widths2 words2 checked2

def values3 : List Nat := [559944100,561394055,1111887220,1339768331,2678447662,5345896424,9592881859,19174764818,101021512009,1001236632110,1113602953111,2227195016222,4453300933444,8896690966988]
def widths3 : List Nat := [9,9,10,10,10,10,10,11,12,13,13,13,13,13]
def words3 : List (List Nat) := [[5,5,10,13,8,13,10,5,5],[10,11,1,7,18,7,1,11,10],[1,3,3,8,16,16,8,3,3,1],[2,6,6,17,13,13,17,6,6,2],[4,12,13,15,8,8,15,13,12,4],[9,5,8,11,17,17,11,8,5,9],[18,10,17,3,16,16,3,17,10,18],[9,10,9,11,10,14,10,11,9,10,9],[10,0,1,2,3,6,6,3,2,1,0,10],[1,1,1,3,5,9,12,9,5,3,1,1,1],[2,2,2,6,11,9,4,9,11,6,2,2,2],[4,4,4,13,2,9,10,9,2,13,4,4,4],[8,8,9,6,6,9,0,9,6,6,9,8,8]]

private theorem checked3 :
    ClosedTraceChecks 559944100 values3 widths3 words3 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case3; all times are relative to this explicit short seed. -/
theorem control3 :
    ControlEvidence 559944100 values3 widths3 words3 := by
  exact closed_trace_sound 559944100 values3 widths3 words3 checked3

def values4 : List Nat := [559949000,560898955,1120797020,1328767231,2656445462,5301892024,9504873059,19008657118,100184337209,1002917818210,1131105010211,2251210021522,4502410143044,8905820285098]
def widths4 : List Nat := [9,9,10,10,10,10,10,11,12,13,13,13,13,13]
def words4 : List (List Nat) := [[5,5,9,18,8,18,9,5,5],[10,11,9,16,18,16,9,11,10],[1,3,2,7,16,16,7,2,3,1],[2,6,4,15,13,13,15,4,6,2],[4,12,9,11,8,8,11,9,12,4],[9,5,0,3,17,17,3,0,5,9],[18,10,0,7,15,15,7,0,10,18],[9,10,1,7,13,12,13,7,1,10,9],[10,0,2,8,11,7,7,11,8,2,0,10],[1,1,2,10,10,9,14,9,10,10,2,1,1],[2,2,5,1,2,0,10,0,2,1,5,2,2],[4,4,10,2,4,1,0,1,4,2,10,4,4],[8,9,0,5,8,2,0,2,8,5,0,9,8]]

private theorem checked4 :
    ClosedTraceChecks 559949000 values4 widths4 words4 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case4; all times are relative to this explicit short seed. -/
theorem control4 :
    ControlEvidence 559949000 values4 widths4 words4 := by
  exact closed_trace_sound 559949000 values4 widths4 words4 checked4

def values5 : List Nat := [559998500,565898455,1120797020,1328767231,2656445462,5301892024,9504873059,19008657118,100184337209,1002917818210,1131105010211,2251210021522,4502410143044,8905820285098]
def widths5 : List Nat := [9,9,10,10,10,10,10,11,12,13,13,13,13,13]
def words5 : List (List Nat) := [[5,5,14,17,18,17,14,5,5],[10,11,9,16,18,16,9,11,10],[1,3,2,7,16,16,7,2,3,1],[2,6,4,15,13,13,15,4,6,2],[4,12,9,11,8,8,11,9,12,4],[9,5,0,3,17,17,3,0,5,9],[18,10,0,7,15,15,7,0,10,18],[9,10,1,7,13,12,13,7,1,10,9],[10,0,2,8,11,7,7,11,8,2,0,10],[1,1,2,10,10,9,14,9,10,10,2,1,1],[2,2,5,1,2,0,10,0,2,1,5,2,2],[4,4,10,2,4,1,0,1,4,2,10,4,4],[8,9,0,5,8,2,0,2,8,5,0,9,8]]

private theorem checked5 :
    ClosedTraceChecks 559998500 values5 widths5 words5 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case5; all times are relative to this explicit short seed. -/
theorem control5 :
    ControlEvidence 559998500 values5 widths5 words5 := by
  exact closed_trace_sound 559998500 values5 widths5 words5 checked5

def values6 : List Nat := [55933400600,56533834555,112077668120,133944438331,267778887662,534567765424,959135530859,1917171062818,10099772780009,100108500579010,111083506380011,221167111760122,442234223521244,884359545953488]
def widths6 : List Nat := [11,11,12,12,12,12,12,13,14,15,15,15,15,15]
def words6 : List (List Nat) := [[5,5,15,3,3,8,3,3,15,5,5],[10,11,10,7,6,16,6,7,10,11,10],[1,3,3,8,13,13,13,13,8,3,3,1],[2,6,6,17,7,8,8,7,17,6,6,2],[4,12,13,14,15,16,16,15,14,13,12,4],[9,5,8,10,12,14,14,12,10,8,5,9],[18,10,17,1,6,10,10,6,1,17,10,18],[9,10,9,9,7,7,2,7,7,9,9,10,9],[10,0,0,9,17,14,9,9,14,17,9,0,0,10],[1,1,0,10,7,13,5,0,5,13,7,10,0,1,1],[2,2,1,0,16,6,11,0,11,6,16,0,1,2,2],[4,4,2,1,12,14,2,2,2,14,12,1,2,4,4],[8,8,4,3,5,9,5,4,5,9,5,3,4,8,8]]

private theorem checked6 :
    ClosedTraceChecks 55933400600 values6 widths6 words6 := by
  unfold ClosedTraceChecks
  decide +kernel

/-- Saved port case6; all times are relative to this explicit short seed. -/
theorem control6 :
    ControlEvidence 55933400600 values6 widths6 words6 := by
  exact closed_trace_sound 55933400600 values6 widths6 words6 checked6

/-- The seven retained two-row ports, in their original order. -/
theorem seven_source_and_image_ports :
    [(words0[0]!).take 3,(words1[0]!).take 3,(words2[0]!).take 3,(words3[0]!).take 3,(words4[0]!).take 3,(words5[0]!).take 3,(words6[0]!).take 3]=
      [[5,1,5],[9,12,7],[5,5,10],[5,5,10],[5,5,9],[5,5,14],[5,5,15]] ∧
    [(words0[1]!).take 3,(words1[1]!).take 3,(words2[1]!).take 3,(words3[1]!).take 3,(words4[1]!).take 3,(words5[1]!).take 3,(words6[1]!).take 3]=
      [[10,2,10],[10,2,10],[10,11,0],[10,11,1],[10,11,9],[10,11,9],[10,11,10]] := by
  decide +kernel

/-- The saved seeds' exact residues; six fail the necessary late divisibility. -/
theorem seven_seed_residues :
    [51587900000 % 11,99790030 % 11,55934500100 % 11,559944100 % 11,559949000 % 11,559998500 % 11,55933400600 % 11]=[10,10,6,1,6,6,0] := by
  decide +kernel

end Actual196OneThreeGenericControls

#print axioms Actual196OneThreeGenericControls.control0
#print axioms Actual196OneThreeGenericControls.control1
#print axioms Actual196OneThreeGenericControls.control2
#print axioms Actual196OneThreeGenericControls.control3
#print axioms Actual196OneThreeGenericControls.control4
#print axioms Actual196OneThreeGenericControls.control5
#print axioms Actual196OneThreeGenericControls.control6
#print axioms Actual196OneThreeGenericControls.seven_source_and_image_ports
#print axioms Actual196OneThreeGenericControls.seven_seed_residues
