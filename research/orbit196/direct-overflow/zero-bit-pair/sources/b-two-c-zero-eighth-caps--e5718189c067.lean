import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.EighthBoundaryTrace

/-! SOURCE_ONLY_UNCOMPILED. Two new C0 heads from the saved18623 cache. Each has complete raw1/1/2 predecessor coverage, with zero blocked alternatives. All four chronological physical traces have empty eighth-state projection. SAME actual rows, widths and maps are retained; no invariant filter or inverse regeneration. -/
namespace Direct196Overflow.BTwoCZeroEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseCZeroPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def familyHead (variant : Fin 2) : List Nat :=
  if variant.val=0 then [14,11,17,18,13,11,14] else [14,11,17,18,4,11,1]

def recordedBlocks (variant : Fin 2) : List (List (List Nat)) :=
  if variant.val=0 then [[[12,18,18,18,8,13,9], [3,12,18,18,17,12,3], [7,5,18,18,16,5,7], [14,11,17,18,13,11,14]], [[12,18,18,18,17,13,9], [3,12,18,18,17,12,3], [7,5,18,18,16,5,7], [14,11,17,18,13,11,14]]] else [[[12,18,18,18,6,10,9], [3,12,18,18,15,7,0], [7,5,18,18,11,15,0], [14,11,17,18,4,11,1]], [[12,18,18,18,15,10,9], [3,12,18,18,15,7,0], [7,5,18,18,11,15,0], [14,11,17,18,4,11,1]]]

set_option maxHeartbeats 0 in
private theorem all_raw_paths_checked :
    ∀ variant : Fin 2,
      (fastPrefixPredecessors (familyHead variant)).all (fun a =>
        (fastPrefixPredecessors a).all (fun b =>
          (fastPrefixPredecessors b).all (fun c =>
            decide ([c,b,a,familyHead variant] ∈ recordedBlocks variant)))) = true := by
  decide +kernel

theorem cached_tree_coverage (variant : Fin 2) (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors (familyHead variant))
    (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,familyHead variant] ∈ recordedBlocks variant := by
  have checkA := (List.all_eq_true.mp (all_raw_paths_checked variant)) a ha
  have checkB := (List.all_eq_true.mp checkA) b hb
  exact of_decide_eq_true ((List.all_eq_true.mp checkB) c hc)

set_option maxHeartbeats 0 in
private theorem all_recorded_empty :
    ∀ variant : Fin 2,
      (recordedBlocks variant).all (fun hs => decide (propagate hs (List.range 19)=[])) = true := by
  decide +kernel

theorem recorded_empty (variant : Fin 2) (a b c : List Nat)
    (member : [c,b,a,familyHead variant] ∈ recordedBlocks variant) :
    propagate [c,b,a,familyHead variant] (List.range 19)=[] := by
  exact of_decide_eq_true ((List.all_eq_true.mp (all_recorded_empty variant))
    [c,b,a,familyHead variant] member)

private theorem thirteen_columns_of_head
    (variant : Fin 2) (q : Nat → Nat) (n : Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=familyHead variant) : 13≤n := by
  by_cases first : variant.val=0
  · have literal : wordPrefix q 7=[14,11,17,18,13,11,14] := by
      simpa only [familyHead,first,if_true] using head
    have v0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=17 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
    have v5 : q 5=11 := congrArg (fun xs : List Nat => xs.getD 5 0) literal
    have v6 : q 6=14 := congrArg (fun xs : List Nat => xs.getD 6 0) literal
    have widths : 13≤n ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
    rcases widths with large | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12
    · exact large
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=2 by omega,v0,v2] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=3 by omega,v0,v3] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=4 by omega,v0,v4] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=5 by omega,v0,v5] at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=4 by omega,v2,v4] at mirror
      omega
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=6 by omega,v1,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=6 by omega,v2,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=6 by omega,v3,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 4 (by omega)
      rw [show n-1-4=6 by omega,v4,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 5 (by omega)
      rw [show n-1-5=6 by omega,v5,v6] at mirror
      omega
  · have literal : wordPrefix q 7=[14,11,17,18,4,11,1] := by
      simpa only [familyHead,first,if_false] using head
    have v0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=17 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
    have v5 : q 5=11 := congrArg (fun xs : List Nat => xs.getD 5 0) literal
    have v6 : q 6=1 := congrArg (fun xs : List Nat => xs.getD 6 0) literal
    have widths : 13≤n ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
    rcases widths with large | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12
    · exact large
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=2 by omega,v0,v2] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=3 by omega,v0,v3] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=4 by omega,v0,v4] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=5 by omega,v0,v5] at mirror
      omega
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=6 by omega,v0,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=6 by omega,v1,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=6 by omega,v2,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=6 by omega,v3,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 4 (by omega)
      rw [show n-1-4=6 by omega,v4,v6] at mirror
      omega
    · have mirror := ad.2.2.2.1 5 (by omega)
      rw [show n-1-5=6 by omega,v5,v6] at mirror
      omega

/-- Both specified heads are absent, with no extra clock or width hypothesis. -/
theorem actual_czero_two_heads_impossible
    (variant : Fin 2) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=familyHead variant) : False := by
  obtain ⟨e,W,canE,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have adD := canonical_admissible _ _ _ can
  have room : 13≤n :=
    thirteen_columns_of_head variant (columnSum d n) n (by omega) adD head
  have clock : 19≤t := by omega
  obtain ⟨a,nA,canA,widthA,sevenA,adA,memberA,stepA⟩ :=
    reuseCZeroPrevious[previous_with_fast_head] t n d (familyHead variant)
      (by omega) (by omega) can head
  obtain ⟨b,nB,canB,widthB,sevenB,adB,memberB,stepB⟩ :=
    reuseCZeroPrevious[previous_with_fast_head] (t-1) nA a
      (wordPrefix (columnSum a nA) 7) (by omega) (by omega) canA rfl
  obtain ⟨c,nC,canC,widthC,sevenC,adC,memberC,stepC⟩ :=
    reuseCZeroPrevious[previous_with_fast_head] ((t-1)-1) nB b
      (wordPrefix (columnSum b nB) 7) (by omega) (by omega) canB rfl
  have coverage := cached_tree_coverage variant
    (wordPrefix (columnSum a nA) 7) (wordPrefix (columnSum b nB) 7)
    (wordPrefix (columnSum c nC) 7) memberA memberB memberC
  have empty := recorded_empty variant _ _ _ coverage
  have emptyActual :
      propagate [wordPrefix (columnSum c nC) 7,wordPrefix (columnSum b nB) 7,
        wordPrefix (columnSum a nA) 7,wordPrefix (columnSum d n) 7]
        (List.range 19)=[] := by
    rw [head]
    exact empty
  exact three_step_empty_impossible nC nB nA n
    (columnSum c nC) (columnSum b nB) (columnSum a nA) (columnSum d n)
    (by omega) adC stepC.1 stepC.2
    (by omega) adB stepB.1 stepB.2
    (by omega) adA stepA.1 stepA.2
    (adD.2.2.1 7 (by omega)) emptyActual

#print axioms familyHead
#print axioms recordedBlocks
#print axioms cached_tree_coverage
#print axioms recorded_empty
#print axioms actual_czero_two_heads_impossible
end Direct196Overflow.BTwoCZeroEighthCaps
