import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.EighthBoundaryTrace

/-! SOURCE_ONLY_UNCOMPILED. Four more saved C0 actual-head exclusions. All36 raw paths are retained:29 empty eighth projections and7 oldest-prefix rejections by the existing actual clock2 invariant. Exact full rows, widths and physical maps are preserved. No new inverse or orbit enumeration. -/
namespace Direct196Overflow.BFourCZeroEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.EighthBoundaryTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseCZeroFourPrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def familyHead (variant : Fin 4) : List Nat :=
  if variant.val=0 then [14,2,8,9,4,11,14] else if variant.val=1 then [14,2,8,18,4,2,5] else if variant.val=2 then [18,7,5,8,13,15,17] else [18,7,5,8,13,6,10]

def recordedBlocks (variant : Fin 4) : List (List (List Nat)) :=
  if variant.val=0 then [[[1,15,5,5,17,15,11], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]]] else if variant.val=1 then [[[1,15,5,7,0,5,5], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,7,4,9,10,18,1], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,7,4,9,10,18,10], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,16,4,9,10,18,1], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,16,4,9,10,18,10], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]]] else if variant.val=2 then [[[2,5,17,17,13,6,6], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,7,8,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,7,17,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,16,8,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,16,17,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]]] else [[[2,5,17,17,13,5,3], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,8,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,8,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,17,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,17,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,8,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,8,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,17,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,17,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]]]

set_option maxHeartbeats 0 in
private theorem all_raw_paths_checked :
    ∀ variant : Fin 4,
      (fastPrefixPredecessors (familyHead variant)).all (fun a =>
        (fastPrefixPredecessors a).all (fun b =>
          (fastPrefixPredecessors b).all (fun c =>
            decide ([c,b,a,familyHead variant] ∈ recordedBlocks variant)))) = true := by
  decide +kernel

theorem cached_tree_coverage (variant : Fin 4) (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors (familyHead variant))
    (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,familyHead variant] ∈ recordedBlocks variant := by
  have checkA := (List.all_eq_true.mp (all_raw_paths_checked variant)) a ha
  have checkB := (List.all_eq_true.mp checkA) b hb
  exact of_decide_eq_true ((List.all_eq_true.mp checkB) c hc)

set_option maxHeartbeats 0 in
private theorem all_recorded_cases :
    ∀ variant : Fin 4,
      (recordedBlocks variant).all (fun hs =>
        decide (¬ (lookupC Agent124.FwdW3.fset
            (SevenColumn.Certificate.wordCode ((hs.getD 0 []).take 3))).isSome = true ∨
          propagate hs (List.range 19)=[])) = true := by
  decide +kernel

theorem recorded_case (variant : Fin 4) (a b c : List Nat)
    (member : [c,b,a,familyHead variant] ∈ recordedBlocks variant) :
    ¬ Mem Agent124.FwdW3.fset (c.take 3) ∨
      propagate [c,b,a,familyHead variant] (List.range 19)=[] := by
  change ¬ (lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (c.take 3))).isSome = true ∨
    propagate [c,b,a,familyHead variant] (List.range 19)=[]
  exact of_decide_eq_true ((List.all_eq_true.mp (all_recorded_cases variant))
    [c,b,a,familyHead variant] member)

private theorem thirteen_columns_of_head
    (variant : Fin 4) (q : Nat → Nat) (n : Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=familyHead variant) : 13≤n := by
  have bounded : variant.val<4 := variant.isLt
  have indexCases : variant.val=0 ∨ variant.val=1 ∨ variant.val=2 ∨ variant.val=3 := by omega
  rcases indexCases with h0 | h1 | h2 | h3
  · have literal : wordPrefix q 7=[14,2,8,9,4,11,14] := by
      simpa only [familyHead,h0,if_false,if_true] using head
    have v0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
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
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=5 by omega,v1,v5] at mirror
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
  · have literal : wordPrefix q 7=[14,2,8,18,4,2,5] := by
      simpa only [familyHead,h1,show ¬(1:Nat)=0 by decide,if_false,if_true] using head
    have v0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
    have v5 : q 5=2 := congrArg (fun xs : List Nat => xs.getD 5 0) literal
    have v6 : q 6=5 := congrArg (fun xs : List Nat => xs.getD 6 0) literal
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
  · have literal : wordPrefix q 7=[18,7,5,8,13,15,17] := by
      simpa only [familyHead,h2,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,if_false,if_true] using head
    have v0 : q 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=8 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
    have v5 : q 5=15 := congrArg (fun xs : List Nat => xs.getD 5 0) literal
    have v6 : q 6=17 := congrArg (fun xs : List Nat => xs.getD 6 0) literal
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
  · have literal : wordPrefix q 7=[18,7,5,8,13,6,10] := by
      simpa only [familyHead,h3,show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,if_false,if_true] using head
    have v0 : q 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) literal
    have v1 : q 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) literal
    have v2 : q 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) literal
    have v3 : q 3=8 := congrArg (fun xs : List Nat => xs.getD 3 0) literal
    have v4 : q 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) literal
    have v5 : q 5=6 := congrArg (fun xs : List Nat => xs.getD 5 0) literal
    have v6 : q 6=10 := congrArg (fun xs : List Nat => xs.getD 6 0) literal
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

theorem actual_czero_four_heads_impossible
    (variant : Fin 4) (t n : Nat) (d : Nat → Nat)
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
    reuseCZeroFourPrevious[previous_with_fast_head] t n d (familyHead variant)
      (by omega) (by omega) can head
  obtain ⟨b,nB,canB,widthB,sevenB,adB,memberB,stepB⟩ :=
    reuseCZeroFourPrevious[previous_with_fast_head] (t-1) nA a
      (wordPrefix (columnSum a nA) 7) (by omega) (by omega) canA rfl
  obtain ⟨c,nC,canC,widthC,sevenC,adC,memberC,stepC⟩ :=
    reuseCZeroFourPrevious[previous_with_fast_head] ((t-1)-1) nB b
      (wordPrefix (columnSum b nB) 7) (by omega) (by omega) canB rfl
  have coverage := cached_tree_coverage variant
    (wordPrefix (columnSum a nA) 7) (wordPrefix (columnSum b nB) 7)
    (wordPrefix (columnSum c nC) 7) memberA memberB memberC
  rcases recorded_case variant _ _ _ coverage with rejected | empty
  · have earlierMember :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (((t-1)-1)-1) nC c canC (by omega)).2
    change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3) at rejected
    exact rejected earlierMember
  · have emptyActual :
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
#print axioms recorded_case
#print axioms actual_czero_four_heads_impossible
end Direct196Overflow.BFourCZeroEighthCaps
