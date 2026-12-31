import P196.Direct196Overflow.COneAOneG47PairedHistory
import P196.Direct196Overflow.COneAOneG47ParentFinite
import P196.Direct196Overflow.COneAOneG47FirstLiveEighth

/-! SOURCE_ONLY_UNCOMPILED. Retains the complete SAME supplied G47/H/J state and appends three actual ancestors. No new inverse, invariant, boundary, or pruning calculation. -/
namespace Direct196Overflow.COneAOneG47ThreeParents
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47ParentFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47SelectLower[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG42G47EighthLower
  let space := `Direct196Overflow.COneAOneG42G47EighthLower
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47SelectOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def ThreeJHeads : List (List Nat) :=
  [[14,2,8,18,8,18,6],
   [14,2,8,18,8,18,15],
   [14,11,17,18,8,9,6]]

def G47ThreeParentHistoryAt (t n H J : Nat) (d h j : Nat → Nat) : Prop :=
  G47PairedHistoryAt t n H J d h j ∧
  wordPrefix (columnSum j J) 7 ∈ ThreeJHeads ∧
  wordPrefix (columnSum j J) 7 ∈ filteredPredecessors [5,7,10,17,17,17,15] ∧
  ∃ a A b B c C,
    Canonical (orbit 196 (t-3)) a A ∧
    Canonical (orbit 196 (t-4)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧
    nextWidth (columnSum a A) A=J ∧
    nextWidth (columnSum b B) B=A ∧
    nextWidth (columnSum c C) C=B ∧
    (∀ k,k<J → nextColumns (columnSum a A) A k=columnSum j J k) ∧
    (∀ k,k<A → nextColumns (columnSum b B) B k=columnSum a A k) ∧
    (∀ k,k<B → nextColumns (columnSum c C) C k=columnSum b B k) ∧
    J≤A+1 ∧ A≤B+1 ∧ B≤C+1 ∧
    wordPrefix (columnSum a A) 7 ∈ filteredPredecessors (wordPrefix (columnSum j J) 7) ∧
    wordPrefix (columnSum b B) 7 ∈ filteredPredecessors (wordPrefix (columnSum a A) 7) ∧
    wordPrefix (columnSum c C) 7 ∈ filteredPredecessors (wordPrefix (columnSum b B) 7)

theorem actual_g47_three_parents
    (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47PairedHistoryAt t n H J d h j) :
    G47ThreeParentHistoryAt t n H J d h j := by
  have retained := history
  rcases retained with
    ⟨canG,canH,canJ,nextH,nextJ,mapH,mapJ,headG,room,clock,headH,
      zeroH,exactH,oneJ,exactJ,j0,jSixCuts,jSeven,jEight,hSeven,hEight,
      gSeven,gEight,low7H,far7H,low8H,far8H,low9H,far9H,
      jLowEight,jFarSeven,jFarEight,jLowNine,jFarNine,
      gLowSeven,gLowEight,gLowNine,gFarSeven,gFarEight⟩
  have adJ := canonical_admissible _ _ _ canJ
  have rawJ := actual_mem_prefixPredecessors (columnSum j J) J 7
    adJ (by decide) (by omega)
  have projectedJ := reuseG47SelectOriginal[prefix_congr]
    (nextColumns (columnSum j J) J) (columnSum h H) H 7 (by omega) mapJ
  rw [projectedJ,headH] at rawJ
  have invariant :=
    Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
      (t-2) J j canJ (by omega)
  have memberJ : wordPrefix (columnSum j J) 7 ∈
      filteredPredecessors [5,7,10,17,17,17,15] := by
    apply List.mem_filter.mpr
    refine ⟨fastPrefixPredecessors_mem_iff.mpr rawJ,?_⟩
    change Agent124.Forward.Mem Agent124.FwdW3.fset
      ((wordPrefix (columnSum j J) 7).take 3)
    rw [reuseG47SelectOriginal[take_prefix] (columnSum j J) 7 3 (by decide)]
    exact invariant.2
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    reuseG47SelectLower[previous_filtered] (t-2) J j (by omega) (by omega) canJ
  rw [show t-2-1=t-3 by omega] at canA
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    reuseG47SelectLower[previous_filtered] (t-3) A a (by omega) (by omega) canA
  rw [show t-3-1=t-4 by omega] at canB
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    reuseG47SelectLower[previous_filtered] (t-4) B b (by omega) (by omega) canB
  rw [show t-4-1=t-5 by omega] at canC
  have linkA : wordPrefix (columnSum a A) 7 ∈
      filteredPredecessors (wordPrefix (columnSum j J) 7) := memberA
  have linkB : wordPrefix (columnSum b B) 7 ∈
      filteredPredecessors (wordPrefix (columnSum a A) 7) := memberB
  have linkC : wordPrefix (columnSum c C) 7 ∈
      filteredPredecessors (wordPrefix (columnSum b B) 7) := memberC
  have four := four_of_three_back (wordPrefix (columnSum j J) 7)
    (wordPrefix (columnSum a A) 7) (wordPrefix (columnSum b B) 7)
    (wordPrefix (columnSum c C) 7) memberJ linkA linkB linkC
  have remaining : wordPrefix (columnSum j J) 7 ∈ ThreeJHeads := by
    simp only [FourParentHeads,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at four
    rcases four with bad | keptOne | keptTwo | keptThree
    · exact False.elim
        ((Direct196Overflow.COneAOneG47FirstLiveEighth.actual_first_live_eighth_ne_one
          (t-2) J j canJ bad) jSeven)
    · simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
      exact Or.inl keptOne
    · simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
      exact Or.inr (Or.inl keptTwo)
    · simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
      exact Or.inr (Or.inr keptThree)
  exact ⟨history,remaining,memberJ,a,A,b,B,c,C,canA,canB,canC,
    nextA,nextB,nextC,mapA,mapB,mapC,upperA,upperB,upperC,linkA,linkB,linkC⟩

theorem actual_g47_paired_three_parents
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    G47ThreeParentHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9) := by
  obtain ⟨history,rEight,pSeven,pEight,cutNine,rCases⟩ :=
    Direct196Overflow.COneAOneG47PairedHistory.actual_g47_paired_successor
      t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ
      adR adP zeroR zeroP mapG mapR mapP cut nine
  exact ⟨actual_g47_three_parents t n H J d h j history,
    rEight,pSeven,pEight,cutNine,rCases⟩

#print axioms ThreeJHeads
#print axioms G47ThreeParentHistoryAt
#print axioms actual_g47_three_parents
#print axioms actual_g47_paired_three_parents
end Direct196Overflow.COneAOneG47ThreeParents
