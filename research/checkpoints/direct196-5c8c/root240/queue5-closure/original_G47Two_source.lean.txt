import P196.Direct196Overflow.COneAOneG47ThreeParents
import P196.Direct196Overflow.COneAOneG47LastHeadNine

/-! SOURCE_ONLY_UNCOMPILED. The complete SAME three-parent history is retained.
Only its third J-head alternative is removed by the new actual two-coordinate cap. -/
namespace Direct196Overflow.COneAOneG47TwoParents
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47ThreeParents
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def TwoJHeads : List (List Nat) :=
  [[14,2,8,18,8,18,6],[14,2,8,18,8,18,15]]

def G47TwoParentHistoryAt (t n H J : Nat) (d h j : Nat → Nat) : Prop :=
  G47ThreeParentHistoryAt t n H J d h j ∧
  wordPrefix (columnSum j J) 7 ∈ TwoJHeads

theorem actual_g47_two_parents
    (t n H J : Nat) (d h j : Nat → Nat)
    (history : G47ThreeParentHistoryAt t n H J d h j) :
    G47TwoParentHistoryAt t n H J d h j := by
  have original := history.1
  have members := history.2.1
  rcases original with
    ⟨canG,canH,canJ,nextH,nextJ,mapH,mapJ,headG,room,clock,headH,
      zeroH,exactH,oneJ,exactJ,j0,jSixCuts,jSeven,jEight,hSeven,hEight,
      gSeven,gEight,low7H,far7H,low8H,far8H,low9H,far9H,
      jLowEight,jFarSeven,jFarEight,jLowNine,jFarNine,
      gLowSeven,gLowEight,gLowNine,gFarSeven,gFarEight⟩
  have remaining : wordPrefix (columnSum j J) 7 ∈ TwoJHeads := by
    simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at members
    rcases members with keptOne | keptTwo | excluded
    · simp only [TwoJHeads,List.mem_cons,List.mem_singleton,
        List.not_mem_nil,or_false]
      exact Or.inl keptOne
    · simp only [TwoJHeads,List.mem_cons,List.mem_singleton,
        List.not_mem_nil,or_false]
      exact Or.inr keptTwo
    · exact False.elim
        (Direct196Overflow.COneAOneG47LastHeadNine.actual_last_live_eighth_ninth_impossible
          (t-2) J j canJ excluded jSeven jEight)
  exact ⟨history,remaining⟩

theorem actual_g47_paired_two_parents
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
    G47TwoParentHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9) := by
  obtain ⟨history,rEight,pSeven,pEight,cutNine,rCases⟩ :=
    Direct196Overflow.COneAOneG47ThreeParents.actual_g47_paired_three_parents
      t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ
      adR adP zeroR zeroP mapG mapR mapP cut nine
  exact ⟨actual_g47_two_parents t n H J d h j history,
    rEight,pSeven,pEight,cutNine,rCases⟩

#print axioms TwoJHeads
#print axioms G47TwoParentHistoryAt
#print axioms actual_g47_two_parents
#print axioms actual_g47_paired_two_parents
end Direct196Overflow.COneAOneG47TwoParents
