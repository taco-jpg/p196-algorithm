import Lean
import P196.Direct196Overflow.COneAOneG42PairedHistory
import P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite
import P196.Direct196Overflow.COneAOneG42FourConditionalNineCaps
import P196.Direct196Overflow.BTwoCompleteEighthCaps

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME supplied G42/H/J history retains every prior physical cut
and is reduced to three J heads. Five further actual predecessors
justify the finite eight-head restriction. Four conditional-nine
caps and one existing whole-head cap remove the other five alternatives.
No new independent G/H/J witness or exploratory inverse/pruning pass.
-/
namespace Direct196Overflow.COneAOneG42ThreeGrandparents
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42EightGrandparentsFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42ThreeParent[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG42G47EighthLower
  let space := `Direct196Overflow.COneAOneG42G47EighthLower
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG42ThreeOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def ThreeJHeads : List (List Nat) :=
  [[14,2,8,9,4,3,17],
   [14,2,8,18,4,3,17],
   [14,11,17,18,13,3,17]]

theorem actual_g42_three_grandparents
    (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    (13≤n ∧ 19≤t ∧
    wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] ∧
    carry (columnSum h H) H=0 ∧ H=n ∧
    carry (columnSum j J) J=1 ∧ J+1=H ∧
    columnSum j J 0=14 ∧ columnSum j J 6=17 ∧
    columnSum j J 7=9 ∧ columnSum h H 7=7 ∧
    carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
    carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
    carry (columnSum j J) 7=1 ∧ carry (columnSum j J) (J-7)=0 ∧
    carry (columnSum j J) 8=1 ∧ carry (columnSum j J) (J-8)=0 ∧
    ((columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
      columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
     (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
      columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1)) ∧
    carry (columnSum j J) 9=0 ∧ carry (columnSum h H) 9=1) ∧
    19≤n ∧ 31≤t ∧
    wordPrefix (columnSum j J) 7 ∈ ThreeJHeads := by
  have original := Direct196Overflow.COneAOneG42PairedHistory.actual_g42_paired_history
    t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8
  have unpacked := original
  rcases unpacked with
    ⟨room,clock,headH,zeroH,exactH,oneJ,exactJ,j0,j6,j7,remaining⟩
  have adJ := canonical_admissible _ _ _ canJ
  rcases remaining with
    ⟨h7,low7H,far7H,low8H,far8H,low7J,far7J,low8J,far8J,triples,low9J,low9H⟩
  have j8Cases : columnSum j J 8=1 ∨ columnSum j J 8=5 := by
    rcases triples with ⟨one,_,_,_⟩ | ⟨five,_,_,_⟩
    · exact Or.inl one
    · exact Or.inr five
  have adG := canonical_admissible _ _ _ canG
  have g4 : columnSum d n 4=7 :=
    congrArg (fun w : List Nat => w.getD 4 0) headG
  have g5 : columnSum d n 5=16 :=
    congrArg (fun w : List Nat => w.getD 5 0) headG
  have strongerRoom : 19≤n := by
    by_cases large : 19≤n
    · exact large
    have small : n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 := by omega
    rcases small with hn | hn | hn | hn | hn | hn
    · have symmetric := adG.2.2.2.1 4 (by omega)
      rw [show n-1-4=8 by omega,g4] at symmetric
      rcases g8 with two | eleven <;> omega
    · have symmetric := adG.2.2.2.1 5 (by omega)
      rw [show n-1-5=8 by omega,g5] at symmetric
      rcases g8 with two | eleven <;> omega
    · have symmetric := adJ.2.2.2.1 6 (by omega)
      rw [show J-1-6=7 by omega,j6,j7] at symmetric
      omega
    · have symmetric := adG.2.2.2.1 7 (by omega)
      rw [show n-1-7=8 by omega,g7] at symmetric
      rcases g8 with two | eleven <;> omega
    · have symmetric := adJ.2.2.2.1 7 (by omega)
      rw [show J-1-7=8 by omega,j7] at symmetric
      rcases j8Cases with one | five <;> omega
    · have center := adJ.2.2.2.2 8 (by omega) (by omega)
      rcases j8Cases with one | five
      · rw [one] at center
        omega
      · rw [five] at center
        omega
  obtain ⟨u,U,canU,lowerBound,upperBound⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have strongerClock : 31≤t := by omega
  have rawJ := actual_mem_prefixPredecessors (columnSum j J) J 7
    adJ (by decide) (by omega)
  have projectedJ :=
    reuseG42ThreeOriginal[prefix_congr] (nextColumns (columnSum j J) J)
      (columnSum h H) H 7 (by omega) mapJ
  rw [projectedJ,headH] at rawJ
  have invariant :=
    Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
      (t-2) J j canJ (by omega)
  have memberJ : wordPrefix (columnSum j J) 7 ∈
      filteredPredecessors [5,7,10,17,13,7,11] := by
    apply List.mem_filter.mpr
    refine ⟨fastPrefixPredecessors_mem_iff.mpr rawJ,?_⟩
    change Agent124.Forward.Mem Agent124.FwdW3.fset
      ((wordPrefix (columnSum j J) 7).take 3)
    rw [reuseG42ThreeOriginal[take_prefix] (columnSum j J) 7 3 (by decide)]
    exact invariant.2
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    reuseG42ThreeParent[previous_filtered] (t-2) J j
      (by omega) (by omega) canJ
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    reuseG42ThreeParent[previous_filtered] ((t-2)-1) A a
      (by omega) (by omega) canA
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    reuseG42ThreeParent[previous_filtered] (((t-2)-1)-1) B b
      (by omega) (by omega) canB
  obtain ⟨e,E,canE,nextE,mapE,upperE,memberE⟩ :=
    reuseG42ThreeParent[previous_filtered] ((((t-2)-1)-1)-1) C c
      (by omega) (by omega) canC
  obtain ⟨f,F,canF,nextF,mapF,upperF,memberF⟩ :=
    reuseG42ThreeParent[previous_filtered] (((((t-2)-1)-1)-1)-1) E e
      (by omega) (by omega) canE
  have eight := eight_of_five_back
    (wordPrefix (columnSum j J) 7) (wordPrefix (columnSum a A) 7)
    (wordPrefix (columnSum b B) 7) (wordPrefix (columnSum c C) 7)
    (wordPrefix (columnSum e E) 7) (wordPrefix (columnSum f F) 7)
    memberJ j6 memberA memberB memberC memberE memberF
  have three : wordPrefix (columnSum j J) 7 ∈ ThreeJHeads := by
    have alternatives := eight
    simp only [EightJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at alternatives
    simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    rcases alternatives with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl h0
    · have excluded :=
        Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine
          ⟨0,by decide⟩ (t-2) J j canJ (by exact h1)
      exact False.elim (excluded j7)
    · exact Or.inr (Or.inl h2)
    · have excluded :=
        Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine
          ⟨1,by decide⟩ (t-2) J j canJ (by exact h3)
      exact False.elim (excluded j7)
    · have excluded :=
        Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine
          ⟨2,by decide⟩ (t-2) J j canJ (by exact h4)
      exact False.elim (excluded j7)
    · exact False.elim
        (Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible
          (t-2) J j canJ h5)
    · exact Or.inr (Or.inr h6)
    · have excluded :=
        Direct196Overflow.COneAOneG42FourConditionalNineCaps.actual_four_heads_eighth_ne_nine
          ⟨3,by decide⟩ (t-2) J j canJ (by exact h7)
      exact False.elim (excluded j7)
  exact ⟨original,strongerRoom,strongerClock,three⟩

#print axioms ThreeJHeads
#print axioms actual_g42_three_grandparents
end Direct196Overflow.COneAOneG42ThreeGrandparents
