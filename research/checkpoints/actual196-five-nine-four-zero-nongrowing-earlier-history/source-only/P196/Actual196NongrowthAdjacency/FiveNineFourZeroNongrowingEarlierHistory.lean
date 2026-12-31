import P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
import P196.Actual196NongrowthAdjacency.OneSevenFiveNineHighFifth
import P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory

/-! Exact supplied H5940 nongrowing continuation through the surviving
101599/5791413 chain. All old actual rows, maps, carry seams and histories remain.
SOURCE_ONLY: the new exact101599 attachment and its pending imports require native checks. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FromTwoFourteenHistory (t L Y : Nat) (d : Nat → Nat) : Prop :=
  TwoFourteenElevenNineHighFifth.IncomingHistory t L Y d ∧
  ∃ e K Z,
    SameNongrowingFourStep t L d e K [2,14,11,9] [1,7,5,9] ∧
    ((Y=14 ∧ Z=17) ∨ (Y=16 ∧ Z=18)) ∧
    wordPrefix (columnSum e K) 5=[1,7,5,9,Z] ∧
    DecimalDigits.carry (columnSum e K) (K-5)=0 ∧
    OneSevenFiveNineHighFifth.GrowingHistory (t-1) K Z e ∧
    ∃ f J V,
      Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 5≤J ∧
      nextWidth (columnSum f J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f J) J=1 ∧
      OverflowTail [7,5,9] (segment (columnSum f J) 1 3) 10 1 1 ∧
      DecimalDigits.carry (columnSum f J) 4=1 ∧
      DecimalDigits.carry (columnSum f J) (J-4)=0 ∧
      ((Z=17 ∧ V=7) ∨ (Z=18 ∧ V=8)) ∧
      wordPrefix (columnSum f J) 5=[10,15,9,9,V] ∧
      TenFifteenNineNineExactHistory.EarlierHistory ((t-1)-1) J V f

def NongrowingHistory (t L K X : Nat) (d e : Nat → Nat) : Prop :=
  SameNongrowingFour t L K d e ∧
  wordPrefix (columnSum d L) 5=[5,9,4,0,X] ∧ (X=9 ∨ X=14) ∧
  ∃ Y,
    wordPrefix (columnSum e K) 5=[2,14,11,9,Y] ∧
    ((X=9 ∧ Y=14 ∧ DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
     (X=14 ∧ Y=16 ∧ DecimalDigits.carry (columnSum e K) (K-5)=1)) ∧
    FromTwoFourteenHistory (t-1) K Y e

private theorem continue_two_fourteen
    (t L Y : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,14,11,9,Y])
    (choice : Y=14 ∨ Y=16) : FromTwoFourteenHistory t L Y d := by
  have incoming :=
    TwoFourteenElevenNineHighFifth.actual_two_fourteen_eleven_nine_high_fifth_predecessor
      t L Y d hL can word choice
  refine ⟨incoming,?_⟩
  obtain ⟨_can,_word,e,K,same,pair,cut⟩ := incoming
  obtain ⟨Z,wordZ,choiceZ,tagZ⟩ :
      ∃ Z, wordPrefix (columnSum e K) 5=[1,7,5,9,Z] ∧
        (Z=17 ∨ Z=18) ∧ ((Y=14 ∧ Z=17) ∨ (Y=16 ∧ Z=18)) := by
    rcases pair with ⟨y,w⟩ | ⟨y,w⟩
    · exact ⟨17,w,Or.inl rfl,Or.inl ⟨y,rfl⟩⟩
    · exact ⟨18,w,Or.inr rfl,Or.inr ⟨y,rfl⟩⟩
  have oldFields := same
  obtain ⟨oldCan,join,_next,_map,_mode,_currentFour,_sourceFour,_raw⟩ := oldFields
  have growing := OneSevenFiveNineHighFifth.actual_one_seven_five_nine_high_fifth_growing_predecessor
    (t-1) K Z e (by omega) oldCan wordZ choiceZ
  refine ⟨e,K,Z,same,tagZ,wordZ,cut,growing,?_⟩
  obtain ⟨_oldCan,_wordZ,f,J,canF,widthF,roomF,nextF,mapF,modeF,tailF,lowF,upperF,pairF⟩ :=
    growing
  obtain ⟨V,wordV,choiceV,tagV⟩ :
      ∃ V, wordPrefix (columnSum f J) 5=[10,15,9,9,V] ∧
        (V=7 ∨ V=8) ∧ ((Z=17 ∧ V=7) ∨ (Z=18 ∧ V=8)) := by
    rcases pairF with ⟨z,w⟩ | ⟨z,w⟩
    · exact ⟨7,w,Or.inl rfl,Or.inl ⟨z,rfl⟩⟩
    · exact ⟨8,w,Or.inr rfl,Or.inr ⟨z,rfl⟩⟩
  have earlier := TenFifteenNineNineExactHistory.actual_ten_fifteen_nine_nine_exact_earlier_history
    ((t-1)-1) J V f roomF canF wordV choiceV
  exact ⟨f,J,V,canF,widthF,roomF,nextF,mapF,modeF,tailF,lowF,upperF,tagV,wordV,earlier⟩

private theorem extend_four (q : Nat → Nat)
    (word : wordPrefix q 4=[2,14,11,9]) :
    wordPrefix q 5=[2,14,11,9,q 4] := by
  have q0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have q1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have q2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have q3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=2 at q0
  change q 1=14 at q1
  change q 2=11 at q2
  change q 3=9 at q3
  change [q 0,q 1,q 2,q 3,q 4]=[2,14,11,9,q 4]
  rw [q0,q1,q2,q3]

theorem nongrowing_history_preserves_same
    (t L K X : Nat) (d e : Nat → Nat)
    (history : NongrowingHistory t L K X d e) :
    SameNongrowingFour t L K d e := by
  exact history.1

theorem same_nongrowing_fifth_earlier_history
    (t L K X : Nat) (d e : Nat → Nat) (hL : 5≤L)
    (history : SameNongrowingFour t L K d e)
    (word : wordPrefix (columnSum d L) 5=[5,9,4,0,X])
    (choice : X=9 ∨ X=14) : NongrowingHistory t L K X d e := by
  have fields := history
  obtain ⟨_can,oldCan,join,_room,_next,_map,_mode,_four⟩ := fields
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d L 4=X at fifth
  have target : columnSum d L 4=9 ∨ columnSum d L 4=14 := by
    rw [fifth]
    exact choice
  obtain ⟨_keep,source,selected⟩ :=
    same_nongrowing_fifth_selected t L K d e history target
  let Y := columnSum e K 4
  have wordY : wordPrefix (columnSum e K) 5=[2,14,11,9,Y] :=
    extend_four (columnSum e K) source
  have tags :
      (X=9 ∧ Y=14 ∧ DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
      (X=14 ∧ Y=16 ∧ DecimalDigits.carry (columnSum e K) (K-5)=1) := by
    rcases selected with ⟨x,y,carry⟩ | ⟨x,y,carry⟩
    · exact Or.inl ⟨fifth.symm.trans x,y,carry⟩
    · exact Or.inr ⟨fifth.symm.trans x,y,carry⟩
  have choiceY : Y=14 ∨ Y=16 := by
    rcases tags with ⟨_x,y,_carry⟩ | ⟨_x,y,_carry⟩
    · exact Or.inl y
    · exact Or.inr y
  have earlier := continue_two_fourteen (t-1) K Y e (by omega) oldCan wordY choiceY
  exact ⟨history,word,choice,Y,wordY,tags,earlier⟩

#print axioms nongrowing_history_preserves_same
#print axioms same_nongrowing_fifth_earlier_history
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingEarlierHistory
