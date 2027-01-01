import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
import P196.Actual196NongrowthAdjacency.NineSeventeenFiveSmallFourthExclusion
import P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound

/-! SOURCE_ONLY_UNCOMPILED.
Attach the p=0 terminal reduction to the SAME supplied FiveColumnGrowingHistory.
Each subsequent row is selected once by an original actual predecessor factory.
All three complete maps, canonical clocks, widths and residual relations survive.
The original first-hit occurrence of the supplied Vone history is still separate.
-/
namespace P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
open P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
open P196.Actual196NongrowthAdjacency.NineSeventeenFiveSmallFourthExclusion
open P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound
open P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "pzeroSmall[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineSeventeenFiveSmallFourthExclusion
  let owner := `P196.Actual196NongrowthAdjacency.NineSeventeenFiveSmallFourthExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

def PzeroTerminalHistory
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  FiveColumnGrowingHistory t L a b c w u z d e K ∧
  w=1 ∧ u=0 ∧ z=1 ∧
  wordPrefix (columnSum e K) 5=[9,17,5,11,18] ∧
  ∃ f J g N h Q,
    PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
    PreviousColumnRow ((t-1)-1) J f g N 0 ∧ N=J ∧
    PreviousColumnRow (((t-1)-1)-1) N g h Q 0 ∧ Q=N ∧
    wordPrefix (columnSum f J) 5=[4,18,12,5,9] ∧
    wordPrefix (columnSum g N) 5=[2,9,6,2,9] ∧
    wordPrefix (columnSum h Q) 5=[1,4,13,0,9] ∧
    NoOverflow [11,18] [5,9] 1 0 ∧
    NoOverflow [5,9] [2,9] 0 0 ∧
    NoOverflow [2,9] [0,9] 1 0

theorem refine_supplied_vone_pzero_actual_terminal_history
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (history : FiveColumnGrowingHistory t L a b c w u z d e K)
    (third : columnSum e K 2=5) :
    PzeroTerminalHistory t L a b c w u z d e K := by
  have retained := history
  obtain ⟨growing,kWide,_lWide,p,q,last,r,n,pBit,qBit,lastBound,rBit,_nBit,
    word5,_reverse,_emitted,_nextReverse,terminalCases,_lastTail⟩ := history
  obtain ⟨base,uBit,zBit,order,_cZero⟩ := growing
  obtain ⟨_can,_room,_aBit,_bBit,_cBit,wBit,_word,previous,
    _width,_aZero,_bOne,_cOne,_head,_tail,_rest⟩ := base
  have thirdValue : columnSum e K 2=5+9*p :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word5
  have pZero : p=0 := by omega
  have qOne : q=1 := by
    by_cases qZero : q=0
    · have first4 := congrArg (fun xs : List Nat => xs.take 4) word5
      change wordPrefix (columnSum e K) 4=[9,17,5+9*p,1+w+9*q] at first4
      have smallWord : wordPrefix (columnSum e K) 4=[9,17,5,1+w] := by
        simpa only [pZero,qZero,Nat.mul_zero,Nat.add_zero] using first4
      exact False.elim (actual_nine_seventeen_five_small_fourth_impossible
        (t-1) K (1+w) e (by omega) (by omega) previous.1 smallWord)
    · omega
  have fourth : 1+w+9*q=10+w := by omega
  have sourceWord : wordPrefix (columnSum e K) 5=[9,17,5,10+w,last] := by
    simpa only [pZero,Nat.mul_zero,Nat.add_zero,fourth] using word5
  have sourceFour := congrArg (fun xs : List Nat => xs.take 4) sourceWord
  change wordPrefix (columnSum e K) 4=[9,17,5,10+w] at sourceFour
  obtain ⟨f,J,canF,sameF,widthF,columnsF,zeroF,_noF4⟩ :=
    actual_nongrowing_four_relation (t-1) K 9 17 5 (10+w) e
      (by omega) previous.1 sourceFour
      (fun row J ad sourceRoom image =>
        short_forward_nongrowing 9 [17,5,10+w] (by decide) (by decide)
          (pzeroSmall[nine_seventeen_five_growing_impossible] (10+w))
          row J ad sourceRoom image)
  have previousF : PreviousColumnRow (t-1) K e f J 0 :=
    ⟨canF,widthF,columnsF,zeroF⟩
  let rowF := columnSum f J
  have adF : Admissible J rowF := canonical_admissible _ _ _ canF
  have imageF := (fourThirteenOld[image_five] rowF J K e (by omega) columnsF).trans
    sourceWord
  have noF := nongrowing_prefix rowF J 5 [9,17,5,10+w,last]
    adF (by omega) zeroF imageF
  obtain ⟨sF,wordF,tailF⟩ := nongrowing_nine_seventeen_five_tail [10+w,last] _ noF
  have f0 : columnSum f J 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) wordF
  have f1 : columnSum f J 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) wordF
  have f2 : columnSum f J 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) wordF
  have wordF4 : wordPrefix (columnSum f J) 4=[4,18,12,columnSum f J 3] := by
    change [columnSum f J 0,columnSum f J 1,columnSum f J 2,columnSum f J 3]=_
    rw [f0,f1,f2]
  obtain ⟨g,N,canG,sameG,widthG,columnsG,zeroG,_noG4⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) J 4 18 12 (columnSum f J 3) f
      (by omega) canF wordF4
      (fun row N ad sourceRoom image =>
        short_forward_nongrowing 4 [18,12,columnSum f J 3] (by decide) (by decide)
          (pzeroSmall[four_eighteen_twelve_growing_impossible] (columnSum f J 3))
          row N ad sourceRoom image)
  have previousG : PreviousColumnRow ((t-1)-1) J f g N 0 :=
    ⟨canG,widthG,columnsG,zeroG⟩
  let rowG := columnSum g N
  have adG : Admissible N rowG := canonical_admissible _ _ _ canG
  have imageG := (fourThirteenOld[image_five] rowG N J f (by omega) columnsG).trans wordF
  have noG := nongrowing_prefix rowG N 5 (4::18::12::sF)
    adG (by omega) zeroG imageG
  obtain ⟨sG,wordG,tailG⟩ := nongrowing_four_eighteen_twelve_tail sF _ noG
  have firstG := congrArg (fun xs : List Nat => xs.take 3) wordG
  change wordPrefix (columnSum g N) 3=[2,9,6] at firstG
  obtain ⟨h,Q,previousH,sameH⟩ :=
    actual_two_nine_six_nongrowing_predecessor (((t-1)-1)-1) N g
      (by omega) canG firstG
  have canH := previousH.1
  let rowH := columnSum h Q
  have adH : Admissible Q rowH := canonical_admissible _ _ _ canH
  have imageH := (fourThirteenOld[image_five] rowH Q N g (by omega)
    previousH.2.2.1).trans wordG
  have noH := nongrowing_prefix rowH Q 5 (2::9::6::sG)
    adH (by omega) previousH.2.2.2 imageH
  obtain ⟨sH,wordH,tailH⟩ := nongrowing_two_nine_six_tail sG _ noH
  obtain ⟨B,D,H,nx,ny,nz,bBound,dBound,hBound,nxBit,nyBit,nzBit,
    sFWord,sGWord,sHWord,reverseB,emittedB,reverseD,emittedD,reverseH,emittedH⟩ :=
    three_nongrowing_suffixes w last wBit sF sG sH tailF tailG tailH
  have fullWordH : wordPrefix (columnSum h Q) 5=[1,4,13,0,H] := by
    rw [wordH,sHWord]
  have terminalBound : H≤10 :=
    actual_one_four_thirteen_fifth_bound ((((t-1)-1)-1)-1) Q 0 H h
      (by decide) (by omega) canH fullWordH
  have casesOne : LastCases w u z 1 last r := by
    simpa only [qOne] using terminalCases
  obtain ⟨wOne,uZero,zOne,_rOne,lastValue,bNine,dNine,hNine,_nxZero,_nyOne,_nzOne⟩ :=
    three_nongrowing_terminal_ports w u z r last B D H nx ny nz
      wBit uBit zBit rBit nxBit nyBit nzBit order bBound dBound hBound
      terminalBound casesOne reverseB emittedB reverseD emittedD reverseH emittedH
  refine ⟨retained,wOne,uZero,zOne,?_,f,J,g,N,h,Q,previousF,sameF,
    previousG,sameG,previousH,sameH,?_,?_,?_,?_,?_,?_⟩
  · simpa only [wOne,lastValue] using sourceWord
  · simpa only [sFWord,wOne,bNine] using wordF
  · simpa only [sGWord,dNine] using wordG
  · simpa only [sHWord,hNine] using wordH
  · simpa only [sFWord,wOne,bNine,lastValue] using tailF
  · simpa only [sFWord,sGWord,wOne,bNine,dNine] using tailG
  · simpa only [sGWord,sHWord,dNine,hNine] using tailH

#print axioms refine_supplied_vone_pzero_actual_terminal_history
end P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory
