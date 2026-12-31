import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
import P196.Actual196BandP1TerminalHistories

/-! SOURCE_ONLY_UNCOMPILED.
SAME actual C01 three-NG/one-G history, with all original maps and relations.
The final reflection bound is a consequence, not a new caller premise. -/
namespace P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
open P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01HistoryLegacy[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let declaration := `Actual196BandP1TerminalHistories ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem image_six
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
     columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

private theorem step_six_no
    (t W K : Nat) (d e : Nat → Nat) (p : List Nat)
    (room : 6≤W) (sourceRoom : 6≤K)
    (step : PreviousColumnRow t W d e K 0)
    (word : wordPrefix (columnSum d W) 6=p) :
    NoOverflow p (wordPrefix (columnSum e K) 6) 0 0 := by
  obtain ⟨ce,_width,columns,mode⟩ := step
  exact nongrowing_prefix (columnSum e K) K 6 p
    (canonical_admissible _ _ _ ce) sourceRoom mode
    ((image_six (columnSum e K) K W d room columns).trans word)

private theorem five_two_previous_six
    (t W x y : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,2,17,18,x,y]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [5,2,17,18,x,y] (wordPrefix (columnSum e K) 6) 0 0 := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[5,2,17,18] at four
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    (columnSum e K) K W d (by omega) columns).trans four
  have mode := c01HistoryLegacy[five_two_forward_nongrowing]
    17 18 (columnSum e K) K ad (by omega) image
  have sameWidth : K=W := by simpa [nextWidth,mode] using width
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    step_six_no t W K d e _ (by omega) sourceRoom step word⟩

private theorem two_eleven_previous_six
    (t W x y : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,11,8,9,x,y]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [2,11,8,9,x,y] (wordPrefix (columnSum e K) 6) 0 0 := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[2,11,8,9] at four
  obtain ⟨e,K,ce,sameWidth,width,columns,mode,_noFour⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      t W 8 9 d (by omega) can four
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    step_six_no t W K d e _ (by omega) (by omega) step word⟩

private theorem one_five_fourteen_previous
    (t W v : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,14,v]) :
    ∃ e K, PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
      columnSum e K 0=10 := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at head
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can head
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    (columnSum e K) K W d (by omega) columns).trans word
  have sourceHead := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 14 v (by decide) (by decide) (columnSum e K) K
    (canonical_admissible _ _ _ ce) (by omega) mode image).1
  change columnSum e K 0=10 at sourceHead
  exact ⟨e,K,⟨ce,width,columns,mode⟩,sourceWidth,sourceHead⟩

private theorem step_growing_5_tail
    (t W K v z : Nat) (d e : Nat → Nat)
    (room : 5≤W) (sourceRoom : 5≤K)
    (step : PreviousColumnRow t W d e K 1) (head : columnSum e K 0=10)
    (word : wordPrefix (columnSum d W) 5=[1,5,14,v,z]) :
    OverflowTail [5,14,v,z] (segment (columnSum e K) 1 4) 10 1 1 := by
  obtain ⟨ce,_width,columns,mode⟩ := step
  have ad := canonical_admissible _ _ _ ce
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=[1,5,14,v,z] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,nextColumns (columnSum e K) K 4]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),columns 3 (by omega),columns 4 (by omega)]
    exact word
  have tail := actual_overflowTail (columnSum e K) K 1 4 ad
    (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 4)
    (segment (columnSum e K) 1 4) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 4=[5,14,v,z] at rest
  rw [rest,head] at tail
  exact tail

private theorem step_growing_6_tail
    (t W K v z r : Nat) (d e : Nat → Nat)
    (room : 6≤W) (sourceRoom : 6≤K)
    (step : PreviousColumnRow t W d e K 1) (head : columnSum e K 0=10)
    (word : wordPrefix (columnSum d W) 6=[1,5,14,v,z,r]) :
    OverflowTail [5,14,v,z,r] (segment (columnSum e K) 1 5) 10 1 1 := by
  obtain ⟨ce,_width,columns,mode⟩ := step
  have ad := canonical_admissible _ _ _ ce
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,14,v,z,r] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  have tail := actual_overflowTail (columnSum e K) K 1 5 ad
    (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 5=[5,14,v,z,r] at rest
  rw [rest,head] at tail
  exact tail

private theorem actual_four_small_fifth_dead
    (t W V : Nat) (d : Nat → Nat) (room : 7≤W) (small : V≤2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,14,4,V]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,5,14,4] at four
  obtain ⟨e,K,step,width,head⟩ :=
    one_five_fourteen_previous t W 4 d room can four
  exact growing_four_small_fifth_dead V _ small
    (step_growing_5_tail t W K 4 V d e (by omega) (by omega) step head word)

private theorem actual_nine_one_fifteen_dead
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,14,9,1,15]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,5,14,9] at four
  obtain ⟨e,K,step,width,head⟩ :=
    one_five_fourteen_previous t W 9 d room can four
  exact growing_nine_one_fifteen_dead _
    (step_growing_6_tail t W K 9 1 15 d e (by omega) (by omega) step head word)

private theorem actual_nine_zero_sixth_selection
    (t W n : Nat) (d : Nat → Nat) (room : 7≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,14,9,0,10+n]) :
    n=0 ∧ ∃ e K, PreviousColumnRow t W d e K 1 ∧ K+1=W ∧
      wordPrefix (columnSum e K) 6=[10,4,9,9,10,18] ∧
      OverflowTail [5,14,9,0,10] (segment (columnSum e K) 1 5) 10 1 1 := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,5,14,9] at four
  obtain ⟨e,K,step,width,head⟩ :=
    one_five_fourteen_previous t W 9 d room can four
  have tail := step_growing_6_tail t W K 9 0 (10+n) d e
    (by omega) (by omega) step head word
  obtain ⟨nZero,source⟩ := growing_nine_zero_sixth_selection n _ hn tail
  have whole : wordPrefix (columnSum e K) 6=[10,4,9,9,10,18] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 5=[10,4,9,9,10,18]
    rw [head,source]
  rw [nZero] at tail
  exact ⟨nZero,e,K,step,width,whole,tail⟩

private theorem actual_middle_bad
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,11,8,9,4,11]) : False := by
  obtain ⟨c,C,step,sameWidth,no⟩ :=
    two_eleven_previous_six t W 4 11 d room can word
  rcases second_middle_nongrowing_sources _ no with low | nine
  · have five := congrArg (fun xs : List Nat => xs.take 5) low
    change wordPrefix (columnSum c C) 5=[1,5,14,4,2] at five
    exact actual_four_small_fifth_dead (t-1) C 2 c (by omega) (by decide) step.1 five
  · exact actual_nine_one_fifteen_dead (t-1) C c (by omega) step.1 nine

private theorem actual_middle_good
    (t W n : Nat) (d : Nat → Nat) (room : 7≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,11,8,9,2,1+n]) :
    n=0 ∧ ∃ c C f F,
      PreviousColumnRow t W d c C 0 ∧ C=W ∧
      wordPrefix (columnSum c C) 6=[1,5,14,9,0,10] ∧
      NoOverflow [2,11,8,9,2,1] (wordPrefix (columnSum c C) 6) 0 0 ∧
      PreviousColumnRow (t-1) C c f F 1 ∧ F+1=C ∧
      wordPrefix (columnSum f F) 6=[10,4,9,9,10,18] ∧
      OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1 := by
  obtain ⟨c,C,stepC,widthC,noC⟩ :=
    two_eleven_previous_six t W 2 (1+n) d room can word
  rcases first_middle_nongrowing_sources n _ hn noC with low | nine
  · have five := congrArg (fun xs : List Nat => xs.take 5) low
    change wordPrefix (columnSum c C) 5=[1,5,14,4,1] at five
    exact False.elim
      (actual_four_small_fifth_dead (t-1) C 1 c (by omega) (by decide) stepC.1 five)
  · obtain ⟨nZero,f,F,stepF,widthF,wordF,tailF⟩ :=
      actual_nine_zero_sixth_selection (t-1) C n c (by omega) hn stepC.1 nine
    rw [nZero] at nine noC
    exact ⟨nZero,c,C,f,F,stepC,widthC,nine,noC,stepF,widthF,wordF,tailF⟩

private theorem final_source_width
    (F : Nat) (q : Nat → Nat) (room : 6≤F) (ad : Admissible F q)
    (word : wordPrefix q 6=[10,4,9,9,10,18]) : 11≤F := by
  have w0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have w1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have w2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have w3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have w4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have w5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change q 0=10 at w0
  change q 1=4 at w1
  change q 2=9 at w2
  change q 3=9 at w3
  change q 4=10 at w4
  change q 5=18 at w5
  apply Nat.le_of_not_lt
  intro small
  have reflected := ad.2.2.2.1 5 (by omega)
  have widthCases : F=6 ∨ F=7 ∨ F=8 ∨ F=9 ∨ F=10 := by omega
  rcases widthCases with six | seven | eight | nine | ten
  · rw [show F-1-5=0 by omega,w5,w0] at reflected
    omega
  · rw [show F-1-5=1 by omega,w5,w1] at reflected
    omega
  · rw [show F-1-5=2 by omega,w5,w2] at reflected
    omega
  · rw [show F-1-5=3 by omega,w5,w3] at reflected
    omega
  · rw [show F-1-5=4 by omega,w5,w4] at reflected
    omega

def C01FourStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n] ∧
  12≤W ∧ 4≤t ∧ n=0 ∧
  ∃ a A b B c C f F,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,17,18,4,3] ∧
    NoOverflow [10,5,15,17,9,7] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,8,9,2,1] ∧
    NoOverflow [5,2,17,18,4,3] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,14,9,0,10] ∧
    NoOverflow [2,11,8,9,2,1] (wordPrefix (columnSum c C) 6) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) C c f F 1 ∧ F+1=C ∧
    wordPrefix (columnSum f F) 6=[10,4,9,9,10,18] ∧
    OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1

theorem actual_c01_four_step_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    C01FourStepHistory t W d n := by
  have wide : 7≤W := by
    have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
    change columnSum d W 0=10 at first
    change columnSum d W 5=7+n at sixth
    apply Nat.le_of_not_lt
    intro small
    have six : W=6 := by omega
    have reflected := (canonical_admissible _ _ _ can).2.2.2.1 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  have three := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[10,5,15] at three
  obtain ⟨a,A,stepA,widthA,_wordA3,_noA3⟩ :=
    actual_ten_five_fifteen_nongrowing_predecessor t W d (by omega) can three
  have noA := step_six_no t W A d a _ room (by omega) stepA word
  rcases c01_nongrowing_six_sources n _ hn noA with wordA | wordA
  · obtain ⟨b,B,stepB,widthB,noB⟩ :=
      five_two_previous_six (t-1) A 4 (3+n) a (by omega) stepA.1 wordA
    have wordB := first_arm_nongrowing_source n _ hn noB
    obtain ⟨nZero,c,C,f,F,stepC,widthC,wordC,noC,stepF,widthF,wordF,tailF⟩ :=
      actual_middle_good ((t-1)-1) B n b (by omega) hn stepB.1 wordB
    have finalWide := final_source_width F (columnSum f F) (by omega)
      (canonical_admissible _ _ _ stepF.1) wordF
    have currentWide : 12≤W := by omega
    have priorPositive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      (((t-1)-1)-1) C c (by omega) stepC.1
    have age : 4≤t := by omega
    rw [nZero] at wordA wordB noA noB
    exact ⟨can,hn,word,currentWide,age,nZero,a,A,b,B,c,C,f,F,
      stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
      stepC,widthC,wordC,noC,stepF,widthF,wordF,tailF⟩
  · obtain ⟨b,B,stepB,widthB,noB⟩ :=
      five_two_previous_six (t-1) A 9 3 a (by omega) stepA.1 wordA
    have wordB := second_arm_nongrowing_source _ noB
    exact False.elim
      (actual_middle_bad ((t-1)-1) B b (by omega) stepB.1 wordB)

theorem actual_c01_sixth_zero_and_width_twelve
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    n=0 ∧ 12≤W := by
  have history := actual_c01_four_step_history t W n d room hn can word
  exact ⟨history.2.2.2.2.2.1,history.2.2.2.1⟩

#print axioms actual_c01_four_step_history
#print axioms actual_c01_sixth_zero_and_width_twelve
end P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
