import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal
import P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
import P196.Actual196BandP1TerminalHistories

/-! SOURCE_ONLY_UNCOMPILED.
SAME actual continuation of the retained C01 final row through three NG
steps and one G step. Both resulting growing-source families are retained. -/
namespace P196.Actual196NongrowthAdjacency.C01FinalRowHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
open P196.Actual196NongrowthAdjacency.C01FinalRowLocal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01FinalLegacy[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let declaration := `Actual196BandP1TerminalHistories ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "c01PriorHistory[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem final_row_previous
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,9,9,10,18]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [10,4,9,9,10,18] (wordPrefix (columnSum e K) 6) 0 0 := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have image := (c01PriorHistory[image_six]
    (columnSum e K) K W d (by omega) columns).trans word
  have mode : DecimalDigits.carry (columnSum e K) K=0 := by
    apply Decidable.byContradiction
    intro notZero
    have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have headEq := congrArg (fun xs : List Nat => xs.headD 0) image
    change nextColumns (columnSum e K) K 0=10 at headEq
    have emitted := folded_emission_overflow (columnSum e K) K 0 ad.1 one
    have headImage : nextColumns (columnSum e K) K 0=1+lowDigit (columnSum e K 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,one,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using emitted
    have headBound := ad.2.2.1 0 ad.1
    have headValue : columnSum e K 0=9 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero] at headImage
      omega
    have tail := actual_overflowTail (columnSum e K) K 1 5 ad
      (by decide) (by omega) one
    rw [Nat.sub_self,show K-1+1=K by omega,one] at tail
    change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
      (segment (columnSum e K) 1 5) (columnSum e K 0)
      (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
    have rest := congrArg List.tail image
    change segment (nextColumns (columnSum e K) K) 1 5=[4,9,9,10,18] at rest
    rw [rest,headValue] at tail
    exact final_row_growing_dead _ tail
  have sameWidth : K=W := by simpa [nextWidth,mode] using width
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    c01PriorHistory[step_six_no] t W K d e _ (by omega) sourceRoom step word⟩

private theorem five_two_previous_six
    (t W v w x y : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,2,v,w,x,y]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [5,2,v,w,x,y] (wordPrefix (columnSum e K) 6) 0 0 := by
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
  change wordPrefix (columnSum d W) 4=[5,2,v,w] at four
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    (columnSum e K) K W d (by omega) columns).trans four
  have mode := c01FinalLegacy[five_two_forward_nongrowing]
    v w (columnSum e K) K ad (by omega) image
  have sameWidth : K=W := by simpa [nextWidth,mode] using width
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    c01PriorHistory[step_six_no] t W K d e _ (by omega) sourceRoom step word⟩

private theorem two_eleven_previous_six
    (t W v w x y : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,11,v,w,x,y]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [2,11,v,w,x,y] (wordPrefix (columnSum e K) 6) 0 0 := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[2,11,v,w] at four
  obtain ⟨e,K,ce,sameWidth,width,columns,mode,_noFour⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      t W v w d (by omega) can four
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    c01PriorHistory[step_six_no] t W K d e _ (by omega) (by omega) step word⟩

private theorem one_five_ten_previous
    (t W v : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,10,v]) :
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
    1 5 10 v (by decide) (by decide) (columnSum e K) K
    (canonical_admissible _ _ _ ce) (by omega) mode image).1
  change columnSum e K 0=10 at sourceHead
  exact ⟨e,K,⟨ce,width,columns,mode⟩,sourceWidth,sourceHead⟩

private theorem step_growing_6_tail
    (t W K v z r : Nat) (d e : Nat → Nat)
    (room : 6≤W) (sourceRoom : 6≤K)
    (step : PreviousColumnRow t W d e K 1) (head : columnSum e K 0=10)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,v,z,r]) :
    OverflowTail [5,10,v,z,r] (segment (columnSum e K) 1 5) 10 1 1 := by
  obtain ⟨ce,_width,columns,mode⟩ := step
  have ad := canonical_admissible _ _ _ ce
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,10,v,z,r] := by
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
  change segment (nextColumns (columnSum e K) K) 1 5=[5,10,v,z,r] at rest
  rw [rest,head] at tail
  exact tail

private theorem actual_middle_fourteen_dead
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,11,1,14,17,3]) : False := by
  obtain ⟨c,C,stepC,widthC,noC⟩ :=
    two_eleven_previous_six t W 1 14 17 3 d room can word
  have wordC := middle_fourteen_nongrowing_source _ noC
  have four := congrArg (fun xs : List Nat => xs.take 4) wordC
  change wordPrefix (columnSum c C) 4=[1,5,10,16] at four
  obtain ⟨f,F,stepF,widthF,headF⟩ :=
    one_five_ten_previous (t-1) C 16 c (by omega) stepC.1 four
  have tail := step_growing_6_tail (t-1) C F 16 18 1 c f
    (by omega) (by omega) stepF headF wordC
  exact middle_fourteen_growing_dead _ tail

def FinalGrowingSources (q : Nat → Nat) : Prop :=
  (∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
  (∃ a b, a<2 ∧ b<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15])

def FinalFourStepHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[10,4,9,9,10,18] ∧
  7≤W ∧ 4≤t ∧
  ∃ a A b B c C f F,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,4,9,15,8] ∧
    NoOverflow [10,4,9,9,10,18] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,9,17,13] ∧
    NoOverflow [5,2,4,9,15,8] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,14,8,6] ∧
    NoOverflow [2,11,1,9,17,13] (wordPrefix (columnSum c C) 6) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) C c f F 1 ∧ F+1=C ∧
    FinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1

theorem actual_final_row_four_step_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,9,9,10,18]) :
    FinalFourStepHistory t W d := by
  have wide : 7≤W := by
    have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
    change columnSum d W 0=10 at first
    change columnSum d W 5=18 at sixth
    apply Nat.le_of_not_lt
    intro small
    have reflected := (canonical_admissible _ _ _ can).2.2.2.1 0 (by omega)
    rw [show W-1-0=5 by omega,first,sixth] at reflected
    omega
  obtain ⟨a,A,stepA,widthA,noA⟩ := final_row_previous t W d wide can word
  rcases final_row_nongrowing_sources _ noA with wordA | wordA
  · obtain ⟨b,B,stepB,widthB,noB⟩ :=
      five_two_previous_six (t-1) A 4 9 15 8 a (by omega) stepA.1 wordA
    rcases first_arm_nongrowing_sources _ noB with wordB | wordB
    · obtain ⟨c,C,stepC,widthC,noC⟩ :=
        two_eleven_previous_six ((t-1)-1) B 1 9 17 13 b (by omega) stepB.1 wordB
      have wordC := middle_nine_nongrowing_source _ noC
      have four := congrArg (fun xs : List Nat => xs.take 4) wordC
      change wordPrefix (columnSum c C) 4=[1,5,10,14] at four
      obtain ⟨f,F,stepF,widthF,headF⟩ :=
        one_five_ten_previous (((t-1)-1)-1) C 14 c (by omega) stepC.1 four
      have tailF := step_growing_6_tail (((t-1)-1)-1) C F 14 8 6 c f
        (by omega) (by omega) stepF headF wordC
      have sources : FinalGrowingSources (columnSum f F) := by
        rcases middle_nine_growing_sources _ tailF with zero | nine
        · obtain ⟨x,y,z,r,hx,hy,hz,hr,tail⟩ := zero
          apply Or.inl
          refine ⟨x,y,z,r,hx,hy,hz,hr,?_⟩
          change columnSum f F 0 :: segment (columnSum f F) 1 5=_
          rw [headF,tail]
        · obtain ⟨x,y,hx,hy,tail⟩ := nine
          apply Or.inr
          refine ⟨x,y,hx,hy,?_⟩
          change columnSum f F 0 :: segment (columnSum f F) 1 5=_
          rw [headF,tail]
      have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
        (((t-1)-1)-1) C c (by omega) stepC.1
      have age : 4≤t := by omega
      exact ⟨can,word,wide,age,a,A,b,B,c,C,f,F,
        stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
        stepC,widthC,wordC,noC,stepF,widthF,sources,tailF⟩
    · exact False.elim
        (actual_middle_fourteen_dead ((t-1)-1) B b (by omega) stepB.1 wordB)
  · obtain ⟨b,B,_stepB,_widthB,noB⟩ :=
      five_two_previous_six (t-1) A 4 14 14 18 a (by omega) stepA.1 wordA
    exact False.elim (second_arm_nongrowing_dead _ noB)


def C01EightStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.C01FourStepHistory t W d n ∧
  8≤t ∧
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
    OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1 ∧
    FinalFourStepHistory ((((t-1)-1)-1)-1) F f


theorem actual_c01_eight_step_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    C01EightStepHistory t W d n := by
  have parent :=
    P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.actual_c01_four_step_history
      t W n d room hn can word
  have retained := parent
  obtain ⟨_can,_hn,_word,wide,_age,_nZero,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tailF⟩ := parent
  have finalHistory := actual_final_row_four_step_history
    ((((t-1)-1)-1)-1) F f (by omega) stepF.1 wordF
  have ageFour := finalHistory.2.2.2.1
  have ageEight : 8≤t := by omega
  exact ⟨retained,ageEight,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tailF,finalHistory⟩

#print axioms actual_c01_eight_step_history

#print axioms actual_final_row_four_step_history
end P196.Actual196NongrowthAdjacency.C01FinalRowHistory
