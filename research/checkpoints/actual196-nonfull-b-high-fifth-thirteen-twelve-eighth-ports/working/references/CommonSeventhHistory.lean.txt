import P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
import P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The complete non-neutral sixth history and the aligned original grammar
suffix are retained first. The actual seventh column has a common U/G/f
state, with both possible V sources and their genuine NEXT carries kept.
The stronger room bounds follow from the same grammar word.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "forwardOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "forwardGrowing[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "forwardTail[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "forwardGrammar[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBLowFifthSeventhNine
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem forward_seventh_state
    (Vp U V G Z gl gr uh un vl vh vn vNext : Nat)
    (previous : Vp=6 ∨ Vp=15)
    (cell : forwardOriginal[NgCell] G 0 0 Z gl gr)
    (letters : Z=4 ∨ Z=7 ∨ Z=9)
    (uBound : U≤18) (uhBit : uh≤1) (unBit : un≤1)
    (uReverse : uh=(U+un)/10)
    (uGrow : G=(U+1)%10+(14+uh)%10)
    (vBound : V≤18) (vhBit : vh≤1) (vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vLow : vl=(Vp+1)/10) (vNextLow : vNext=(V+vl)/10)
    (vGrow : U=(V+vl)%10+(Vp+vh)%10) :
    U=9 ∧ G=4 ∧ Z=9 ∧ uh=0 ∧ un=0 ∧ gl=0 ∧ gr=1 ∧
    ((V=3 ∧ vh=0 ∧ vNext=0) ∨ (V=12 ∧ vh=1 ∧ vNext=1)) := by
  obtain ⟨_gBound,_glBit,grBit,gLow,gHigh,gBalance⟩ := cell
  have gUpper : G≤4 := by omega
  have uDelay : (14+uh)%10=4+uh := by
    have small : uh<10 := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt small]
    change (4+uh)%10=4+uh
    exact Nat.mod_eq_of_lt (by omega)
  rw [uDelay] at uGrow
  have gFour : G=4 := by omega
  have uHighZero : uh=0 := by omega
  have uNine : U=9 := by omega
  have uNextZero : un=0 := by omega
  have letterNine : Z=9 := by omega
  have gLowZero : gl=0 := by omega
  have gNextOne : gr=1 := by omega
  have vCases : (V=3 ∧ vh=0 ∧ vNext=0) ∨
      (V=12 ∧ vh=1 ∧ vNext=1) := by
    have highCases : vh=0 ∨ vh=1 := by omega
    rcases previous with six | fifteen
    · rw [six] at vLow
      change vl=0 at vLow
      rw [six,vLow] at vGrow
      rw [vLow] at vNextLow
      rcases highCases with zero | one
      · rw [zero] at vGrow vReverse
        change U=V%10+6 at vGrow
        exact Or.inl ⟨by omega,zero,by omega⟩
      · rw [one] at vGrow vReverse
        change U=V%10+7 at vGrow
        exact Or.inr ⟨by omega,one,by omega⟩
    · rw [fifteen] at vLow
      change vl=1 at vLow
      rw [fifteen,vLow] at vGrow
      rw [vLow] at vNextLow
      rcases highCases with zero | one
      · rw [zero] at vGrow vReverse
        change U=(V+1)%10+5 at vGrow
        exact Or.inl ⟨by omega,zero,by omega⟩
      · rw [one] at vGrow vReverse
        change U=(V+1)%10+6 at vGrow
        exact Or.inr ⟨by omega,one,by omega⟩
  exact ⟨uNine,gFour,letterNine,uHighZero,uNextZero,gLowZero,gNextOne,vCases⟩

theorem supplied_nonfull_B_high_fifth_seventh_forward_history
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9) := by
  have prior := supplied_nonfull_B_high_fifth_non_neutral_sixth
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  have priorCopy := prior
  obtain ⟨correlated,uFourteen,gFour,selected⟩ := priorCopy
  obtain ⟨_base,_fSixNine,_eLow7,_fLow7,_aLow7,_fHigh7,gHigh7,_profiles⟩ :=
    correlated
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  let qf := columnSum f L
  have lowFifth : qv 4=1+9*DecimalDigits.carry qv (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using low.current_fifth
  have tailPrior := supplied_nonfull_B_low_fifth_nine_tail
    t L m d e f g u v sixth lowFifth
  have tailCopy := tailPrior
  obtain ⟨_sameSixth,_sameLow,_gapFive,wide,n,z,length,memberZ,wordZ,following⟩ :=
    tailCopy
  have letters : qf 7=4 ∨ qf 7=7 ∨ qf 7=9 := by
    rcases following with four | seven | nine
    · exact Or.inl four.1
    · exact Or.inr (Or.inl seven.1)
    · exact Or.inr (Or.inr nine)
  have vChoices : qv 6=6 ∨ qv 6=15 := by
    rcases selected with thirteen | fourteen
    · exact Or.inl thirteen.2
    · exact Or.inr fourteen.2
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have uLow7 : DecimalDigits.carry qu 7=1 := by
    change (qu 6+DecimalDigits.carry qu 6)/10=1
    rw [uFourteen]
    have := carry_bounded qu (L-1) adU.2.2.1 6 (by omega)
    omega
  have gLow7 : DecimalDigits.carry qg 7=0 := by
    change (qg 6+DecimalDigits.carry qg 6)/10=0
    rw [gFour]
    have := carry_bounded qg L adG.2.2.1 6 (by omega)
    omega
  have vLow7 : DecimalDigits.carry qv 7=(qv 6+1)/10 := by
    change (qv 6+DecimalDigits.carry qv 6)/10=(qv 6+1)/10
    have bound := carry_bounded qv (L-2) adV.2.2.1 6 (by omega)
    rcases vChoices with six | fifteen
    · rw [six]
      omega
    · rw [fifteen]
      omega
  have outer := forwardOriginal[ng_cell] qg L 7 0 0 (qf 7)
    adG (by omega) original.third_mode gLow7 gHigh7
    (original.third_columns 7 (by omega))
  have uReverse := (folded_carry_transition qu (L-1) 7
    (by omega) adU.2.2.2.1).2
  rw [show L-1-1-7=L-1-8 by omega] at uReverse
  have vReverse := (folded_carry_transition qv (L-2) 7
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-7=L-2-8 by omega] at vReverse
  have uGrow := forwardGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 7 (by omega) (by omega)
  change qg 7=(qu 7+DecimalDigits.carry qu 7)%10+
    (qu 6+DecimalDigits.carry qu (L-1-7))%10 at uGrow
  rw [uLow7,uFourteen] at uGrow
  have vGrow := forwardGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 7 (by omega) (by omega)
  change qu 7=(qv 7+DecimalDigits.carry qv 7)%10+
    (qv 6+DecimalDigits.carry qv (L-2-7))%10 at vGrow
  have vNextLow : DecimalDigits.carry qv 8=
      (qv 7+DecimalDigits.carry qv 7)/10 := rfl
  have forward := forward_seventh_state
    (qv 6) (qu 7) (qv 7) (qg 7) (qf 7)
    (DecimalDigits.carry qg 8) (DecimalDigits.carry qg (L-8))
    (DecimalDigits.carry qu (L-1-7)) (DecimalDigits.carry qu (L-1-8))
    (DecimalDigits.carry qv 7) (DecimalDigits.carry qv (L-2-7))
    (DecimalDigits.carry qv (L-2-8)) (DecimalDigits.carry qv 8)
    vChoices outer letters (adU.2.2.1 7 (by omega))
    (carry_bounded qu (L-1) adU.2.2.1 (L-1-7) (by omega))
    (carry_bounded qu (L-1) adU.2.2.1 (L-1-8) (by omega))
    uReverse uGrow (adV.2.2.1 7 (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-7) (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-8) (by omega))
    vReverse vLow7 vNextLow vGrow
  obtain ⟨uNine,gNextFour,fSevenNine,uHigh7,uHigh8,gLow8,gHigh8,vNext⟩ := forward
  have uLow8 : DecimalDigits.carry qu 8=1 := by
    change (qu 7+DecimalDigits.carry qu 7)/10=1
    rw [uNine,uLow7]
  have value7 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::z) wordZ 7 (by omega)
  change qf 7=z.getD 0 0 at value7
  have zNine : z.getD 0 0=9 := value7.symm.trans fSevenNine
  obtain ⟨k,tail,step,memberTail,wordTail⟩ :=
    forwardTail[grammar_nine_tail] n z memberZ zNine
  have newLength : m=k+6 := by omega
  have gapSix : 6≤m := by omega
  have wider : 21≤L := by
    have := original.width_bound
    omega
  have newWord : wordPrefix qf (m+4)=2::17::14::9::9::9::9::9::tail := by
    rw [wordZ,wordTail]
  have value8 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::9::tail) newWord 8 (by omega)
  have value9 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::9::tail) newWord 9 (by omega)
  change qf 8=tail.getD 0 0 at value8
  change qf 9=tail.getD 1 0 at value9
  have nextLetters :
      (qf 8=4 ∧ (qf 9=4 ∨ qf 9=7)) ∨
      (qf 8=7 ∧ qf 9=2) ∨ qf 8=9 := by
    rw [value8,value9]
    exact forwardGrammar[grammar_ten_state_following] k tail memberTail
  exact ⟨prior,tailPrior,uNine,gNextFour,fSevenNine,uHigh7,uHigh8,uLow8,gLow8,
    gHigh8,vNext,gapSix,wider,k,tail,newLength,memberTail,newWord,nextLetters⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory.supplied_nonfull_B_high_fifth_seventh_forward_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
