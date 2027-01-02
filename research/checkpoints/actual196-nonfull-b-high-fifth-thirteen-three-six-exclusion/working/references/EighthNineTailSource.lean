import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Consume the same literal eighth-nine suffix using the existing s10 tail
lemma; derive the ninth-letter alternatives and intrinsic extra room.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

theorem supplied_nonfull_B_high_fifth_eighth_nine_tail
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (nine : columnSum f L 8=9) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    7≤m ∧ 23≤L ∧
    ∃ n z, m=n+7 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::z ∧
      ((columnSum f L 9=4 ∧ (columnSum f L 10=4 ∨ columnSum f L 10=7)) ∨
        (columnSum f L 9=7 ∧ columnSum f L 10=2) ∨ columnSum f L 9=9) := by
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  obtain ⟨_prior,_tail,_uSeven,_gSeven,_fSeven,_uHigh7,_uHigh8,
    _uLow8,_gLow8,_gHigh8,_vCases,_gapSix,_wide,n,z,length,memberZ,
    wordZ,_following⟩ := common
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qf := columnSum f L
  have value8 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::9::z) wordZ 8 (by omega)
  change qf 8=z.getD 0 0 at value8
  have zNine : z.getD 0 0=9 := value8.symm.trans nine
  obtain ⟨k,tail,step,memberTail,wordTail⟩ :=
    forwardTail[grammar_nine_tail] n z memberZ zNine
  have newLength : m=k+7 := by omega
  have gapSeven : 7≤m := by omega
  have wider : 23≤L := by
    have := original.width_bound
    omega
  have newWord : wordPrefix qf (m+4)=2::17::14::9::9::9::9::9::9::tail := by
    rw [wordZ,wordTail]
  have value9 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::9::9::tail) newWord 9 (by omega)
  have value10 := ZeroGapBWhole.prefix_value qf (m+4)
    (2::17::14::9::9::9::9::9::9::tail) newWord 10 (by omega)
  change qf 9=tail.getD 0 0 at value9
  change qf 10=tail.getD 1 0 at value10
  have nextLetters :
      (qf 9=4 ∧ (qf 10=4 ∨ qf 10=7)) ∨
      (qf 9=7 ∧ qf 10=2) ∨ qf 9=9 := by
    rw [value9,value10]
    exact forwardGrammar[grammar_ten_state_following] k tail memberTail
  exact ⟨sixth,earlier,gapSeven,wider,k,tail,newLength,memberTail,newWord,nextLetters⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
