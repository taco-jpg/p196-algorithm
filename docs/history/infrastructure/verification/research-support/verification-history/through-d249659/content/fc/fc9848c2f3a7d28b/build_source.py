from pathlib import Path
W=Path(__file__).resolve().parent
prefix=r'''import Lean
import P196.Direct196Overflow.BSixNineThirdImprovement

/-! Source research: tighten actual [7,11] and [15,3] third columns.
The existing upper bound13 and growing predecessor theorem are consumed
directly. The remaining reverse carry is retained when selecting the
SAME [16,13,18] source. No fourth-column or clock hypothesis is added.
Existing scalar inversions carry no new theorem credit.
-/
namespace Direct196Overflow.BSevenElevenTightening
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_two prefix_three prefix_four
   image_three image_four growing_four_frame nongrowing_prefix
   actual_width_four_positive forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Lean in
macro "acceptedPairNongrowingRelation" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BForbiddenEightTwoPair
    `Direct196Overflow.BForbiddenEightTwoPair.actual_nongrowing_relation))

/-- Actual [16,13,18] is excluded including its own-width-four corner. -/
theorem actual_sixteen_thirteen_eighteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,13,18]) : False := by
  obtain ⟨_e,_K,_canK,_widthK,_nextK,_mapK,_zero,ng⟩ :=
    acceptedPairNongrowingRelation t n 16 13 18 d room can head (by
      intro q K ha _hK hp
      have h0 : nextColumns q K 0=16 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hp
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨A,x,_s1,_hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons ng
  obtain ⟨af,xf,_⟩ := nongrowing_inverse_unique 16 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A8 : A=8 := by simpa using af
  have x0 : x=0 := by simpa using xf
  have lowA : SevenColumn.carry A 0=0 := by rw [A8]; decide
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,_hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨bf,yf,_⟩ := nongrowing_inverse_unique 13 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have B6 : B=6 := by simpa using bf
  have y1 : y=1 := by simpa using yf
  have lowB : SevenColumn.carry B 0=0 := by rw [B6]; decide
  rw [lowB,y1] at tail1
  obtain ⟨C,z,_s3,_hs2,hC,hz,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

/-- The accepted bound13 leaves one case. Its SAME growing predecessor
has head [16,13,18], because the retained reverse carry removes B=8. -/
theorem actual_seven_eleven_third_le_twelve
    (t n : Nat) (d : Nat → Nat) (room : 5 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2=[7,11]) :
    columnSum d n 2 ≤ 12 := by
  have old :=
    _root_.Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen
      t n d room can head
  by_cases done : columnSum d n 2≤12
  · exact done
  have d2 : columnSum d n 2=13 := by omega
  have d0 : columnSum d n 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  obtain ⟨e,K,canK,_nextK,mapK,one,widthK⟩ :=
    Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t n 11 d room can d0 d1 (Or.inl rfl)
  let q := columnSum e K
  have adK : Admissible K q := canonical_admissible _ _ _ canK
  have head4 : wordPrefix (columnSum d n) 4=[7,11,13,columnSum d n 3] := by
    rw [prefix_four,d0,d1,d2]
  have image := (image_four q K n d (by omega) mapK).trans head4
  obtain ⟨q0,tail⟩ := growing_four_frame 7 11 13 (columnSum d n 3)
    (by decide) (by decide) q K adK (by omega) one image
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail1⟩ := overflow_uncons tail
  obtain ⟨r,hr,rev⟩ := tail1.outer_carry
  obtain ⟨Aform,_lowA⟩ := growing_source_balance 7 4 1 A p r
    (by decide) (by decide) (by decide) hA hp hr hy0 hv0 rev
  have q1 : q 1=A := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) hs0
    change q 1=A at h
    exact h
  have p1 : p=1 := by
    by_cases yes : p=1
    · exact yes
    have p0 : p=0 := by omega
    have A4 : A=4 := by omega
    have bad : wordPrefix (columnSum e K) 2=[16,4] := by
      change wordPrefix q 2=[16,4]
      rw [prefix_two,q0,q1,A4]
    exact False.elim
      (_root_.Direct196Overflow.BForbiddenEightTwoPair.actual_sixteen_four_impossible
        (t-1) K e (by omega) canK bad)
  have A13 : A=13 := by omega
  obtain ⟨B,z,s2,hs1,hB,hz,_hy1,hv1,tail2⟩ := overflow_uncons tail1
  obtain ⟨w,hw,reverseB⟩ := tail2.outer_carry
  have B18 : B=18 := by
    simp only [A13,SevenColumn.carry,SevenColumn.lowDigit] at hv1
    simp only [SevenColumn.carry] at reverseB
    omega
  have shape : segment q 1 3=A::B::s2 := by rw [hs0,hs1]
  have q2 : q 2=B := by
    have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
    change q 2=B at h
    exact h
  have bad : wordPrefix (columnSum e K) 3=[16,13,18] := by
    change wordPrefix q 3=[16,13,18]
    rw [prefix_three,q0,q1,q2,A13,B18]
  exact False.elim
    (actual_sixteen_thirteen_eighteen_impossible (t-1) K e (by omega) canK bad)

'''
old=Path('/workspace/library-files/p196-root95-fifteen-three-bound-5c8c105226cc/BFifteenThreeThirdBound.lean').read_text()
body=old[old.index('/-- Every actual'):old.index('#print axioms')]
body=body.replace('at most eight','at most six').replace('actual_fifteen_three_third_le_eight','actual_fifteen_three_third_le_six').replace('columnSum d n 2 ≤ 8','columnSum d n 2 ≤ 6')
body=body.replace('_root_.Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen','actual_seven_eleven_third_le_twelve').replace('C≤13','C≤12')
names=['actual_sixteen_thirteen_eighteen_impossible','actual_seven_eleven_third_le_twelve','actual_fifteen_three_third_le_six']
source=prefix+body+'\n'.join('#print axioms Direct196Overflow.BSevenElevenTightening.'+n for n in names)+'\nend Direct196Overflow.BSevenElevenTightening\n'
(W/'BSevenElevenTightening.lean').write_text(source)
audit='import P196.Direct196Overflow.BSevenElevenTightening\nopen Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen CarryHistory SevenColumnProjection OverflowCarryNormalization\nset_option autoImplicit false\n\n#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_sixteen_thirteen_eighteen_impossible :\n  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →\n  Canonical (orbit 196 t) d n →\n  wordPrefix (columnSum d n) 3 = [16,13,18] → False)\n\n#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_seven_eleven_third_le_twelve :\n  (t n : Nat) → (d : Nat → Nat) → 5 ≤ n →\n  Canonical (orbit 196 t) d n →\n  wordPrefix (columnSum d n) 2 = [7,11] → columnSum d n 2 ≤ 12)\n\n#check (_root_.Direct196Overflow.BSevenElevenTightening.actual_fifteen_three_third_le_six :\n  (t n : Nat) → (d : Nat → Nat) → 4 ≤ n →\n  Canonical (orbit 196 t) d n →\n  wordPrefix (columnSum d n) 2 = [15,3] → columnSum d n 2 ≤ 6)\n\n#print axioms Direct196Overflow.BSevenElevenTightening.actual_sixteen_thirteen_eighteen_impossible\n#print axioms Direct196Overflow.BSevenElevenTightening.actual_seven_eleven_third_le_twelve\n#print axioms Direct196Overflow.BSevenElevenTightening.actual_fifteen_three_third_le_six\n'
(W/'BSevenElevenTightening.full3.audit.lean').write_text(audit)
