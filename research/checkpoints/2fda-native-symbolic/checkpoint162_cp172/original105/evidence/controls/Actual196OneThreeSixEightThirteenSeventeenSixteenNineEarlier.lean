import P196.Actual196TenTwoFourCommonSixteenNineCoupling
import P196.Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
import P196.Actual196TenTwoFourCommonGrowingPredecessor

/-!
Actual attachment of the selected sixteen/nine two-growing-map coupling.
The complete original unique incoming record is retained. Its SAME selected
predecessor and every six-column carry field are retained explicitly before
the earlier predecessor is added. All width and strict-time bounds are
derived from the original canonical rows and the selected eight-prefix.
No original first-hit or unrelated incoming branch is inferred here.
-/
namespace Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196TenTwoFourCommonSixteenNineCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SameUniqueSixIncoming (t M : Nat) (i j : Nat → Nat) (L n : Nat) : Prop :=
  Canonical (orbit 196 (t-1)) j L ∧ 6≤L ∧ t-1<t ∧ L+1=M ∧
  nextWidth (columnSum j L) L=M ∧
  (∀ k, k<M → nextColumns (columnSum j L) L k=columnSum i M k) ∧
  DecimalDigits.carry (columnSum j L) L=1 ∧ n<2 ∧
  wordPrefix (columnSum j L) 6=[10,2,4,4,9,8] ∧
  DecimalDigits.carry (columnSum j L) 1=1 ∧
  DecimalDigits.carry (columnSum j L) 2=0 ∧
  DecimalDigits.carry (columnSum j L) 3=0 ∧
  DecimalDigits.carry (columnSum j L) 4=0 ∧
  DecimalDigits.carry (columnSum j L) 5=0 ∧
  DecimalDigits.carry (columnSum j L) 6=0 ∧
  DecimalDigits.carry (columnSum j L) (L-1)=0 ∧
  DecimalDigits.carry (columnSum j L) (L-2)=0 ∧
  DecimalDigits.carry (columnSum j L) (L-3)=0 ∧
  DecimalDigits.carry (columnSum j L) (L-4)=0 ∧
  DecimalDigits.carry (columnSum j L) (L-5)=0 ∧
  DecimalDigits.carry (columnSum j L) (L-6)=n ∧
  SevenColumn.carry (columnSum j L 5) n=0

structure SelectedCommonActualHistory (t M : Nat) (i : Nat → Nat) : Prop where
  previous : UniqueIncomingHistory t M i
  selected_prefix : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]
  target_width : 16≤M
  earlier : ∃ j L n q K a b c d e f g,
    SameUniqueSixIncoming t M i j L n ∧ n=0 ∧ 15≤L ∧
    wordPrefix (columnSum j L) 8=[10,2,4,4,9,8,8,10] ∧
    DecimalDigits.carry (columnSum j L) 7=0 ∧
    DecimalDigits.carry (columnSum j L) 8=1 ∧
    DecimalDigits.carry (columnSum j L) (L-7)=1 ∧
    Canonical (orbit 196 (t-2)) q K ∧ 14≤K ∧ t-2<t-1 ∧ K+1=L ∧
    nextWidth (columnSum q K) K=L ∧
    (∀ k, k<L → nextColumns (columnSum q K) K k=columnSum j L k) ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    CommonGrowingEightFrame K (columnSum q K) a b c d e f g

theorem actual_selected_sixteen_nine_earlier_history
    (t M : Nat) (i : Nat → Nat)
    (hM : 8≤M) (hi : Canonical (orbit 196 t) i M)
    (hip : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]) :
    SelectedCommonActualHistory t M i := by
  have hip6 : wordPrefix (columnSum i M) 6=[1,3,6,8,13,17] :=
    congrArg (fun xs : List Nat => xs.take 6) hip
  have hold := actual_one_three_six_eight_thirteen_seventeen_unique_incoming
    t M i (by omega) hi hip6
  rcases hold.2 with ⟨j,L,n,hj,hL,hjt,hLM,hjwidth,hji,hjg,hn,hjp,
    jlo1,jlo2,jlo3,jlo4,jlo5,jlo6,jr1,jr2,jr3,jr4,jr5,jr6,jlast⟩
  have hsame : SameUniqueSixIncoming t M i j L n :=
    ⟨hj,hL,hjt,hLM,hjwidth,hji,hjg,hn,hjp,jlo1,jlo2,jlo3,jlo4,jlo5,jlo6,
      jr1,jr2,jr3,jr4,jr5,jr6,jlast⟩
  obtain ⟨q,K,hq,_hK,hqt,hKL,hqwidth,hqj,hqg⟩ :=
    actual_ten_two_four_four_nine_eight_growing_predecessor
      (t-1) L j hL hj hjp
  have htime : t-1-1=t-2 := by omega
  rw [htime] at hq hqt
  have hqa : Admissible K (columnSum q K) := canonical_admissible _ _ _ hq
  have hja : Admissible L (columnSum j L) := canonical_admissible _ _ _ hj
  have hia : Admissible M (columnSum i M) := canonical_admissible _ _ _ hi
  obtain ⟨hM16,hj6,hj7,_hlo6,hlo7,hlo8,hr6,hr7,a,b,c,d,e,f,g,hframe⟩ :=
    common_growing_sixteen_nine_columns
      (columnSum q K) (columnSum j L) (columnSum i M) K L M
      hqa hja hia hM hKL hLM hqg hjg hqj hji hjp hip
  have hn0 : n=0 := jr6.symm.trans hr6
  have hj0 : columnSum j L 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hjp
  have hj1 : columnSum j L 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hjp
  have hj2 : columnSum j L 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hjp
  have hj3 : columnSum j L 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hjp
  have hj4 : columnSum j L 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hjp
  have hj5 : columnSum j L 5=8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hjp
  have hjp8 : wordPrefix (columnSum j L) 8=[10,2,4,4,9,8,8,10] := by
    change [columnSum j L 0,columnSum j L 1,columnSum j L 2,columnSum j L 3,
      columnSum j L 4,columnSum j L 5,columnSum j L 6,columnSum j L 7]=_
    rw [hj0,hj1,hj2,hj3,hj4,hj5,hj6,hj7]
  exact ⟨hold,hip,hM16,j,L,n,q,K,a,b,c,d,e,f,g,
    hsame,hn0,by omega,hjp8,hlo7,hlo8,hr7,hq,by omega,hqt,hKL,hqwidth,hqj,hqg,hframe⟩

theorem selected_sixteen_nine_earlier_preserves_unique_history
    (t M : Nat) (i : Nat → Nat) (h : SelectedCommonActualHistory t M i) :
    UniqueIncomingHistory t M i :=
  h.previous

#print axioms actual_selected_sixteen_nine_earlier_history
#print axioms selected_sixteen_nine_earlier_preserves_unique_history

end Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
