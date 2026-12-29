import Lean
import P196.Actual196NongrowthAdjacency.TenEighteenNineHigherIncoming
import P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The complete higher incoming history is retained, and its29128 branch is
removed using the separately reviewed new exclusion. No old proof is repeated.
-/
namespace P196.Actual196NongrowthAdjacency.TenEighteenNineSelectedFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196TwoFourteenOuterAncestry
open P196.Actual196NongrowthAdjacency.TenEighteenNineHigherIncoming
open P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_ten_eighteen_nine_higher_selected_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,18,9])
    (hfourth : columnSum d W 3=13 ∨ columnSum d W 3=14 ∨ columnSum d W 3=15) :
    (TenEighteenEarlierAt k W 1 d ∧ 5≤k ∧ 8≤W ∧
    (columnSum d W 3=14 → 9≤W) ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 8≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧
      wordPrefix (columnSum p L) 3=[5,9,4] ∧
      ∃ c : Nat, c<2 ∧ carry (columnSum p L) (L-4)=c ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4]=[0,0,0,0,1] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)]=[0,0,0,1,c] ∧
      actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 2=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 3=⟨0,0,1,-1,true⟩ ∧
      actualState L (columnSum p L) 4=⟨0,1,c,-1,true⟩ ∧
      SevenColumn.NoOverflow [10,18,9,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      SevenColumn.carry (columnSum p L 3) (carry (columnSum p L) (L-4))=1 ∧
      columnSum d W 3=
        columnSum p L 3%10+(columnSum p L 3+carry (columnSum p L) (L-4))%10 ∧
      ((columnSum d W 3=13 ∧ columnSum p L 3=16 ∧ c=1) ∨
       (columnSum d W 3=14 ∧ columnSum p L 3=17 ∧ c=0) ∨
       (columnSum d W 3=15 ∧ columnSum p L 3=17 ∧ c=1)) ∧
      (L=8 → c=1) ∧
      (FiveNineEarlierAt (k-1) L 1 p ∧ 8≤L ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((k-1)-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=L ∧ 8≤R ∧ nextWidth (columnSum q R) R=L ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum p L i) ∧
      carry (columnSum q R) R=0 ∧
      ((columnSum p L 3=16 ∧
        wordPrefix (columnSum q R) 4=[2,14,11,17] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,1,1,1] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,1,1] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,1,1,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        1=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum p L 3+10*(carry (columnSum q R) 4+1)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4) ∧
        TwoFourteenIncomingHistory ((k-1)-1) R q) ∨
       (columnSum p L 3=17 ∧
        wordPrefix (columnSum q R) 4=[2,9,12,8] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,0,1,0] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,0,0] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,0,0,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum p L 3+10*(carry (columnSum q R) 4+0)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4))))) ∧ columnSum d W 3=13 := by
  have history := actual196_ten_eighteen_nine_higher_incoming_history
    k W d hcanon hprefix hfourth
  refine ⟨history,?_⟩
  rcases history with
    ⟨_earlier,_clock,_room,_wide14,p,L,_canP,_adP,_sameP,_roomP,
     _nextP,_joinP,_zeroP,_headP,c,_cbit,_farP4,_lowP,_highP,
     _stateP1,_stateP2,_stateP3,_stateP4,_rawP,_reverseP,_emittedP,
     profile,_corner,deeper⟩
  rcases deeper with
    ⟨_older59,_room59,q,R,canQ,_adQ,_sameQ,_roomQ,
     _nextQ,_joinQ,_zeroQ,alternatives⟩
  rcases alternatives with left | right
  · have p16 : columnSum p L 3=16 := left.1
    rcases profile with ⟨yes13,_p16,_c1⟩ | ⟨_yes14,p17,_c0⟩ |
      ⟨_yes15,p17,_c1⟩
    · exact yes13
    · exact False.elim ((by decide : (16 : Nat) ≠ 17) (p16.symm.trans p17))
    · exact False.elim ((by decide : (16 : Nat) ≠ 17) (p16.symm.trans p17))
  · exact False.elim (actual196_two_nine_twelve_eight_impossible
      ((k-1)-1) R q canQ right.2.1)

end P196.Actual196NongrowthAdjacency.TenEighteenNineSelectedFourth

#print axioms P196.Actual196NongrowthAdjacency.TenEighteenNineSelectedFourth.actual196_ten_eighteen_nine_higher_selected_history
