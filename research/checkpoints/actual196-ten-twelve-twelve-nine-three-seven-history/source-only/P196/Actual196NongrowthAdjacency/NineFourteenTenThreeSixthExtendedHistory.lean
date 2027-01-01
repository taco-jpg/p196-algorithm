import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory
import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory

/-! SOURCE_ONLY_UNCOMPILED. The complete previous bit-restricted history
is retained first. Only its SAME b=1 terminal row gets the new four edges. -/
namespace P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthExtendedHistory
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ExtendedThreeSixthHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  BoundedThreeSixthEarlierHistory t W u d ∧
  ThreeSixthEarlierHistory t W u d ∧
  OriginalThreeHistory t W d ∧
    Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u] ∧
    16≤t ∧ 10≤W ∧
    ∃ p q r s : Nat → Nat, ∃ M b v n : Nat,
      Canonical (orbit 196 (t-1)) p W ∧
      Canonical (orbit 196 (t-2)) q W ∧
      Canonical (orbit 196 (t-3)) r W ∧
      Canonical (orbit 196 (t-4)) s M ∧
      Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
      9≤M ∧ M+1=W ∧ b≤1 ∧ v≤1 ∧ v≤u ∧ n≤1 ∧ (u=0 → n=1) ∧
      carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
      carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
      nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
      nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,
        columnSum p W 3,columnSum p W 4,columnSum p W 5]=[4,17,4,11,14,14-10*u] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,
        columnSum q W 3,columnSum q W 4,columnSum q W 5]=[2,8,12,5,7,7-5*u] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,
        columnSum r W 3,columnSum r W 4,columnSum r W 5]=[1,4,6,2,13,13-3*u] ∧
      [columnSum s M 0,columnSum s M 1,columnSum s M 2,
        columnSum s M 3,columnSum s M 4,columnSum s M 5]=[10,3+9*b,12,9,3,9-2*u+9*v] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4,carry (columnSum p W) 5,
        carry (columnSum p W) 6]=[0,0,1,0,1,1,1-u] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),carry (columnSum p W) (W-2),
        carry (columnSum p W) (W-3),carry (columnSum p W) (W-4),
        carry (columnSum p W) (W-5),carry (columnSum p W) (W-6)]=[0,1,0,1,1,1-u,u] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4,carry (columnSum q W) 5,
        carry (columnSum q W) 6]=[0,0,0,1,0,0,0] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3),carry (columnSum q W) (W-4),
        carry (columnSum q W) (W-5),carry (columnSum q W) (W-6)]=[0,0,1,0,0,0,0] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4,carry (columnSum r W) 5,
        carry (columnSum r W) 6]=[0,0,0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),
        carry (columnSum r W) (W-3),carry (columnSum r W) (W-4),
        carry (columnSum r W) (W-5),carry (columnSum r W) (W-6)]=[0,0,0,0,1,1,u] ∧
      [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
        carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
        carry (columnSum s M) 6]=[0,1,b,1,1,0,v] ∧
      [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
        carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
        carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,b,1,0,0,1-u+v,n] ∧
      (b=1 → u=1 ∧ v=0) ∧
      (b=1 → SevenEarlierHistory (t-4) M s)

theorem refine_supplied_extended_three_sixth_history
    (t W u : Nat) (d : Nat → Nat) (history : BoundedThreeSixthEarlierHistory t W u d) :
    ExtendedThreeSixthHistory t W u d := by
  have retained := history
  obtain ⟨priorThree,original,can,room,hu,word,clock16,wide,
    p,q,r,s,M,b,v,n,
    canP,canQ,canR,canS,adP,adQ,adR,adS,
    roomM,sameM,bBound,vBound,vLe,nBound,zeroN,modeP,
    modeQ,modeR,modeS,widthP,widthQ,widthR,widthS,mapP,
    mapQ,mapR,mapS,wordP,wordQ,wordR,wordS,lowP,
    highP,lowQ,highQ,lowR,highR,lowS,highS,correlation⟩ := history
  have extension : b=1 → SevenEarlierHistory (t-4) M s := by
    intro bOne
    obtain ⟨uOne,vZero⟩ := correlation bOne
    have terminal := wordS
    rw [bOne,uOne,vZero] at terminal
    change wordPrefix (columnSum s M) 6=[10,12,12,9,3,7] at terminal
    exact actual_ten_twelve_twelve_nine_three_seven_history
      (t-4) M s (by omega) canS terminal
  exact ⟨retained,priorThree,original,can,room,hu,word,clock16,wide,
    p,q,r,s,M,b,v,n,
    canP,canQ,canR,canS,adP,adQ,adR,adS,
    roomM,sameM,bBound,vBound,vLe,nBound,zeroN,modeP,
    modeQ,modeR,modeS,widthP,widthQ,widthR,widthS,mapP,
    mapQ,mapR,mapS,wordP,wordQ,wordR,wordS,lowP,
    highP,lowQ,highQ,lowR,highR,lowS,highS,correlation,extension⟩

theorem actual_nine_fourteen_ten_three_sixth_extended_history
    (t W u : Nat) (d : Nat → Nat) (room : 6≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u]) :
    ExtendedThreeSixthHistory t W u d := by
  exact refine_supplied_extended_three_sixth_history t W u d
    (actual_nine_fourteen_ten_three_sixth_bounded_history t W u d room hu can word)

theorem extended_three_sixth_history_forget
    (t W u : Nat) (d : Nat → Nat) (history : ExtendedThreeSixthHistory t W u d) :
    BoundedThreeSixthEarlierHistory t W u d := by
  exact history.1

#print axioms refine_supplied_extended_three_sixth_history
#print axioms actual_nine_fourteen_ten_three_sixth_extended_history
#print axioms extended_three_sixth_history_forget
end P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthExtendedHistory
