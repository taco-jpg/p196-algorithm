import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory
import P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole original SevenEarlierHistory first and the identical
p/q/r/s/M/a witnesses. Accepted Native146 removes only a=0.
The surviving original fourth predecessor is [10,14,15,9,2,9]. -/
namespace P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSelectedSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSevenHistory
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SelectedSevenEarlierHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  SevenEarlierHistory t W d ∧
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ 4≤t ∧ 7≤W ∧
  wordPrefix (columnSum d W) 6=[10,12,12,9,3,7] ∧
  ∃ p q r s : Nat → Nat, ∃ M a : Nat,
    Canonical (orbit 196 (t-1)) p W ∧
    Canonical (orbit 196 (t-2)) q W ∧
    Canonical (orbit 196 (t-3)) r W ∧
    Canonical (orbit 196 (t-4)) s M ∧
    Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
    Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
    6≤M ∧ M+1=W ∧ a≤1 ∧
    carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
    carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
    nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
    nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
    (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
    (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
    (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
    (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
    wordPrefix (columnSum p W) 6=[5,6,6,4,11,13] ∧
    wordPrefix (columnSum q W) 6=[2,13,2,12,5,6] ∧
    wordPrefix (columnSum r W) 6=[1,6,11,5,12,12] ∧
    wordPrefix (columnSum s M) 6=[10,5+9*a,15,9,2,9] ∧
    carry (columnSum p W) 6=1 ∧ carry (columnSum p W) (W-6)=0 ∧
    carry (columnSum q W) 6=0 ∧ carry (columnSum q W) (W-6)=1 ∧
    carry (columnSum r W) 6=1 ∧ carry (columnSum r W) (W-6)=1 ∧
    [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
      carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
      carry (columnSum s M) 6]=[0,1,a,1,1,0,0] ∧
    [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
      carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
      carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,a,1,0,0,1,1] ∧
    a=1 ∧ wordPrefix (columnSum s M) 6=[10,14,15,9,2,9]

theorem refine_seven_earlier_history
    (t W : Nat) (d : Nat → Nat) (earlier : SevenEarlierHistory t W d) :
    SelectedSevenEarlierHistory t W d := by
  have retained := earlier
  rcases retained with ⟨can,room,clock,wide,word,p,q,r,s,M,a,
    canP,canQ,canR,canS,adP,adQ,adR,adS,roomM,widthM,aBound,
    modeP,modeQ,modeR,modeS,widthP,widthQ,widthR,widthS,
    mapP,mapQ,mapR,mapS,wordP,wordQ,wordR,wordS,
    pL6,pH6,qL6,qH6,rL6,rH6,lowS,highS⟩
  have aOne : a=1 := by
    have notZero : a≠0 := by
      intro zero
      have firstFive := congrArg (fun xs : List Nat => xs.take 5) wordS
      change wordPrefix (columnSum s M) 5=[10,5+9*a,15,9,2] at firstFive
      have forbidden : wordPrefix (columnSum s M) 5=[10,5,15,9,2] := by
        simpa only [zero,Nat.mul_zero,Nat.add_zero] using firstFive
      exact actual_ten_five_fifteen_nine_two_impossible
        (t-4) M s roomM canS forbidden
    omega
  have selected : wordPrefix (columnSum s M) 6=[10,14,15,9,2,9] := by
    simpa only [aOne] using wordS
  exact ⟨earlier,can,room,clock,wide,word,p,q,r,s,M,a,
    canP,canQ,canR,canS,adP,adQ,adR,adS,roomM,widthM,aBound,
    modeP,modeQ,modeR,modeS,widthP,widthQ,widthR,widthS,
    mapP,mapQ,mapR,mapS,wordP,wordQ,wordR,wordS,
    pL6,pH6,qL6,qH6,rL6,rH6,lowS,highS,aOne,selected⟩

theorem actual_ten_twelve_twelve_nine_three_selected_seven_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,12,12,9,3,7]) :
    SelectedSevenEarlierHistory t W d := by
  exact refine_seven_earlier_history t W d
    (actual_ten_twelve_twelve_nine_three_seven_history t W d room can word)

#print axioms refine_seven_earlier_history
#print axioms actual_ten_twelve_twelve_nine_three_selected_seven_history
end P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSelectedSevenHistory
