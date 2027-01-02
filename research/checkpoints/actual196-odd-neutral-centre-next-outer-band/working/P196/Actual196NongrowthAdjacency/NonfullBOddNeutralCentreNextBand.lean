import P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
import P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic

/-! SOURCE_ONLY_UNCOMPILED. Complete original history retained.
All new equations use the SAME actual rows and true shifted-width cuts. -/
namespace P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.NonfullBActualLowOneAncestry
open P196.Actual196NongrowthAdjacency.NonfullBGlobalPostTerminalPreimages
open P196.Actual196NongrowthAdjacency.NonfullBGlobalEarlierTripleImages
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSimultaneousShiftedCentres
open P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreFourExcluded
open P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def ForcedNeutralOuterBand (L h : Nat) (d e f g u : Nat → Nat) : Prop :=
  columnSum d L (h-2)=11 ∧
  columnSum e L (h-2)=15 ∧
  columnSum f L (h-2)=7 ∧
  columnSum g L (h-2)=13 ∧
  carry (columnSum e L) (h-2)=1 ∧
  carry (columnSum f L) (h-2)=1 ∧
  carry (columnSum g L) (h-2)=0 ∧
  columnSum u (L-1) (h-2)=3 ∧
  columnSum u (L-1) (h-3)=9 ∧
  carry (columnSum u (L-1)) (h-3)=1 ∧
  carry (columnSum u (L-1)) (h-2)=1 ∧
  carry (columnSum u (L-1)) (h-1)=0 ∧
  carry (columnSum u (L-1)) (h+2)=0 ∧
  carry (columnSum u (L-1)) (h+3)=0

theorem supplied_nonfull_B_odd_neutral_next_band
    (t L m h : Nat) (d e f g u v : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (odd : L=2*h+1)
    (eZero : columnSum e L h=0)
    (fTen : columnSum f L h=10) :
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    ForcedNeutralOuterBand L h d e f g u := by
  have retained := supplied_nonfull_B_odd_neutral_centre_fourteen
    t L m h d e f g u v history odd eZero fTen
  refine ⟨retained,?_⟩
  let D := columnSum d L
  let E := columnSum e L
  let O := columnSum f L
  let G := columnSum g L
  let U := columnSum u (L-1)
  have adE : Admissible L E := canonical_admissible _ e L history.first
  have adO : Admissible L O := canonical_admissible _ f L history.second
  have adG : Admissible L G := canonical_admissible _ g L history.third
  have adU : Admissible (L-1) U := canonical_admissible _ u (L-1) history.fourth
  have hLarge : 8≤h := by
    have := history.gap
    have := history.width_bound
    omega
  have beforeNext : h-1+1=h := by omega
  have twoNext : h-2+1=h-1 := by omega
  have threeNext : h-3+1=h-2 := by omega
  have beforeHigh : L-(h-1)=h+2 := by omega
  have twoHigh : L-(h-2)=h+3 := by omega
  have eBefore : E (h-1)=5 := retained.1.2.2.1
  have oBefore : O (h-1)=2 := retained.1.2.2.2.1
  have eLowBefore : carry E (h-1)=1 := retained.1.2.2.2.2.1
  have oLowBefore : carry O (h-1)=0 := retained.1.2.2.2.2.2.1
  have gBefore : G (h-1)=10 := retained.2.2.1
  have gLowBefore : carry G (h-1)=1 := retained.2.2.2.1
  have eMiddle : carry E h=0 := by
    have value : carry E ((h-1)+1)=0 := by
      rw [carry,eBefore,eLowBefore] <;> decide
    simpa only [beforeNext] using value
  have eAt : E h=0 := eZero
  have eNext : carry E (h+1)=0 := by
    rw [carry,eAt,eMiddle] <;> decide
  have eRight : E (h+1)=E (h-1) := by
    have value := adE.2.2.2.1 (h-1) (by omega)
    rw [show L-1-(h-1)=h+1 by omega] at value
    exact value.symm
  have eFar : carry E (h+2)=0 := by
    change carry E ((h+1)+1)=0
    rw [carry,eRight,eBefore,eNext] <;> decide
  have oMiddle : carry O h=0 := by
    have value : carry O ((h-1)+1)=0 := by
      rw [carry,oBefore,oLowBefore] <;> decide
    simpa only [beforeNext] using value
  have oAt : O h=10 := fTen
  have oNext : carry O (h+1)=1 := by
    rw [carry,oAt,oMiddle] <;> decide
  have oRight : O (h+1)=O (h-1) := by
    have value := adO.2.2.2.1 (h-1) (by omega)
    rw [show L-1-(h-1)=h+1 by omega] at value
    exact value.symm
  have oFar : carry O (h+2)=0 := by
    change carry O ((h+1)+1)=0
    rw [carry,oRight,oBefore,oNext] <;> decide
  have gMiddle : carry G h=1 := by
    have value : carry G ((h-1)+1)=1 := by
      rw [carry,gBefore,gLowBefore] <;> decide
    simpa only [beforeNext] using value
  have gAt : G h=14 := retained.2.1
  have gNext : carry G (h+1)=1 := by
    rw [carry,gAt,gMiddle] <;> decide
  have gRight : G (h+1)=G (h-1) := by
    have value := adG.2.2.2.1 (h-1) (by omega)
    rw [show L-1-(h-1)=h+1 by omega] at value
    exact value.symm
  have gFar : carry G (h+2)=1 := by
    change carry G ((h+1)+1)=1
    rw [carry,gRight,gBefore,gNext] <;> decide
  have eCell : globalPostOriginal[NgCell]
      (E (h-2)) (carry E (h-2)) (carry E (L-(h-2))) (D (h-2)) 1 0 := by
    have cell := globalPostOriginal[ng_cell] E L (h-2)
      (carry E (h-2)) (carry E (L-(h-2))) (D (h-2))
      adE (by omega) history.first_mode rfl rfl
      (history.first_columns (h-2) (by omega))
    simpa only [twoNext,beforeHigh,eLowBefore,eFar] using cell
  have eBit : carry E (h-2)≤1 :=
    carry_bounded E L adE.2.2.1 (h-2) (by omega)
  have oCell : globalPostOriginal[NgCell]
      (O (h-2)) (carry O (h-2)) (carry O (L-(h-2))) (E (h-2)) 0 0 := by
    have cell := globalPostOriginal[ng_cell] O L (h-2)
      (carry O (h-2)) (carry O (L-(h-2))) (E (h-2))
      adO (by omega) history.second_mode rfl rfl
      (history.second_columns (h-2) (by omega))
    simpa only [twoNext,beforeHigh,oLowBefore,oFar] using cell
  have oBit : carry O (h-2)≤1 :=
    carry_bounded O L adO.2.2.1 (h-2) (by omega)
  have gCell : globalPostOriginal[NgCell]
      (G (h-2)) (carry G (h-2)) (carry G (L-(h-2))) (O (h-2)) 1 1 := by
    have cell := globalPostOriginal[ng_cell] G L (h-2)
      (carry G (h-2)) (carry G (L-(h-2))) (O (h-2))
      adG (by omega) history.third_mode rfl rfl
      (history.third_columns (h-2) (by omega))
    simpa only [twoNext,beforeHigh,gLowBefore,gFar] using cell
  have gBit : carry G (h-2)≤1 :=
    carry_bounded G L adG.2.2.1 (h-2) (by omega)
  have letters : ∀ i, i<L → D i=0 ∨ D i=11 := retained.1.1.2.1.2
  have profile :
      (D (h-2)=0 ∧ E (h-2)=10 ∧ O (h-2)=5 ∧ G (h-2)=12 ∧
        carry E (h-2)=0 ∧ carry O (h-2)=0 ∧ carry G (h-2)=0) ∨
      (D (h-2)=11 ∧ E (h-2)=15 ∧ O (h-2)=7 ∧ G (h-2)=13 ∧
        carry E (h-2)=1 ∧ carry O (h-2)=1 ∧ carry G (h-2)=0) := by
    rcases eCell with ⟨eb,_,_,el,er,em⟩
    rcases oCell with ⟨ob,_,_,ol,orr,om⟩
    rcases gCell with ⟨gb,_,_,gl,gr,gm⟩
    rcases letters (h-2) (by omega) with zero | eleven
    · left
      omega
    · right
      omega
  have uChoice := retained.2.2.2.2
  have uCentre : U (h-1)=U h := by
    have value := adU.2.2.2.1 (h-1) (by omega)
    rw [show L-1-1-(h-1)=h by omega] at value
    exact value
  have uHigh : carry U (h+1)=carry U h := by
    rcases uChoice with low | high
    · rw [carry,low.1,low.2] <;> decide
    · rw [carry,high.1,high.2] <;> decide
  have uFirst := next_column_overflow_interior U (L-1) (h-1)
    (by omega) (by omega) adU.2.2.2.1 history.fourth_mode
  rw [history.fourth_columns (h-1) (by omega),gBefore,beforeNext,
    show L-1-(h-1)+1=h+2 by omega,
    show L-1-(h-1)=h+1 by omega,
    show h-1-1=h-2 by omega,uCentre,uHigh] at uFirst
  have central : U (h-2)+carry U (h-1)=3+10*carry U (h+2) := by
    rcases uChoice with low | high <;> omega
  have ordinary : carry U (h-1)=(U (h-2)+carry U (h-2))/10 := by
    have value : carry U ((h-2)+1)=(U (h-2)+carry U (h-2))/10 := by rfl
    simpa only [twoNext] using value
  have previous : carry U (h-2)=(U (h-3)+carry U (h-3))/10 := by
    have value : carry U ((h-3)+1)=(U (h-3)+carry U (h-3))/10 := by rfl
    simpa only [threeNext] using value
  have reflected : carry U (h+3)=(U (h-3)+carry U (h+2))/10 := by
    have value := (folded_carry_transition U (L-1) (h-3) (by omega) adU.2.2.2.1).2
    simpa only [show L-1-(h-3)=h+3 by omega,
      show L-1-1-(h-3)=h+2 by omega] using value
  have outer : carry U (h+4)=(U (h-4)+carry U (h+3))/10 := by
    have value := (folded_carry_transition U (L-1) (h-4) (by omega) adU.2.2.2.1).2
    simpa only [show L-1-(h-4)=h+4 by omega,
      show L-1-1-(h-4)=h+3 by omega] using value
  have uSecond := next_column_overflow_interior U (L-1) (h-2)
    (by omega) (by omega) adU.2.2.2.1 history.fourth_mode
  rw [history.fourth_columns (h-2) (by omega),twoNext,
    show L-1-(h-2)+1=h+3 by omega,
    show L-1-(h-2)=h+2 by omega,
    show h-2-1=h-3 by omega] at uSecond
  have uThird := next_column_overflow_interior U (L-1) (h-3)
    (by omega) (by omega) adU.2.2.2.1 history.fourth_mode
  rw [history.fourth_columns (h-3) (by omega),threeNext,
    show L-1-(h-3)+1=h+4 by omega,
    show L-1-(h-3)=h+3 by omega,
    show h-3-1=h-4 by omega] at uThird
  rcases profile with zero | eleven
  · exfalso
    rcases zero with ⟨dZero,eTen,oFive,gTwelve,eLowTwo,oLowTwo,gLowTwo⟩
    have eRightTwo : E (h+2)=E (h-2) := by
      have value := adE.2.2.2.1 (h-2) (by omega)
      rw [show L-1-(h-2)=h+2 by omega] at value
      exact value.symm
    have eFarTwo : carry E (h+3)=1 := by
      change carry E ((h+2)+1)=1
      rw [carry,eRightTwo,eTen,eFar] <;> decide
    have oRightTwo : O (h+2)=O (h-2) := by
      have value := adO.2.2.2.1 (h-2) (by omega)
      rw [show L-1-(h-2)=h+2 by omega] at value
      exact value.symm
    have oFarTwo : carry O (h+3)=0 := by
      change carry O ((h+2)+1)=0
      rw [carry,oRightTwo,oFive,oFar] <;> decide
    have gRightTwo : G (h+2)=G (h-2) := by
      have value := adG.2.2.2.1 (h-2) (by omega)
      rw [show L-1-(h-2)=h+2 by omega] at value
      exact value.symm
    have gFarTwo : carry G (h+3)=1 := by
      change carry G ((h+2)+1)=1
      rw [carry,gRightTwo,gTwelve,gFar] <;> decide
    have eThird : globalPostOriginal[NgCell]
        (E (h-3)) (carry E (h-3)) (carry E (L-(h-3))) (D (h-3)) 0 1 := by
      have cell := globalPostOriginal[ng_cell] E L (h-3)
        (carry E (h-3)) (carry E (L-(h-3))) (D (h-3))
        adE (by omega) history.first_mode rfl rfl
        (history.first_columns (h-3) (by omega))
      simpa only [threeNext,twoHigh,eLowTwo,eFarTwo] using cell
    have eBitThree : carry E (h-3)≤1 :=
      carry_bounded E L adE.2.2.1 (h-3) (by omega)
    have oThird : globalPostOriginal[NgCell]
        (O (h-3)) (carry O (h-3)) (carry O (L-(h-3))) (E (h-3)) 0 0 := by
      have cell := globalPostOriginal[ng_cell] O L (h-3)
        (carry O (h-3)) (carry O (L-(h-3))) (E (h-3))
        adO (by omega) history.second_mode rfl rfl
        (history.second_columns (h-3) (by omega))
      simpa only [threeNext,twoHigh,oLowTwo,oFarTwo] using cell
    have oBitThree : carry O (h-3)≤1 :=
      carry_bounded O L adO.2.2.1 (h-3) (by omega)
    have gThird : globalPostOriginal[NgCell]
        (G (h-3)) (carry G (h-3)) (carry G (L-(h-3))) (O (h-3)) 0 1 := by
      have cell := globalPostOriginal[ng_cell] G L (h-3)
        (carry G (h-3)) (carry G (L-(h-3))) (O (h-3))
        adG (by omega) history.third_mode rfl rfl
        (history.third_columns (h-3) (by omega))
      simpa only [threeNext,twoHigh,gLowTwo,gFarTwo] using cell
    have gBitThree : carry G (h-3)≤1 :=
      carry_bounded G L adG.2.2.1 (h-3) (by omega)
    have gZero : G (h-3)=0 := by
      rcases eThird with ⟨eb,_,_,el,er,em⟩
      rcases oThird with ⟨ob,_,_,ol,orr,om⟩
      rcases gThird with ⟨gb,_,_,gl,gr,gm⟩
      rcases letters (h-3) (by omega) with dz | de <;> omega
    rw [gTwelve] at uSecond
    rw [gZero] at uThird
    exact twelve_followed_zero_impossible
      (U (h-2)) (U (h-3)) (U (h-4))
      (carry U (h-2)) (carry U (h-1)) (carry U (h-3))
      (carry U (h+2)) (carry U (h+3)) (carry U (h+4))
      (carry_bounded U (L-1) adU.2.2.1 (h-2) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h-1) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h-3) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h+2) (by omega))
      central ordinary previous reflected outer uSecond
      (by simpa only [Nat.zero_add] using uThird)
  · rcases eleven with ⟨dEleven,eFifteen,oSeven,gThirteen,eLowTwo,oLowTwo,gLowTwo⟩
    rw [gThirteen] at uSecond
    have forced := thirteen_forces_opposite_nine
      (U (h-2)) (U (h-3)) (carry U (h-2)) (carry U (h-1))
      (carry U (h-3)) (carry U (h+2)) (carry U (h+3))
      (adU.2.2.1 (h-3) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h-2) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h-1) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h-3) (by omega))
      (carry_bounded U (L-1) adU.2.2.1 (h+2) (by omega))
      central ordinary previous reflected uSecond
    rcases forced with ⟨uThree,uNine,uLowTwo,uLowOne,uLowThree,uFarTwo,uFarThree⟩
    change D (h-2)=11 ∧ E (h-2)=15 ∧ O (h-2)=7 ∧ G (h-2)=13 ∧
      carry E (h-2)=1 ∧ carry O (h-2)=1 ∧ carry G (h-2)=0 ∧
      U (h-2)=3 ∧ U (h-3)=9 ∧ carry U (h-3)=1 ∧ carry U (h-2)=1 ∧
      carry U (h-1)=0 ∧ carry U (h+2)=0 ∧ carry U (h+3)=0
    exact ⟨dEleven,eFifteen,oSeven,gThirteen,eLowTwo,oLowTwo,gLowTwo,
      uThree,uNine,uLowThree,uLowTwo,uLowOne,uFarTwo,uFarThree⟩

theorem supplied_nonfull_B_same_shifted_centres_next_band
    (t L m J b n C A D : Nat)
    (d e f g u v e6 e7 e8 q ee ff gg : Nat → Nat)
    (history : NonfullBActualHistory t L m d e f g u v)
    (earlier : NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q)
    (oldest : LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg) :
    (((((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    NineSeventeenOneEarlier (t-5) (L-2) J v e6 e7 e8 q ∧
    Canonical (orbit 196 (t-6)) e6 (L-2) ∧
    Canonical (orbit 196 (t-7)) e7 (L-2) ∧
    Canonical (orbit 196 (t-8)) e8 (L-2) ∧
    Canonical (orbit 196 (t-9)) q J ∧
    FullColumnImage (L-2) (columnSum e6 (L-2)) (columnSum v (L-2)) ∧
    FullColumnImage (L-2) (columnSum e7 (L-2)) (columnSum e6 (L-2)) ∧
    FullColumnImage (L-2) (columnSum e8 (L-2)) (columnSum e7 (L-2)) ∧
    FullColumnImage J (columnSum q J) (columnSum e8 (L-2))) ∧
    LargeEighteenEarlier ((t-5)-4) J b n C A D q ee ff gg ∧
    Canonical (orbit 196 (t-10)) ee J ∧
    Canonical (orbit 196 (t-11)) ff J ∧
    Canonical (orbit 196 (t-12)) gg J ∧
    FullColumnImage J (columnSum ee J) (columnSum q J) ∧
    FullColumnImage J (columnSum ff J) (columnSum ee J) ∧
    FullColumnImage J (columnSum gg J) (columnSum ff J)) ∧
    SimultaneousCentreData L J d e f g u v e6 e7 e8 q ee ff gg) ∧
    ∀ h, L=2*h+1 → columnSum e L h=0 → columnSum f L h=10 →
    (((NonfullBActualHistory t L m d e f g u v ∧
    (columnSum d L 0=11 ∧
      ∀ i, i<L → columnSum d L i=0 ∨ columnSum d L i=11) ∧
    FullColumnImage L (columnSum e L) (columnSum d L) ∧
    FullColumnImage L (columnSum f L) (columnSum e L) ∧
    FullColumnImage L (columnSum g L) (columnSum f L) ∧
    FullColumnImage (L-1) (columnSum u (L-1)) (columnSum g L) ∧
    FullColumnImage (L-2) (columnSum v (L-2)) (columnSum u (L-1)) ∧
    (∀ i, i<L →
      (columnSum d L i=0 ∧
        (columnSum e L i=0 ∨ columnSum e L i=9 ∨ columnSum e L i=10)) ∨
      (columnSum d L i=11 ∧
        (columnSum e L i=5 ∨ columnSum e L i=15))) ∧
    (∀ i, i+1<L →
      carry (columnSum e L) i=0 →
      carry (columnSum e L) (L-i)=0 →
      carry (columnSum f L) i=0 →
      carry (columnSum f L) (L-i)=1 →
      columnSum d L i=11 ∨ columnSum d L (i+1)=11)) ∧
    columnSum d L (h-1)=11 ∧
    columnSum e L (h-1)=5 ∧
    columnSum f L (h-1)=2 ∧
    carry (columnSum e L) (h-1)=1 ∧
    carry (columnSum f L) (h-1)=0 ∧
    ((columnSum g L h=4 ∧ columnSum g L (h-1)=11 ∧
        carry (columnSum g L) (h-1)=0 ∧
        ((columnSum u (L-1) h=2 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=11 ∧ carry (columnSum u (L-1)) h=1))) ∨
     (columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
        carry (columnSum g L) (h-1)=1 ∧
        ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
         (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))))) ∧
    columnSum g L h=14 ∧ columnSum g L (h-1)=10 ∧
    carry (columnSum g L) (h-1)=1 ∧
    ((columnSum u (L-1) h=7 ∧ carry (columnSum u (L-1)) h=0) ∨
     (columnSum u (L-1) h=16 ∧ carry (columnSum u (L-1)) h=1))) ∧
    L-1=2*h ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-2)=columnSum g L (h-2) ∧
    nextColumns (columnSum u (L-1)) (L-1) (h-1)=columnSum g L (h-1) ∧
    columnSum g L (h-2)+
        10*(carry (columnSum u (L-1)) (h-1)+carry (columnSum u (L-1)) (h+3)) =
      columnSum u (L-1) (h-2)+columnSum u (L-1) (h-3)+
        carry (columnSum u (L-1)) (h-2)+carry (columnSum u (L-1)) (h+2)) ∧
    ∀ h, L=2*h+1 → columnSum e L h=0 → columnSum f L h=10 →
      ForcedNeutralOuterBand L h d e f g u := by
  have retained := supplied_nonfull_B_same_shifted_centres_refined
    t L m J b n C A D d e f g u v e6 e7 e8 q ee ff gg history earlier oldest
  refine ⟨retained,?_⟩
  intro h odd eZero fTen
  exact (supplied_nonfull_B_odd_neutral_next_band
    t L m h d e f g u v history odd eZero fTen).2

end P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.ForcedNeutralOuterBand
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_odd_neutral_next_band
#print axioms P196.Actual196NongrowthAdjacency.NonfullBOddNeutralCentreNextBand.supplied_nonfull_B_same_shifted_centres_next_band
