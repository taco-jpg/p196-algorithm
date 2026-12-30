import P196.Actual196C2BOneHFourteenHistory
import P196.Actual196C2BOneHFourteenObstruction

/-!
The whole actual H14 exclusion is applied to the SAME retained B1 nongrowing
history. The old records and every selected word, map, width, time and bit
remain. Only the selected inner-b0 source receives the new sixth value nine.
The other inner bit and the original outer growing mode remain unchanged.
Original-history prerequisites retain their existing pending native custody.
-/
namespace Actual196C2BOneHFourteenExcludedHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor

open Actual196C2BOneHFourteenHistory
open Actual196C2BOneHFourteenObstruction

set_option autoImplicit false
set_option Elab.async false

def FixedLowNineGrowingSource
    (t L j n : Nat) (d p q u : Nat → Nat) : Prop :=
  FixedLowFourteenGrowingSource t L j n d p q u ∧
  ∃ e K a b, Canonical (orbit 196 (t-1-1-1-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum u L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    (b=0 →
      FixedLowerFourteenIncoming (t-1-1-1-1) K e ∧
      FixedLowerSixthCases
        (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
        (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
        (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
        (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
        n (columnSum d L 5) ∧
      OuterReturnSixthCases j n (columnSum d L 5) ∧
      (columnSum e K 5=9 → j=0) ∧
      (j=1 → columnSum e K 5=14 ∧
        DecimalDigits.carry (columnSum u L) (L-6)=1) ∧
      j=0 ∧ (columnSum d L 5=1 ∨ columnSum d L 5=2) ∧
      columnSum e K 5=9)

def FixedLowReturnNineHistory (t L j n : Nat) (d : Nat → Nat) : Prop :=
  FixedLowReturnFourteenHistory t L j n d ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowNineGrowingSource t L j n d p q u

def BOneNongrowingUpperFixedReturnNine
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperFixedReturnFourteen t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnLowerHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnOuterHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnBitZeroHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnFourteenHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnNineHistory (t-1) K j n e)

def BOneNongrowingFixedReturnNineEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingFixedReturnFourteenEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFixedReturn (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnLower (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnOuter (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnBitZero (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnFourteen (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnNine (t-2) L j c n f

def BOneFixedReturnNineHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFixedReturnFourteenHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnLowerEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnOuterEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnBitZeroEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnFourteenEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnNineEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

private theorem refine_low_nine_growing_source
    (t L j n : Nat) (d p q u : Nat → Nat)
    (old : FixedLowFourteenGrowingSource t L j n d p q u) :
    FixedLowNineGrowingSource t L j n d p q u := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcoupled⟩ := old
  refine ⟨hSaved,e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hIncoming,hCases,hCut,hzero,hone,hj0,hfifth⟩ := hcoupled hb0
  have hPreH : wordPrefix (columnSum e K) 5=[10,4,7,7,9] := by
    simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hpre
  have hnot14 : columnSum e K 5=14 → False := by
    intro h14
    have hpre6 : wordPrefix (columnSum e K) 6=[10,4,7,7,9,14] := by
      change wordPrefix (columnSum e K) 5++[columnSum e K 5]=[10,4,7,7,9,14]
      rw [hPreH,h14]
    exact actual_ten_four_seven_seven_nine_fourteen_impossible
      (t-1-1-1-1) K e (by omega) he hpre6
  have hvalue : columnSum e K 5=9 := by
    obtain ⟨_hh,_ha,_hb,_hk,_hn,hcase⟩ := hCases
    rcases hcase with h9 | h14a | h14b | h14c
    · exact h9.1
    · exact False.elim (hnot14 h14a.1)
    · exact False.elim (hnot14 h14b.1)
    · exact False.elim (hnot14 h14c.1)
  exact ⟨hIncoming,hCases,hCut,hzero,hone,hj0,hfifth,hvalue⟩

private theorem refine_low_nine_history
    (t L j n : Nat) (d : Nat → Nat)
    (old : FixedLowReturnFourteenHistory t L j n d) :
    FixedLowReturnNineHistory t L j n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  exact ⟨hSaved,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    refine_low_nine_growing_source t L j n d p q u hGrowing⟩

private theorem refine_upper_nine_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingUpperFixedReturnFourteen t L j c n d) :
    BOneNongrowingUpperFixedReturnNine t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen⟩ := old
  refine ⟨hSaved,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen,?_⟩
  intro hb1
  exact refine_low_nine_history (t-1) K j n e (hFourteen hb1)

private theorem refine_earlier_nine_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingFixedReturnFourteenEarlierHistory t L j c n d) :
    BOneNongrowingFixedReturnNineEarlierHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen⟩ := old
  exact ⟨hSaved,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen,refine_upper_nine_history (t-2) L j c n f hUpperFourteen⟩

theorem refine_bone_fixed_return_nine_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFixedReturnFourteenHistory t L j c n d) :
    BOneFixedReturnNineHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hSaved,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with
    ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen,
      refine_earlier_nine_history (t-1) K j c n e hfourteen⟩
  · exact Or.inr hg

theorem bone_fixed_return_nine_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFixedReturnNineHistory t L j c n d) :
    BOneFixedReturnFourteenHistory t L j c n d :=
  history.1

#print axioms refine_bone_fixed_return_nine_history
#print axioms bone_fixed_return_nine_preserves_history

end Actual196C2BOneHFourteenExcludedHistory
