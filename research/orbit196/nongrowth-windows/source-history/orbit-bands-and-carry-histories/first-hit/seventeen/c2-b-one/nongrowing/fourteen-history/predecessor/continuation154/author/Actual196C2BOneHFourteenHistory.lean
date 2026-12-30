import P196.Actual196C2BOneFixedReturnBitZero
import P196.Actual196C2BOneHFourteenPredecessor

/-!
The complete retained B1 nongrowing history is refined on its existing
H-sixth14 subcase. The SAME previously selected H and growing source remain:
the source bits are p=1,r=s=0, its prefix is [9,14,11,5,4,9], its width is
at least12, and its lower-sixth/reverse-fifth/reverse-sixth are0/1/1.
Every former existential field, original branch and old history is retained.
The standalone actual result is independent of unresolved841e; this
history module deliberately retains its older pending imports and cannot
be treated as accepted merely because the new standalone core is checked.
No original premise or mode is strengthened.
-/
namespace Actual196C2BOneHFourteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FixedLowerFourteenIncoming (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K p r s, Canonical (orbit 196 (t-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧ r<2 ∧ s<2 ∧
    wordPrefix (columnSum e K) 5=[9,14,2+9*p,5+9*r,4+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=0 ∧
    DecimalDigits.carry (columnSum e K) 2=1 ∧
    DecimalDigits.carry (columnSum e K) 3=p ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-2)=p ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    columnSum d L 5≤14 ∧
    (columnSum d L 5=14 →
      p=1 ∧ r=0 ∧ s=0 ∧ SameFixedLowerFourteenPredecessor t L d e K)

theorem refine_fixed_lower_fourteen_incoming
    (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,4,7,7,9])
    (old : FixedLowerGrowingIncoming t L d) :
    FixedLowerFourteenIncoming t L d := by
  obtain ⟨e,K,p,r,s,he,hK,hKL,hw,hmap,hg,hpbit,hrbit,hsbit,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hbound⟩ := old
  refine ⟨e,K,p,r,s,he,hK,hKL,hw,hmap,hg,hpbit,hrbit,hsbit,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hbound,?_⟩
  intro h14
  have hprefix : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14] := by
    change wordPrefix (columnSum d L) 5 ++ [columnSum d L 5]=[10,4,7,7,9,14]
    rw [hp,h14]
  have hnew := actual_fixed_lower_fourteen_same_predecessor
    t L K d e (by omega) (by omega) hd he hw hmap hprefix
  have hsaved := hnew
  obtain ⟨_hd,_he,_hK12,_hL13,_ht,_hKL,_hw,_hmap,_hg,hSix,_hl6,_hr5,_hr6⟩ := hnew
  have ho2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpre
  have ho3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpre
  have ho4 := congrArg (fun xs : List Nat => xs.getD 4 0) hpre
  have hn2 := congrArg (fun xs : List Nat => xs.getD 2 0) hSix
  have hn3 := congrArg (fun xs : List Nat => xs.getD 3 0) hSix
  have hn4 := congrArg (fun xs : List Nat => xs.getD 4 0) hSix
  change columnSum e K 2=2+9*p at ho2
  change columnSum e K 3=5+9*r at ho3
  change columnSum e K 4=4+9*s at ho4
  change columnSum e K 2=11 at hn2
  change columnSum e K 3=5 at hn3
  change columnSum e K 4=4 at hn4
  exact ⟨by omega,by omega,by omega,hsaved⟩

theorem fixed_lower_fourteen_preserves_incoming
    (t L : Nat) (d : Nat → Nat)
    (history : FixedLowerFourteenIncoming t L d) :
    FixedLowerGrowingIncoming t L d := by
  obtain ⟨e,K,p,r,s,he,hK,hKL,hw,hmap,hg,hpbit,hrbit,hsbit,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hbound,_hnew⟩ := history
  exact ⟨e,K,p,r,s,he,hK,hKL,hw,hmap,hg,hpbit,hrbit,hsbit,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hbound⟩

def FixedLowFourteenGrowingSource
    (t L j n : Nat) (d p q u : Nat → Nat) : Prop :=
  FixedLowBitZeroGrowingSource t L j n d p q u ∧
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
      j=0 ∧ (columnSum d L 5=1 ∨ columnSum d L 5=2))

def FixedLowReturnFourteenHistory (t L j n : Nat) (d : Nat → Nat) : Prop :=
  FixedLowReturnBitZeroHistory t L j n d ∧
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
    FixedLowFourteenGrowingSource t L j n d p q u

def BOneNongrowingUpperFixedReturnFourteen
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperFixedReturnBitZero t L j c n d ∧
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
    (b=1 → FixedLowReturnFourteenHistory (t-1) K j n e)

def BOneNongrowingFixedReturnFourteenEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingFixedReturnBitZeroEarlierHistory t L j c n d ∧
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
    BOneNongrowingUpperFixedReturnFourteen (t-2) L j c n f

def BOneFixedReturnFourteenHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFixedReturnBitZeroHistory t L j c n d ∧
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
      BOneNongrowingFixedReturnFourteenEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

private theorem refine_low_fourteen_growing_source
    (t L j n : Nat) (d p q u : Nat → Nat)
    (old : FixedLowBitZeroGrowingSource t L j n d p q u) :
    FixedLowFourteenGrowingSource t L j n d p q u := by
  have hSaved := old
  obtain ⟨e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcoupled⟩ := old
  refine ⟨hSaved,e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hIncoming,hCases,hCut,hzero,hone,hj0,hfifth⟩ := hcoupled hb0
  have hPreH : wordPrefix (columnSum e K) 5=[10,4,7,7,9] := by
    simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hpre
  exact ⟨refine_fixed_lower_fourteen_incoming
    (t-1-1-1-1) K e he hPreH hIncoming,
    hCases,hCut,hzero,hone,hj0,hfifth⟩

private theorem refine_low_fourteen_history
    (t L j n : Nat) (d : Nat → Nat)
    (old : FixedLowReturnBitZeroHistory t L j n d) :
    FixedLowReturnFourteenHistory t L j n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  exact ⟨hSaved,hd,hL,hn,hprefix,ht,p,q,u,hP,hT,hU,hP4,hPr4,hPr5,
    hT4,hTr4,hTr5,hU4,hUr4,hUr5,
    refine_low_fourteen_growing_source t L j n d p q u hGrowing⟩

private theorem refine_upper_fourteen_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingUpperFixedReturnBitZero t L j c n d) :
    BOneNongrowingUpperFixedReturnFourteen t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero⟩ := old
  refine ⟨hSaved,e,K,a,b,r,s,z,he,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,?_⟩
  intro hb1
  exact refine_low_fourteen_history (t-1) K j n e (hBitZero hb1)

private theorem refine_earlier_fourteen_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingFixedReturnBitZeroEarlierHistory t L j c n d) :
    BOneNongrowingFixedReturnFourteenEarlierHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero⟩ := old
  exact ⟨hSaved,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    refine_upper_fourteen_history (t-2) L j c n f hUpperBitZero⟩

theorem refine_bone_fixed_return_fourteen_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFixedReturnBitZeroHistory t L j c n d) :
    BOneFixedReturnFourteenHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hSaved,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,
      refine_earlier_fourteen_history (t-1) K j c n e hbitzero⟩
  · exact Or.inr hg

theorem bone_fixed_return_fourteen_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFixedReturnFourteenHistory t L j c n d) :
    BOneFixedReturnBitZeroHistory t L j c n d :=
  history.1

#print axioms refine_fixed_lower_fourteen_incoming
#print axioms fixed_lower_fourteen_preserves_incoming
#print axioms refine_bone_fixed_return_fourteen_history
#print axioms bone_fixed_return_fourteen_preserves_history

end Actual196C2BOneHFourteenHistory
