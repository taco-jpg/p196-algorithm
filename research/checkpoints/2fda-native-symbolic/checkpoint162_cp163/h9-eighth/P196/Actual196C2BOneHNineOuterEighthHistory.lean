import P196.Actual196C2BOneHNineOuterSeventhHistory
import P196.Actual196C2BOneHNineZeroReturnEighthCoupling

/-!
Retain every current outer-seventh history as a complete field.
Only its SAME selected H9 witnesses gain the eighth-column restriction.
The nongrowing case keeps all maps; the original competing mode remains.
No entrance premise is added.
-/
namespace Actual196C2BOneHNineOuterEighthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor Actual196C2BOneHFourteenHistory
open Actual196C2BOneHFourteenExcludedHistory
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneInnerNineSeventhHistory
open Actual196C2BOneHNineOuterSeventhCoupling
open Actual196C2BOneHNineOuterSeventhHistory
open Actual196C2BOneHNineZeroReturnEighthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SameHNineEighthPredecessorCoupling
    (t K L M k : Nat) (h : Nat → Nat)
    (U Q P F A E D S : Nat → Nat) : Prop :=
  SameHNineOuterPredecessorCoupling t K L M k h U Q P F A E D S ∧
  ∃ r T a b s, Canonical (orbit 196 (t-1)) r T ∧
    9≤T ∧ T+1=K ∧
    nextWidth (columnSum r T) T=K ∧
    (∀ i, i<K → nextColumns (columnSum r T) T i=columnSum h K i) ∧
    DecimalDigits.carry (columnSum r T) T=1 ∧ a<2 ∧ b<2 ∧ s<2 ∧
    wordPrefix (columnSum r T) 5=[9,14,2+9*a,5+9*b,4+9*s] ∧
    DecimalDigits.carry (columnSum r T) 1=0 ∧
    DecimalDigits.carry (columnSum r T) 2=1 ∧
    DecimalDigits.carry (columnSum r T) 3=a ∧
    DecimalDigits.carry (columnSum r T) 4=b ∧
    DecimalDigits.carry (columnSum r T) 5=s ∧
    DecimalDigits.carry (columnSum r T) (T-1)=1 ∧
    DecimalDigits.carry (columnSum r T) (T-2)=a ∧
    DecimalDigits.carry (columnSum r T) (T-3)=b ∧
    DecimalDigits.carry (columnSum r T) (T-4)=s ∧
    columnSum h K 5≤14 ∧
    (columnSum h K 5=14 →
      a=1 ∧ b=0 ∧ s=0 ∧ SameFixedLowerFourteenPredecessor t K h r T) ∧
    HNineOuterEighthRestriction T K L M s k
      (columnSum r T) (columnSum h K) U Q P F A E D S

def FixedLowNineEighthSource
    (t L j n : Nat) (d p q u : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat) : Prop :=
  FixedLowNineOuterSeventhSource t L j n d p q u M A E D S ∧
  FixedLowNineGrowingSource t L j n d p q u ∧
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
      columnSum e K 5=9 ∧
      SameHNineEighthPredecessorCoupling (t-1-1-1-1) K L M
        (DecimalDigits.carry (columnSum p L) (L-6)) e
        (columnSum u L) (columnSum q L) (columnSum p L) (columnSum d L)
        A E D S)

def FixedLowReturnNineEighthHistory
    (t L j n : Nat) (d : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat) : Prop :=
  FixedLowReturnNineOuterSeventhHistory t L j n d M A E D S ∧
  FixedLowReturnNineHistory t L j n d ∧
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
    FixedLowNineEighthSource t L j n d p q u M A E D S

def BOneNongrowingUpperNineEighth
    (t L j c n : Nat) (d : Nat → Nat) (E D S : Nat → Nat) : Prop :=
  BOneNongrowingUpperNineOuterSeventh t L j c n d E D S ∧
  BOneNongrowingUpperFixedReturnNine t L j c n d ∧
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
    (b=1 → FixedLowReturnNineHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnNineEighthHistory (t-1) K j n e L
      (columnSum d L) E D S)

def BOneNongrowingNineEighthEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) (S : Nat → Nat) : Prop :=
  BOneNongrowingNineOuterSeventhEarlierHistory t L j c n d S ∧
  BOneNongrowingFixedReturnNineEarlierHistory t L j c n d ∧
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
    BOneNongrowingUpperFixedReturnNine (t-2) L j c n f ∧
    BOneNongrowingUpperNineEighth (t-2) L j c n f
      (columnSum e L) (columnSum d L) S

def BOneNineEighthHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNineOuterSeventhHistory t L j c n d ∧
  BOneFixedReturnNineHistory t L j c n d ∧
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
      BOneNongrowingFixedReturnNineEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingNineEighthEarlierHistory (t-1) K j c n e (columnSum d L)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

private theorem refine_same_hnine_eighth
    (t K L M k : Nat) (h : Nat → Nat)
    (U Q P F A E D S : Nat → Nat)
    (old : SameHNineOuterPredecessorCoupling t K L M k h U Q P F A E D S) :
    SameHNineEighthPredecessorCoupling t K L M k h U Q P F A E D S := by
  have hSaved := old
  obtain ⟨r,T,a,b,s,hr,hT,hTK,hw,hmap,hg,ha,hb,hs,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hsmall,hlarge,hcoupled⟩ := old.2
  exact ⟨hSaved,r,T,a,b,s,hr,hT,hTK,hw,hmap,hg,ha,hb,hs,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hsmall,hlarge,
    hnine_outer_eighth_restriction T K L M s k
      (columnSum r T) (columnSum h K) U Q P F A E D S hcoupled⟩

private theorem refine_fixed_low_nine_eighth_source
    (t L j n : Nat) (d p q u : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat)
    (old : FixedLowNineOuterSeventhSource t L j n d p q u M A E D S) :
    FixedLowNineEighthSource t L j n d p q u M A E D S := by
  have hSaved := old
  obtain ⟨hprevious,e,K,a,b,he,hK,hKL,hw,hcols,hg,ha,hb,ha0,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcases⟩ := old.2
  refine ⟨hSaved,hprevious,e,K,a,b,he,hK,hKL,hw,hcols,hg,ha,hb,ha0,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hincoming,hsix,houter,hj0,hj1,hj,hd5,he5,hsame⟩ := hcases hb0
  exact ⟨hincoming,hsix,houter,hj0,hj1,hj,hd5,he5,
    refine_same_hnine_eighth (t-1-1-1-1) K L M
      (DecimalDigits.carry (columnSum p L) (L-6)) e
      (columnSum u L) (columnSum q L) (columnSum p L) (columnSum d L)
      A E D S hsame⟩

private theorem refine_fixed_low_nine_eighth_history
    (t L j n : Nat) (d : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat)
    (old : FixedLowReturnNineOuterSeventhHistory t L j n d M A E D S) :
    FixedLowReturnNineEighthHistory t L j n d M A E D S := by
  have hSaved := old
  obtain ⟨hprevious,hd,hL,hn,hprefix,ht,p,q,u,hp,hq,hu,
    hp4,hpr4,hpr5,hq4,hqr4,hqr5,hu4,hur4,hur5,hsource⟩ := old.2
  exact ⟨hSaved,hprevious,hd,hL,hn,hprefix,ht,p,q,u,hp,hq,hu,
    hp4,hpr4,hpr5,hq4,hqr4,hqr5,hu4,hur4,hur5,
    refine_fixed_low_nine_eighth_source t L j n d p q u M A E D S hsource⟩

private theorem refine_bone_upper_nine_eighth
    (t L j c n : Nat) (d E D S : Nat → Nat)
    (old : BOneNongrowingUpperNineOuterSeventh t L j c n d E D S) :
    BOneNongrowingUpperNineEighth t L j c n d E D S := by
  have hSaved := old
  obtain ⟨hprevious,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen,hNine,hSeventh⟩ := old.2
  refine ⟨hSaved,hprevious,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen,hNine,?_⟩
  intro hb1
  exact refine_fixed_low_nine_eighth_history (t-1) K j n F L
    (columnSum d L) E D S (hSeventh hb1)

private theorem refine_bone_nine_eighth_earlier
    (t L j c n : Nat) (d S : Nat → Nat)
    (old : BOneNongrowingNineOuterSeventhEarlierHistory t L j c n d S) :
    BOneNongrowingNineEighthEarlierHistory t L j c n d S := by
  have hSaved := old
  obtain ⟨hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen,hUpperNine,hUpperSeventh⟩ := old.2
  exact ⟨hSaved,hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen,hUpperNine,
    refine_bone_upper_nine_eighth (t-2) L j c n f
      (columnSum e L) (columnSum d L) S hUpperSeventh⟩

theorem refine_bone_nine_eighth_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNineOuterSeventhHistory t L j c n d) :
    BOneNineEighthHistory t L j c n d := by
  have hSaved := old
  obtain ⟨hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old.2
  refine ⟨hSaved,hprevious,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with
    ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen,hnine,hseventh⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen,hnine,
      refine_bone_nine_eighth_earlier (t-1) K j c n e (columnSum d L) hseventh⟩
  · exact Or.inr hg

theorem bone_nine_eighth_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneNineEighthHistory t L j c n d) :
    BOneNineOuterSeventhHistory t L j c n d :=
  history.1

#print axioms refine_bone_nine_eighth_history
#print axioms bone_nine_eighth_preserves_history

end Actual196C2BOneHNineOuterEighthHistory
