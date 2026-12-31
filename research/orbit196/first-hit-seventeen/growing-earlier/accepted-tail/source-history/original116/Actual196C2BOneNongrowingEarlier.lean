import P196.Actual196C2BOneGrowingEarlier
import P196.Actual196C2BOneNongrowingEarlierCore

/-!
Original-namespace compatibility successor of
12169befe8bf43d2c45f4cadbab8a3960f5d3c3e.
The three complete original history definitions and all six public headers
are retained exactly. The actual nongrowing result now invokes the accepted
standalone core; the retired private proof copies remain in the original
source and the exact reversible delta. Both-mode growing history is supplied
by the current accepted GrowingEarlier module. All original witnesses,
widths, times, parameters and complete maps remain unchanged.
This compatibility reuse adds no independent mathematical result.
The current source has not entered native verification.
-/
namespace Actual196C2BOneNongrowingEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BOneNongrowingUpperSource
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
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
    SevenColumn.carry (columnSum e K 4) z=s

def BOneNongrowingEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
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
    BOneNongrowingUpperSource (t-2) L j c n f

theorem actual_bone_nongrowing_earlier_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,7,3+5*c])
    (hframe : BOneNongrowingFifthFrame j c n L (columnSum d L)) :
    BOneNongrowingEarlierHistory t L j c n d := by
  exact Actual196C2BOneNongrowingEarlierCore.actual_bone_nongrowing_earlier_history
    t L j c n d hL hj hc hn hd hp hframe

def BOneBothEarlierHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_both_earlier_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (old : BOneFifthEarlierHistory t L j c n d) :
    BOneBothEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := old
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      actual_bone_nongrowing_earlier_history
        (t-1) K j c n e (by omega) hj hc hn he hp hframe⟩
  · exact Or.inr hg

theorem bone_both_earlier_preserves_growing_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneBothEarlierHistory t L j c n d) :
    BOneFifthEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,_hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe⟩
  · exact Or.inr hg

end Actual196C2BOneNongrowingEarlier

#print axioms Actual196C2BOneNongrowingEarlier.actual_bone_nongrowing_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.refine_bone_both_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.bone_both_earlier_preserves_growing_earlier
