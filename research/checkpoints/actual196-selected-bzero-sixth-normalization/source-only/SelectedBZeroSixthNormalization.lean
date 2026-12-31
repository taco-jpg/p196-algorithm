import Lean
import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction

/-! Source-only continuation of the SAME selected B5/B6 incoming history.
The original physical sixth and its reflected carry are retained.
No actual predecessor is selected again and no finite orbit evaluation is used. -/
namespace P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem selected_port_normalization
    (B T r n m : Nat) (selected : B=5 ∨ B=6)
    (hT : T<19) (hr : r<2) (hn : n<2) (hm : m<2)
    (reverse : (T+m)/10=n)
    (emission : B=(T+r)%10+(2+9*r+n)%10) :
    T+2=B+9*n := by
  rcases selected with bFive | bSix <;>
    rcases (show r=0 ∨ r=1 by omega) with rZero | rOne <;>
    rcases (show n=0 ∨ n=1 by omega) with nZero | nOne <;>
    omega

def SelectedBZeroIncoming (t W B : Nat) (d : Nat → Nat) : Prop :=
  BZeroIncoming t W B d ∧
    ∃ e K a b r T n m, Canonical (orbit 196 (t-1)) e K ∧
      6≤K ∧ K+1=W ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      a<2 ∧ b<2 ∧ r<2 ∧ T<19 ∧ n<2 ∧ m<2 ∧
      wordPrefix (columnSum e K) 6=[9,14,1+9*a,3+9*b,2+9*r,T] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,a,b,r,(T+r)/10] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
        [1,1,a,b,r,n,m] ∧
      n=DecimalDigits.carry (columnSum e K) (K-5) ∧
      m=DecimalDigits.carry (columnSum e K) (K-6) ∧
      (T+m)/10=n ∧
      B=(T+r)%10+(2+9*r+n)%10 ∧ T+2=B+9*n

theorem refine_selected_bzero_incoming
    (t W B : Nat) (d : Nat → Nat) (selected : B=5 ∨ B=6)
    (history : BZeroIncoming t W B d) :
    SelectedBZeroIncoming t W B d := by
  have retained := history
  obtain ⟨e,K,a,b,r,T,n,m,can,room,sameWidth,width,columns,mode,
    ha,hb,hr,hT,hn,hm,word,low,high,nAt,mAt,reverse,emission⟩ := history
  have exactSixth := selected_port_normalization B T r n m selected hT hr hn hm
    reverse emission
  exact ⟨retained,e,K,a,b,r,T,n,m,can,room,sameWidth,width,columns,mode,
    ha,hb,hr,hT,hn,hm,word,low,high,nAt,mAt,reverse,emission,exactSixth⟩

theorem actual_selected_bzero_incoming
    (t W c u B : Nat) (d : Nat → Nat)
    (room : 6≤W) (hc : c<2) (hu : u<2) (selected : B=5 ∨ B=6)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4+9*c,5+9*u,B]) :
    c=0 ∧ u=0 ∧ 1≤B ∧ B≤12 ∧ SelectedBZeroIncoming t W B d := by
  obtain ⟨cZero,uZero,lower,upper,history⟩ :=
    actual_ten_four_six_positive_fifth_growing t W c u B d room hc hu can word
  exact ⟨cZero,uZero,lower,upper,
    refine_selected_bzero_incoming t W B d selected history⟩

#print axioms refine_selected_bzero_incoming
#print axioms actual_selected_bzero_incoming
end P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization
