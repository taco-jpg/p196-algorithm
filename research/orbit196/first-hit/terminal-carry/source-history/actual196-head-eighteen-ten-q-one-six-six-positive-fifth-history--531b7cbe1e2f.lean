import Lean
import P196.Actual196SixteenTwelveZeroTwelveZeroObstruction
import P196.Actual196HeadEighteenTenQOneSixSixAncestorHistory

/-! Strengthen only the selected x=y=0 six-six history. The entire old
witness tuple and all previous outer histories remain literal fields.
The new actual obstruction forces its SAME source fifth-column bit to one. -/
namespace Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep
open Actual196HeadEighteenTenTwoStepHistory
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming
open Actual196HeadEighteenTenFirstPHistory
open Actual196TwelveTwelveFifteenSevenSixIncoming
open Actual196HeadEighteenTenQOnePHistory
open Actual196HeadEighteenTenQOneOrderedHistory
open Actual196HeadEighteenTenQOneZeroThirdHistory
open Actual196HeadEighteenTenQOneMiddleBitsHistory
open Actual196FifteenZeroSevenMixedSixthBounds
open Actual196HeadEighteenTenQOneMixedSixthHistory
open Actual196FifteenZeroSevenSixFifteenAncestorHistory
open Actual196HeadEighteenTenQOneSixFifteenAncestorHistory
open Actual196FifteenZeroSevenSixSixAncestorHistory

open Actual196HeadEighteenTenQOneSixSixAncestorHistory
open Actual196SixteenTwelveZeroTwelveZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure MixedSixSixPositiveFifthHistory
    (t L B : Nat) (d : Nat → Nat) : Prop where
  previous : MixedSixSixActualHistory t L B d
  earlier : ∃ u K e J F a p q r z n,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    F<19 ∧ 2≤F ∧ F≤8 ∧ a<2 ∧ p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧
    p≤q ∧ r≤q ∧ r≤z ∧
    wordPrefix (columnSum u K) 6=[7,10,3,3,3,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,9*p,3+9*q,9*r,F+9*z] ∧
    NoOverflow [15,0,7,6,6,B] (wordPrefix (columnSum u K) 6) 0 0 ∧
    OverflowTail [10,3,3,3,F] (segment (columnSum e J) 1 5) 16 1 1 ∧
    SevenColumn.carry F a=0 ∧ B=2*F+a ∧
    SevenColumn.carry (3+9*q) r=q ∧
    SevenColumn.carry (9*r) z=r ∧
    SevenColumn.carry (F+9*z) n=z ∧
    SevenColumn.carry (F+9*z) r=z ∧
    F=SevenColumn.lowDigit (F+9*z) r+SevenColumn.lowDigit (9*r) z ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ q=1 ∧ p≤r ∧ r=1 ∧ z=1

theorem refine_mixed_six_six_positive_fifth
    (t L B : Nat) (d : Nat → Nat)
    (old : MixedSixSixActualHistory t L B d) :
    MixedSixSixPositiveFifthHistory t L B d := by
  obtain ⟨u,K,e,J,F,a,p,q,r,z,n,hu,he,hKL,hJK,hJ,
    hnextU,hnextE,hmapU,hmapE,hng,hgrow,hF,hF2,hF8,ha,hp,hq,hr,hz,hn,
    hpq,hrq,hrz,hup6,hep6,hno,htail,hyF,hbalance,hC,hD,hEn,hElow,hFemit,
    hageU,hageE,hq1,hpr⟩ := old.earlier
  have hr1 : r=1 := by
    by_cases hrone : r=1
    · exact hrone
    · have hr0 : r=0 := by omega
      have hp0 : p=0 := by omega
      have hep5 : wordPrefix (columnSum e J) 5=[16,12,0,12,0] := by
        have hh : wordPrefix (columnSum e J) 5=[16,12,9*p,3+9*q,9*r] :=
          congrArg (fun xs : List Nat => xs.take 5) hep6
        simpa only [hp0,hq1,hr0,Nat.mul_zero,Nat.mul_one] using hh
      exact False.elim (actual_sixteen_twelve_zero_twelve_zero_impossible
        ((t-1)-1) J e hJ he hep5)
  have hz1 : z=1 := by omega
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,K,e,J,F,a,p,q,r,z,n,hu,he,hKL,hJK,hJ,
    hnextU,hnextE,hmapU,hmapE,hng,hgrow,hF,hF2,hF8,ha,hp,hq,hr,hz,hn,
    hpq,hrq,hrz,hup6,hep6,hno,htail,hyF,hbalance,hC,hD,hEn,hElow,hFemit,
    hageU,hageE,hq1,hpr,hr1,hz1⟩

structure QOnePSixSixPositiveFifthHistory
    (t L b : Nat) (d : Nat → Nat) : Prop where
  previous : QOnePSixSixAncestorHistory t L b d
  earlier : ∃ e K r J c x y z n,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) r J ∧ 7≤J ∧ J+1=K ∧
    nextWidth (columnSum e K) K=L ∧
    nextWidth (columnSum r J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    DecimalDigits.carry (columnSum r J) J=1 ∧
    c<2 ∧ x<2 ∧ y<2 ∧ z<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 6=[6,6,7,13,12,10+4*b] ∧
    wordPrefix (columnSum r J) 6=[15,0,7+9*c,6+9*x,6+9*y,4+4*b+9*z] ∧
    NoOverflow [12,12,15,7,6,1+9*b] (wordPrefix (columnSum e K) 6) 0 0 ∧
    OverflowTail [6,7,13,12,10+4*b] (segment (columnSum r J) 1 5) 15 1 1 ∧
    SevenColumn.carry (columnSum r J 5) n=z ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ c≤x ∧ c=0 ∧
    x+y≤1 ∧
    x≤z ∧ y+z≤1 ∧
    (y=1 → MixedSixFifteenActualHistory ((t-1)-1) J (4+4*b) r) ∧
    (x=0 → y=0 → MixedSixSixActualHistory ((t-1)-1) J (4+4*b+9*z) r) ∧
    (x=0 → y=0 → MixedSixSixPositiveFifthHistory ((t-1)-1) J (4+4*b+9*z) r)

theorem refine_qone_p_six_six_positive_fifth
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePSixSixAncestorHistory t L b d) :
    QOnePSixSixPositiveFifthHistory t L b d := by
  obtain ⟨e,K,r,J,c,x,y,z,n,he,hKL,hr,hJ,hJK,hnextE,hnextR,
    hmapE,hmapR,hng,hgrow,hc,hx,hy,hz,hn,hpE,hpR,hno,htail,
    hterminal,hageE,hageR,hcx,hc0,hxy,hxz,hyz,hsixFifteen,hsixSix⟩ := old.earlier
  have hselected :
      x=0 → y=0 → MixedSixSixPositiveFifthHistory ((t-1)-1) J (4+4*b+9*z) r := by
    intro hx0 hy0
    exact refine_mixed_six_six_positive_fifth
      ((t-1)-1) J (4+4*b+9*z) r (hsixSix hx0 hy0)
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨e,K,r,J,c,x,y,z,n,he,hKL,hr,hJ,hJK,hnextE,hnextR,
    hmapE,hmapR,hng,hgrow,hc,hx,hy,hz,hn,hpE,hpR,hno,htail,
    hterminal,hageE,hageR,hcx,hc0,hxy,hxz,hyz,hsixFifteen,hsixSix,hselected⟩

structure SevenFifteenQOneSixSixPositiveFifthHistory
    (t L : Nat) (d : Nat → Nat) : Prop where
  previous : SevenFifteenQOneSixSixAncestorHistory t L d
  earlier : ∃ u K v J q r a b,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) v J ∧ 8≤J ∧ J+1=K ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum v J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum v J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum v J) J=1 ∧
    q<2 ∧ r<2 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum u K) 6=[3,6,9,13,13,7] ∧
    wordPrefix (columnSum v J) 6=[12,12,6+9*q,7+9*r,6+9*a,1+9*b] ∧
    NoOverflow [6,13,9,7,7,15,columnSum d L 6]
      (wordPrefix (columnSum u K) 7) 0 0 ∧
    OverflowTail [6,9,13,13,7,columnSum u K 6]
      (segment (columnSum v J) 1 6) 12 1 1 ∧
    ((q=0 ∧ r=1 ∧ a=1 ∧ b=0) ∨ (q=1 ∧ r=0 ∧ a=0)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    (q=0 → FirstPIncomingHistory ((t-1)-1) J v) ∧
    (q=1 → QOnePIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePOrderedIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePZeroThirdIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePMiddleBitsIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePMixedSixthIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePSixFifteenAncestorHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePSixSixAncestorHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePSixSixPositiveFifthHistory ((t-1)-1) J b v)

theorem refine_seven_fifteen_qone_six_six_positive_fifth
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneSixSixAncestorHistory t L d) :
    SevenFifteenQOneSixSixPositiveFifthHistory t L d := by
  obtain ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst,hqone,hordered,hzero,hmiddle,hmixed,hsixFifteen,hsixSix⟩ := old.earlier
  have hselected : q=1 → QOnePSixSixPositiveFifthHistory ((t-1)-1) J b v := by
    intro hq1
    exact refine_qone_p_six_six_positive_fifth ((t-1)-1) J b v (hsixSix hq1)
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst,hqone,hordered,hzero,hmiddle,hmixed,hsixFifteen,hsixSix,hselected⟩

structure HeadEighteenTenQOneSixSixPositiveFifthHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  previous : HeadEighteenTenQOneSixSixAncestorHistory t L r
  earlier : ∃ u v w x K,
    Canonical (orbit 196 (t-1)) u L ∧
    Canonical (orbit 196 (t-2)) v L ∧
    Canonical (orbit 196 (t-3)) w K ∧
    Canonical (orbit 196 (t-4)) x K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum u L) L=L ∧
    nextWidth (columnSum v L) L=L ∧
    nextWidth (columnSum w K) K=L ∧
    nextWidth (columnSum x K) K=K ∧
    (∀ i, i<L → nextColumns (columnSum u L) L i=columnSum r L i) ∧
    (∀ i, i<L → nextColumns (columnSum v L) L i=columnSum u L i) ∧
    (∀ i, i<L → nextColumns (columnSum w K) K i=columnSum v L i) ∧
    (∀ i, i<K → nextColumns (columnSum x K) K i=columnSum w K i) ∧
    DecimalDigits.carry (columnSum u L) L=0 ∧
    DecimalDigits.carry (columnSum v L) L=0 ∧
    DecimalDigits.carry (columnSum w K) K=1 ∧
    DecimalDigits.carry (columnSum x K) K=0 ∧
    wordPrefix (columnSum u L) 6=[9,1,13,12,4,15] ∧
    wordPrefix (columnSum v L) 6=[4,10,16,5,12,7] ∧
    wordPrefix (columnSum w K) 6=[13,6,9,15,15,10] ∧
    wordPrefix (columnSum x K) 6=[6,13,9,7,7,15] ∧
    NoOverflow [18,3,7,5,10,10] (wordPrefix (columnSum u L) 6) 0 0 ∧
    NoOverflow [9,1,13,12,4,15] (wordPrefix (columnSum v L) 6) 0 0 ∧
    OverflowTail [10,16,5,12,7,columnSum v L 6]
      (segment (columnSum w K) 1 6) 13 1 1 ∧
    NoOverflow [13,6,9,15,15,10] (wordPrefix (columnSum x K) 6) 0 0 ∧
    t-1<t ∧ t-2<t-1 ∧ t-3<t-2 ∧ t-4<t-3 ∧
    SevenFifteenTwoStepActualHistory (t-4) K x ∧
    SevenFifteenFirstPHistory (t-4) K x ∧
    SevenFifteenQOnePHistory (t-4) K x ∧
    SevenFifteenQOneOrderedHistory (t-4) K x ∧
    SevenFifteenQOneZeroThirdHistory (t-4) K x ∧
    SevenFifteenQOneMiddleBitsHistory (t-4) K x ∧
    SevenFifteenQOneMixedSixthHistory (t-4) K x ∧
    SevenFifteenQOneSixFifteenAncestorHistory (t-4) K x ∧
    SevenFifteenQOneSixSixAncestorHistory (t-4) K x ∧
    SevenFifteenQOneSixSixPositiveFifthHistory (t-4) K x

theorem refine_head_eighteen_ten_qone_six_six_positive_fifth
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneSixSixAncestorHistory t L r) :
    HeadEighteenTenQOneSixSixPositiveFifthHistory t L r := by
  obtain ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,
    hnext,hfirst,hqone,hordered,hzero,hmiddle,hmixed,hsixFifteen,hsixSix⟩ := old.earlier
  have hselected := refine_seven_fifteen_qone_six_six_positive_fifth (t-4) K x hsixSix
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,
    hnext,hfirst,hqone,hordered,hzero,hmiddle,hmixed,hsixFifteen,hsixSix,hselected⟩

theorem refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneSixSixPositiveFifthHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz,hv,hw,history⟩ :=
    (refine_actual_head_eighteen_zero_zero_ten_qone_six_six_ancestor
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  exact ⟨hz,hv,hw,refine_head_eighteen_ten_qone_six_six_positive_fifth t R r history⟩

end Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory

#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_mixed_six_six_positive_fifth
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_qone_p_six_six_positive_fifth
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_seven_fifteen_qone_six_six_positive_fifth
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_head_eighteen_ten_qone_six_six_positive_fifth
#print axioms Actual196HeadEighteenTenQOneSixSixPositiveFifthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_six_six_positive_fifth
