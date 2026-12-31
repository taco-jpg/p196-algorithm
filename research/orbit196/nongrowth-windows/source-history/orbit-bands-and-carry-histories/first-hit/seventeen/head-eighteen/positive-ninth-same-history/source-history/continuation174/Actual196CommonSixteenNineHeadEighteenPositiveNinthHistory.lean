import P196.Actual196HeadEighteenFirstCaseNinthCoupling
import P196.Actual196CommonSixteenNineHeadEighteenSecondRootHistory
import P196.Actual196C2BOneJZeroFirstGrowingPositivePorts

/-!
The full actual head18 history and full positive eight-word frame share
the SAME target i. Only the c=d=f=0 case gains ninth-column and width bounds.
The original r/q/j tuple, all maps, all ports, the conditional second-root
guard and all other alternatives remain.
The positive frame is an explicit input here; the separate original-history
consumer derives it from the retained original eight-word maps.
-/
namespace Actual196CommonSixteenNineHeadEighteenPositiveNinthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
open Actual196CommonSourceHeadEighteenSelectedPorts
open Actual196CommonSixteenNineHeadEighteenHistory
open Actual196CommonSixteenNineHeadEighteenSecondRootHistory
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196HeadEighteenFirstCaseNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure SelectedHeadEighteenPositiveNinthHistory
    (t M N U V iv : Nat) (i : Nat → Nat) (H G F E A P C : Nat → Nat) : Prop where
  previous : SelectedHeadEighteenSecondRootHistory t M i
  positive : FirstGrowingPositivePortFrame M N U V iv
    (columnSum i M) H G F E A P C
  earlier : ∃ j L n q K a b c d e f g,
    (SameUniqueSixIncoming t M i j L n ∧ n=0 ∧ 15≤L ∧
    wordPrefix (columnSum j L) 8=[10,2,4,4,9,8,8,10] ∧
    DecimalDigits.carry (columnSum j L) 7=0 ∧
    DecimalDigits.carry (columnSum j L) 8=1 ∧
    DecimalDigits.carry (columnSum j L) (L-7)=1 ∧
    Canonical (orbit 196 (t-2)) q K ∧ 14≤K ∧ t-2<t-1 ∧ K+1=L ∧
    nextWidth (columnSum q K) K=L ∧
    (∀ k, k<L → nextColumns (columnSum q K) K k=columnSum j L k) ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    CommonGrowingEightFrame K (columnSum q K) a b c d e f g) ∧
    a=1 ∧ b=1 ∧ c+d≤1 ∧ e=0 ∧
    ∃ r R x y z v w nr o u,
      Canonical (orbit 196 (t-3)) r R ∧ 15≤R ∧ t-3<t-2 ∧ R+1=K ∧
      nextWidth (columnSum r R) R=K ∧
      (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
      DecimalDigits.carry (columnSum r R) R=1 ∧
      HeadEighteenSelectedEightFrame R K c d
        (columnSum r R) (columnSum q K) x y z v w nr e f g o u ∧
      (c=0 → d=0 → w=0 → y+v=1) ∧
      (c=1 → d=0 → f=1 → y≤x) ∧
      (c=0 → d=0 → f=0 →
        20≤M ∧ 17≤R ∧ 3≤columnSum r R 8 ∧ columnSum r R 8≤7 ∧
        columnSum q K 8=columnSum r R 8+10 ∧
        columnSum j L 8=columnSum r R 8+5 ∧
        ((columnSum r R 8=3 ∧ DecimalDigits.carry (columnSum j L) (L-8)=0 ∧
            columnSum i M 8=9) ∨
         (columnSum r R 8=4 ∧ DecimalDigits.carry (columnSum j L) (L-8)=1 ∧
            columnSum i M 8=1) ∨
         (5≤columnSum r R 8 ∧ columnSum r R 8≤7 ∧
            DecimalDigits.carry (columnSum j L) (L-8)=1 ∧
            columnSum i M 8+3=columnSum r R 8)) ∧
        (R=17 → columnSum r R 8=4 ∨ columnSum r R 8=6))

theorem refine_selected_head_eighteen_positive_ninth_history
    (t M N U V iv : Nat) (i : Nat → Nat) (H G F E A P C : Nat → Nat)
    (history : SelectedHeadEighteenSecondRootHistory t M i)
    (positive : FirstGrowingPositivePortFrame M N U V iv
      (columnSum i M) H G F E A P C) :
    SelectedHeadEighteenPositiveNinthHistory t M N U V iv i H G F E A P C := by
  obtain ⟨j,L,n,q,K,a,b,c,d,e,f,g,hchosen,ha1,hb1,hcd,he0,
    r,R,x,y,z,v,w,nr,o,u,hr,hR,hrt,hRK,hrwidth,hrq,hrg,hports,hguard,hsecond⟩ :=
    history.earlier
  have hnew : c=0 → d=0 → f=0 →
      20≤M ∧ 17≤R ∧ 3≤columnSum r R 8 ∧ columnSum r R 8≤7 ∧
      columnSum q K 8=columnSum r R 8+10 ∧
      columnSum j L 8=columnSum r R 8+5 ∧
      ((columnSum r R 8=3 ∧ DecimalDigits.carry (columnSum j L) (L-8)=0 ∧
          columnSum i M 8=9) ∨
       (columnSum r R 8=4 ∧ DecimalDigits.carry (columnSum j L) (L-8)=1 ∧
          columnSum i M 8=1) ∨
       (5≤columnSum r R 8 ∧ columnSum r R 8≤7 ∧
          DecimalDigits.carry (columnSum j L) (L-8)=1 ∧
          columnSum i M 8+3=columnSum r R 8)) ∧
      (R=17 → columnSum r R 8=4 ∨ columnSum r R 8=6) := by
    intro hc hd hf
    obtain ⟨hsame,_hn0,_hL15,hjp8,_jlo7,jlo8,_jr7,_hq,_hK14,
      _hqt,hKL,_hqwidth,hqj,hqg,hqframe⟩ := hchosen
    have hj := hsame.1
    have hLM := hsame.2.2.2.1
    have hji := hsame.2.2.2.2.2.1
    have hjg := hsame.2.2.2.2.2.2.1
    have hj7 : columnSum j L 7=10 :=
      congrArg (fun xs : List Nat => xs.getD 7 0) hjp8
    have hvalues := positive.eighth_range (by have hM := history.target_width; omega)
    obtain ⟨hR17,hlo,hhi,hq8,hj8,hcases,hcenter⟩ :=
      head_eighteen_first_case_positive_ninth
        R K L M c d a b x y z v w nr e f g o u
        (columnSum r R) (columnSum q K) (columnSum j L) (columnSum i M)
        hports hR hqframe (canonical_admissible _ _ _ hj) hKL hLM hqg hqj
        hjg hji hj7 jlo8 hvalues hc hd hf
    have hM20 : 20≤M := by omega
    exact ⟨hM20,hR17,hlo,hhi,hq8,hj8,hcases,hcenter⟩
  exact ⟨history,positive,j,L,n,q,K,a,b,c,d,e,f,g,
    hchosen,ha1,hb1,hcd,he0,r,R,x,y,z,v,w,nr,o,u,
    hr,hR,hrt,hRK,hrwidth,hrq,hrg,hports,hguard,hsecond,hnew⟩

theorem selected_positive_ninth_preserves_second_root_history
    (t M N U V iv : Nat) (i : Nat → Nat) (H G F E A P C : Nat → Nat)
    (history : SelectedHeadEighteenPositiveNinthHistory t M N U V iv i H G F E A P C) :
    SelectedHeadEighteenSecondRootHistory t M i :=
  history.previous

#print axioms refine_selected_head_eighteen_positive_ninth_history
#print axioms selected_positive_ninth_preserves_second_root_history

end Actual196CommonSixteenNineHeadEighteenPositiveNinthHistory
