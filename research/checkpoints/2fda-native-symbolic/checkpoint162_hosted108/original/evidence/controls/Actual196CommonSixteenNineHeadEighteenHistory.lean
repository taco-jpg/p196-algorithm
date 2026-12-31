import P196.Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
import P196.Actual196CommonSourceHeadEighteenActualHistory
import P196.Actual196CommonSourceHeadEighteenSelectedPorts

/-!
Actual attachment of the selected I16/I7=9 head18 port refinement.
The complete old selected history and its SAME chosen j/q tuple are retained.
The earlier canonical r, full r->q map, strict time and all head18 ports are
taken from the supplied current actual wrapper. The source width first follows from old K>=14 and SAME R+1=K;
reflection then excludes R=13 and R=14 in all five retained cases.
No additional age, width, mode or original first-hit hypothesis is introduced.
All five selected port cases and the original correlated ancestry guard remain.
-/
namespace Actual196CommonSixteenNineHeadEighteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196CommonSourceHeadEighteenSelectedPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_head_eighteen_width_fifteen
    (R K c d : Nat) (r q : Nat → Nat)
    (x y z v w nr e f g o u : Nat)
    (hR : 13≤R)
    (hs : HeadEighteenSelectedEightFrame R K c d r q x y z v w nr e f g o u) :
    15≤R := by
  have hw := hs.previous.w_bit
  have hn := hs.previous.n_bit
  have ho := hs.o_bit
  by_cases hlarge : 15≤R
  · exact hlarge
  · have hwidth : R=13 ∨ R=14 := by omega
    rcases hwidth with rfl | rfl
    · have hreflect := hs.previous.source_admissible.2.2.2.1 5 (by decide)
      change r 5=r 7 at hreflect
      rcases hs.previous.alternatives with h00 | h01 | h10
      · obtain ⟨hc0,hd0,hp6,_hl5,_hl6⟩ := h00
        have hr5 : r 5=1+9*w := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
        rcases hs.alternatives with h | h | h | h | h <;> omega
      · obtain ⟨hc0,hd1,hp6,_hv0,_hw1,_hn1,_hl5,_hl6⟩ := h01
        have hr5 : r 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
        rcases hs.alternatives with h | h | h | h | h <;> omega
      · obtain ⟨hc1,hd0,hp6,_hz0,_hv1,_hw1,_hl5,_hl6⟩ := h10
        have hr5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp6
        rcases hs.alternatives with h | h | h | h | h <;> omega
    · have hreflect := hs.previous.source_admissible.2.2.2.1 6 (by decide)
      change r 6=r 7 at hreflect
      rcases hs.alternatives with h | h | h | h | h <;> omega

structure SelectedHeadEighteenActualHistory (t M : Nat) (i : Nat → Nat) : Prop where
  previous : SelectedCommonActualHistory t M i
  target_width : 18≤M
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
      (c=0 → d=0 → w=0 → y+v=1)

theorem refine_selected_sixteen_nine_head_eighteen_history
    (t M : Nat) (i : Nat → Nat)
    (history : SelectedCommonActualHistory t M i) :
    SelectedHeadEighteenActualHistory t M i := by
  obtain ⟨j,L,n,q,K,a,b,c,d,e,f,g,hsame,hn0,hL15,hjp8,
    jlo7,jlo8,jr7,hq,hK14,hqt,hKL,hqwidth,hqj,hqg,hframe⟩ := history.earlier
  obtain ⟨ha1,hb1,hcd,r,R,x,y,z,v,w,nr,hr,_hR6,hrt,hRK,hrwidth,hrq,hrg,
    hhead,hguard⟩ :=
    actual_common_source_head_eighteen_history
      (t-2) K a b c d q hframe.previous.a_bit hframe.previous.b_bit
      hframe.previous.c_bit hframe.previous.d_bit (by omega) hq
      hframe.previous.source_prefix
  have htime : t-2-1=t-3 := by omega
  rw [htime] at hr hrt
  have hR13 : 13≤R := by omega
  have hq6 : columnSum q K 6=6+9*e :=
    congrArg (fun xs : List Nat => xs.getD 6 0) hframe.source_prefix_eight
  have hq7 : columnSum q K 7=4+9*f :=
    congrArg (fun xs : List Nat => xs.getD 7 0) hframe.source_prefix_eight
  obtain ⟨o,u,hports⟩ :=
    refine_head_eighteen_selected_eight_frame
      (columnSum r R) (columnSum q K) R K c d x y z v w nr e f g
      hhead (canonical_admissible _ _ _ hq) (by omega)
      hframe.previous.e_bit hframe.f_bit hframe.g_bit hq6 hq7
      hframe.previous.reverse_six hframe.reverse_seven hframe.reverse_eight
  have hR15 := selected_head_eighteen_width_fifteen
    R K c d (columnSum r R) (columnSum q K) x y z v w nr e f g o u hR13 hports
  have hLM : L+1=M := hsame.2.2.2.1
  have hM18 : 18≤M := by omega
  exact ⟨history,hM18,j,L,n,q,K,a,b,c,d,e,f,g,
    ⟨hsame,hn0,hL15,hjp8,jlo7,jlo8,jr7,hq,hK14,hqt,hKL,hqwidth,hqj,hqg,hframe⟩,
    ha1,hb1,hcd,hports.e_zero,r,R,x,y,z,v,w,nr,o,u,
    hr,hR15,hrt,hRK,hrwidth,hrq,hrg,hports,hguard⟩

theorem actual_selected_sixteen_nine_head_eighteen_history
    (t M : Nat) (i : Nat → Nat)
    (hM : 8≤M) (hi : Canonical (orbit 196 t) i M)
    (hip : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]) :
    SelectedHeadEighteenActualHistory t M i := by
  exact refine_selected_sixteen_nine_head_eighteen_history t M i
    (actual_selected_sixteen_nine_earlier_history t M i hM hi hip)

theorem selected_head_eighteen_preserves_common_history
    (t M : Nat) (i : Nat → Nat) (history : SelectedHeadEighteenActualHistory t M i) :
    SelectedCommonActualHistory t M i :=
  history.previous

#print axioms refine_selected_sixteen_nine_head_eighteen_history
#print axioms actual_selected_sixteen_nine_head_eighteen_history
#print axioms selected_head_eighteen_preserves_common_history

end Actual196CommonSixteenNineHeadEighteenHistory
