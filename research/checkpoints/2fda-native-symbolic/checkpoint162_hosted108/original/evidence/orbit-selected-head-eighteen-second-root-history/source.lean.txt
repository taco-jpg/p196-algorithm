import P196.Actual196CommonSixteenNineHeadEighteenHistory
import P196.Actual196CommonHeadEighteenEightSecondRoot

/-!
The complete selected actual history is retained. The new guard concerns
the SAME earlier r source bits x/y, not the already fixed q bits a/b.
Only c=1, d=0, f=1 is refined: its excluded x=0/y=1 root gives y<=x.
The other four port cases and the earlier correlated ancestry guard remain.
The finite exclusion is reused from its exact defining module; no new
predecessor list or independent scalar decision is introduced here.
-/
namespace Actual196CommonSixteenNineHeadEighteenSecondRootHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
open Actual196CommonSourceHeadEighteenSelectedPorts
open Actual196CommonSixteenNineHeadEighteenHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_selected_head_eighteen_second_bit_guard
    (t R K c d : Nat) (r q : Nat → Nat)
    (x y z v w nr e f g o u : Nat)
    (hr : Canonical (orbit 196 t) r R)
    (hports : HeadEighteenSelectedEightFrame R K c d
      (columnSum r R) q x y z v w nr e f g o u)
    (hc : c=1) (hd : d=0) (hf : f=1) :
    y≤x := by
  have _hd_preserved := hd
  have hx := hports.previous.a_bit
  have hy := hports.previous.b_bit
  have hR := hports.source_width
  by_cases hxy : y≤x
  · exact hxy
  · have hx0 : x=0 := by omega
    have hy1 : y=1 := by omega
    have hp6 : wordPrefix (columnSum r R) 6=[18,3,16,5,9,12] := by
      rcases hports.previous.alternatives with h00 | h01 | h10
      · omega
      · omega
      · simpa only [hx0,hy1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
          Nat.reduceAdd] using h10.2.2.1
    have hlast : columnSum r R 6=3 ∧ columnSum r R 7=9 := by
      rcases hports.alternatives with h | h | h | h | h <;> omega
    have h0 : columnSum r R 0=18 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hp6
    have h1 : columnSum r R 1=3 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hp6
    have h2 : columnSum r R 2=16 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hp6
    have h3 : columnSum r R 3=5 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hp6
    have h4 : columnSum r R 4=9 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hp6
    have h5 : columnSum r R 5=12 :=
      congrArg (fun xs : List Nat => xs.getD 5 0) hp6
    have hp8 : wordPrefix (columnSum r R) 8=[18,3,16,5,9,12,3,9] := by
      change [columnSum r R 0,columnSum r R 1,columnSum r R 2,
        columnSum r R 3,columnSum r R 4,columnSum r R 5,
        columnSum r R 6,columnSum r R 7]=_
      rw [h0,h1,h2,h3,h4,h5,hlast.1,hlast.2]
    exact False.elim
      (Actual196CommonHeadEighteenEightSecondRoot.head_eighteen_second_root_actual_impossible
        t R r (by omega) hr hp8)

structure SelectedHeadEighteenSecondRootHistory (t M : Nat) (i : Nat → Nat) : Prop where
  previous : SelectedHeadEighteenActualHistory t M i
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
      (c=0 → d=0 → w=0 → y+v=1) ∧
      (c=1 → d=0 → f=1 → y≤x)

theorem refine_selected_head_eighteen_second_root_history
    (t M : Nat) (i : Nat → Nat)
    (history : SelectedHeadEighteenActualHistory t M i) :
    SelectedHeadEighteenSecondRootHistory t M i := by
  obtain ⟨j,L,n,q,K,a,b,c,d,e,f,g,hchosen,ha1,hb1,hcd,he0,
    r,R,x,y,z,v,w,nr,o,u,hr,hR,hrt,hRK,hrwidth,hrq,hrg,hports,hguard⟩ :=
    history.earlier
  have hsecond : c=1 → d=0 → f=1 → y≤x := by
    intro hc hd hf
    exact actual_selected_head_eighteen_second_bit_guard
      (t-3) R K c d r (columnSum q K) x y z v w nr e f g o u
      hr hports hc hd hf
  exact ⟨history,history.target_width,j,L,n,q,K,a,b,c,d,e,f,g,
    hchosen,ha1,hb1,hcd,he0,r,R,x,y,z,v,w,nr,o,u,
    hr,hR,hrt,hRK,hrwidth,hrq,hrg,hports,hguard,hsecond⟩

theorem actual_selected_head_eighteen_second_root_history
    (t M : Nat) (i : Nat → Nat)
    (hM : 8≤M) (hi : Canonical (orbit 196 t) i M)
    (hip : wordPrefix (columnSum i M) 8=[1,3,6,8,13,17,16,9]) :
    SelectedHeadEighteenSecondRootHistory t M i := by
  exact refine_selected_head_eighteen_second_root_history t M i
    (actual_selected_sixteen_nine_head_eighteen_history t M i hM hi hip)

theorem selected_second_root_preserves_head_eighteen_history
    (t M : Nat) (i : Nat → Nat)
    (history : SelectedHeadEighteenSecondRootHistory t M i) :
    SelectedHeadEighteenActualHistory t M i :=
  history.previous

#print axioms actual_selected_head_eighteen_second_bit_guard
#print axioms refine_selected_head_eighteen_second_root_history
#print axioms actual_selected_head_eighteen_second_root_history
#print axioms selected_second_root_preserves_head_eighteen_history

end Actual196CommonSixteenNineHeadEighteenSecondRootHistory
