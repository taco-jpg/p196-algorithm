import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLaterRows
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete

/-! The SAME K3 later words meet the complete uniform phase51--53 maps.
Only the incompatible head8 rows are removed; all old words remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeLaterRows
open PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeHeadSeven

def NineSevenRows (w c n q v r z d : Nat) : Prop :=
  (w=7 ∧ c=0 ∧ n=14 ∧ q=0 ∧ v=9 ∧ z=4+r) ∨
  (w=7 ∧ c=0 ∧ n=14 ∧ q=1 ∧ v=10 ∧ z=6) ∨
  (w=7 ∧ c=1 ∧ n=15 ∧ q=0 ∧ v=11 ∧ z=7) ∨
  (w=7 ∧ c=1 ∧ n=15 ∧ q=1 ∧ v=12 ∧ z=8) ∨
  (w=8 ∧ c=0 ∧ n=16 ∧ q=0 ∧ v=13 ∧ z=9 ∧ d=0)

private theorem existing_fiftyone_head_seven (a c d : Nat)
    (ha : a=7 ∨ a=8) (hrows : FiftyOneHeadRows a c d) :
    a=7 ∧ c=1 ∧ d=15 := by
  rcases hrows with ⟨ha3,hc,hd⟩ | ⟨ha7,hc,hd⟩
  · exact False.elim (by omega)
  · exact ⟨ha7,hc,hd⟩

private theorem nine_rows_zero (w c n q v r z d s : Nat)
    (hs0 : s=0) (hrows : NineHeadRows w c n q v r z d s) :
    NineSevenRows w c n q v r z d := by
  rcases hrows with
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩
  · exact Or.inl ⟨hw,hc,hn,hq,hv,hz⟩
  · exact Or.inr (Or.inl ⟨hw,hc,hn,hq,hv,hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hw,hc,hn,hq,hv,hz⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw,hc,hn,hq,hv,hz⟩)))
  · have hd0 : d=0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw,hc,hn,hq,hv,hz,hd0⟩)))
  all_goals exact False.elim (by omega)

abbrev NineSevenRelations (W A D Z G H K : List Nat) : Prop :=
  H.headD 0=7 ∧ G.headD 0=15 ∧ K.headD 0=15 ∧
  H=7::H.tail ∧ bounded H.tail ∧ H.tail≠[] ∧
  exitCarry H.tail 0=1 ∧ exitCarry H.tail.reverse 1=1 ∧
  K=15::N152CarrySeparation.NeutralRunInverse.aligned H.tail 0 1 ∧
  exitCarry Z.tail.reverse 0=0 ∧
  NineSevenRows (W.headD 0) (exitCarry W.tail.reverse 1)
    (A.tail.headD 0) (exitCarry A.tail.tail.reverse 1)
    (D.tail.headD 0) (exitCarry D.tail.tail.reverse 0)
    (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0) ∧
  (W.headD 0=7 ∨ W.headD 0=8)

/-- The full prior W/P/F/Y/R/J words are retained.  The same H=7::J,
not another selected source, supplies both actual following outlets. -/
theorem nine_fiftyone_seven
    (W V A D Z G H K : List Nat)
    (hwords : NineDownstreamWords W V A D Z G H)
    (hheads : NineHeadRelations W A D Z G H)
    (hH : bounded H) (hHf : exitCarry H 0=1)
    (hK : K=N152CarrySeparation.NeutralRunInverse.aligned H 0 1)
    (h51rows : FiftyOneHeadRows (H.headD 0)
      (exitCarry H.tail.reverse 1) (K.headD 0)) :
    NineDownstreamWords W V A D Z G H ∧
      NineHeadRelations W A D Z G H ∧ NineSevenRelations W A D Z G H K := by
  have hkeep := hwords
  have hseven := existing_fiftyone_head_seven (H.headD 0)
    (exitCarry H.tail.reverse 1) (K.headD 0) hheads.2.2.1 h51rows
  have h7 : H.headD 0=7 := hseven.1
  have hG15 : G.headD 0=15 := by
    simpa only [h7,Nat.reduceAdd] using hheads.2.1
  obtain ⟨w,n,v,z,s,P,E,F,Y,R,X,J,hWword,hw,hP,hPne,hPf,hsource,
    hn,hnlo,hnhi,hEword,hE,hEne,hNword,hVform,hAform,hFword,
    hF,hFne,hFlen,hFf,hv,hvlo,hvhi,hYword,hY,hDform,hz,
    hzlo,hzhi,hz9,hzhigh,hZform,hR,hRne,hRlen,hres48,hRf,
    hsdef,hs,hXword,hX,hGform,hHform,hres50⟩ := hwords
  have hsHead : 7+s=7 := by
    simpa only [hHform,List.headD_cons] using h7
  have hs0 : s=0 := Nat.add_left_cancel hsHead
  have hHseven : H=7::J := by
    simpa only [hs0,Nat.add_zero] using hHform
  have hJ : bounded J := by
    intro x hx
    apply hH x
    rw [hHseven]
    exact List.mem_cons_of_mem 7 hx
  have hJf : exitCarry J 0=1 := by
    simpa only [hHseven,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hHf
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hHseven,List.tail_cons] using hseven.2.1
  have hJne : J≠[] := by
    intro hnil
    have hbad : (0:Nat)=1 := by
      simpa only [hnil,exitCarry] using hJf
    exact (by decide : (0:Nat)≠1) hbad
  have hKword : K=15::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
    have hstep := hK
    rw [hHseven,aligned_cons] at hstep
    simpa only [hJr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hstep
  have hZr : exitCarry Z.tail.reverse 0=0 := by
    simpa only [hZform,List.tail_cons] using hsdef.symm.trans hs0
  have hrows := nine_rows_zero (W.headD 0) (exitCarry W.tail.reverse 1)
    (A.tail.headD 0) (exitCarry A.tail.tail.reverse 1)
    (D.tail.headD 0) (exitCarry D.tail.tail.reverse 0)
    (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0)
    (exitCarry Z.tail.reverse 0) hZr hheads.1
  have hWset : W.headD 0=7 ∨ W.headD 0=8 := by
    rcases hheads.2.2.2.2.2.2 h7 with hw7 | ⟨hw8,_,_,_,_,_⟩
    · exact Or.inl hw7
    · exact Or.inr hw8
  refine ⟨hkeep,hheads,h7,hG15,hseven.2.2,?_,?_,?_,?_,?_,?_,hZr,hrows,hWset⟩
  · simp only [hHseven,List.tail_cons]
  · simpa only [hHseven,List.tail_cons] using hJ
  · simpa only [hHseven,List.tail_cons] using hJne
  · simpa only [hHseven,List.tail_cons] using hJf
  · exact hseven.2.1
  · simpa only [hHseven,List.tail_cons] using hKword

abbrev ThreeHeadSevenTrace (Q : Nat → List Nat) : Prop :=
  FiftyOneFiftyThreeTrace Q ∧
  NineSevenRelations (Q 45).tail.tail (Q 47) (Q 48)
    (Q 49) (Q 50) (Q 51) (Q 52)

/-- Keep all nine predicates of the original K3 producer.  The actual
Q51 tail is the same J already carried by its full phase50 residual. -/
theorem returning_phase43_three_head_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q := by
  have hprior := returning_phase43_three_later_rows Q h hsix hp hk3
  have hfull := (returning_phase51_fiftythree_complete Q h).2.2
  have hfullKeep := hfull
  obtain ⟨hEdges,h51,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,h53suffix⟩ := hfull
  have hLater := hprior.2.2.2.2.2.2.2.1
  obtain ⟨U,W,h45,hUword,hThree,hwords⟩ := hLater
  have hWactual : (Q 45).tail.tail=W := by
    simp only [h45,hUword,List.tail_cons]
  have hHeads : NineHeadRelations W (Q 47) (Q 48) (Q 49) (Q 50) (Q 51) := by
    simpa only [ThreeLaterHeadTrace,hWactual] using hprior.2.2.2.2.2.2.2.2
  have hnew := (nine_fiftyone_seven W (Q 46) (Q 47)
    (Q 48) (Q 49) (Q 50) (Q 51) (Q 52) hwords hHeads
    h51 h51f h52word h51rows).2.2
  have htrace : ThreeHeadSevenTrace Q := by
    refine ⟨hfullKeep,?_⟩
    simpa only [hWactual] using hnew
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.2,htrace⟩

#print axioms nine_fiftyone_seven
#print axioms returning_phase43_three_head_seven
end PhaseFortyThreeThreeHeadSeven
end UniformCapLeftTailDynamics
