import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater

/-! Exact carry correlations of the retained K3 later words.
The same W/P/F/Y/R suffixes and terminal14/4/16 maps are preserved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeLaterRows

def NineHeadRows (w c n q v r z d s : Nat) : Prop :=
  (w=7 ∧ c=0 ∧ n=14 ∧ q=0 ∧ v=9 ∧ z=4+r ∧ s=0) ∨
  (w=7 ∧ c=0 ∧ n=14 ∧ q=1 ∧ v=10 ∧ z=6 ∧ s=0) ∨
  (w=7 ∧ c=1 ∧ n=15 ∧ q=0 ∧ v=11 ∧ z=7 ∧ s=0) ∨
  (w=7 ∧ c=1 ∧ n=15 ∧ q=1 ∧ v=12 ∧ z=8 ∧ s=0) ∨
  (w=8 ∧ c=0 ∧ n=16 ∧ q=0 ∧ v=13 ∧ z=9 ∧ s=d) ∨
  (w=8 ∧ c=0 ∧ n=16 ∧ q=1 ∧ v=14 ∧ z=10 ∧ s=1) ∨
  (w=8 ∧ c=1 ∧ n=17 ∧ q=0 ∧ v=15 ∧ z=11 ∧ s=1) ∨
  (w=8 ∧ c=1 ∧ n=17 ∧ q=1 ∧ v=16 ∧ z=12 ∧ s=1) ∨
  (w=9 ∧ c=0 ∧ n=18 ∧ q=0 ∧ v=17 ∧ z=13 ∧ s=1) ∨
  (w=9 ∧ c=0 ∧ n=18 ∧ q=1 ∧ v=18 ∧ z=14 ∧ s=1)

private theorem actual_nine_head_rows
    (w c n q v r z d s : Nat)
    (hw : w=7 ∨ w=8 ∨ w=9) (hc : c≤1) (hq : q≤1)
    (hr : r≤1) (hd : d≤1)
    (hsource : (w+c)/10=0) (hn : n=2*w+c)
    (hv : v=2*n+q-19)
    (hz9 : v=9 → z=4+r) (hzhi : 10≤v → z=v-4)
    (hs : s=(z+d)/10) :
    NineHeadRows w c n q v r z d s := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hw with hw7 | hw8 | hw9
  · rcases hcCases with hc0 | hc1
    · rcases hqCases with hq0 | hq1
      · have hnn : n=14 := by omega
        have hvv : v=9 := by omega
        have hzv : z=4+r := hz9 hvv
        have hsv : s=0 := by omega
        exact Or.inl (⟨hw7,hc0,hnn,hq0,hvv,hzv,hsv⟩)
      · have hnn : n=14 := by omega
        have hvv : v=10 := by omega
        have hzv : z=6 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=0 := by omega
        exact Or.inr (Or.inl (⟨hw7,hc0,hnn,hq1,hvv,hzv,hsv⟩))
    · rcases hqCases with hq0 | hq1
      · have hnn : n=15 := by omega
        have hvv : v=11 := by omega
        have hzv : z=7 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=0 := by omega
        exact Or.inr (Or.inr (Or.inl (⟨hw7,hc1,hnn,hq0,hvv,hzv,hsv⟩)))
      · have hnn : n=15 := by omega
        have hvv : v=12 := by omega
        have hzv : z=8 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (⟨hw7,hc1,hnn,hq1,hvv,hzv,hsv⟩))))
  · rcases hcCases with hc0 | hc1
    · rcases hqCases with hq0 | hq1
      · have hnn : n=16 := by omega
        have hvv : v=13 := by omega
        have hzv : z=9 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=d := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw8,hc0,hnn,hq0,hvv,hzv,hsv⟩)))))
      · have hnn : n=16 := by omega
        have hvv : v=14 := by omega
        have hzv : z=10 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw8,hc0,hnn,hq1,hvv,hzv,hsv⟩))))))
    · rcases hqCases with hq0 | hq1
      · have hnn : n=17 := by omega
        have hvv : v=15 := by omega
        have hzv : z=11 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw8,hc1,hnn,hq0,hvv,hzv,hsv⟩)))))))
      · have hnn : n=17 := by omega
        have hvv : v=16 := by omega
        have hzv : z=12 := by
          have hh := hzhi (show 10≤v by omega)
          omega
        have hsv : s=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw8,hc1,hnn,hq1,hvv,hzv,hsv⟩))))))))
  · have hc0 : c=0 := by omega
    rcases hqCases with hq0 | hq1
    · have hnn : n=18 := by omega
      have hvv : v=17 := by omega
      have hzv : z=13 := by
        have hh := hzhi (show 10≤v by omega)
        omega
      have hsv : s=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw9,hc0,hnn,hq0,hvv,hzv,hsv⟩)))))))))
    · have hnn : n=18 := by omega
      have hvv : v=18 := by omega
      have hzv : z=14 := by
        have hh := hzhi (show 10≤v by omega)
        omega
      have hsv : s=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hw9,hc0,hnn,hq1,hvv,hzv,hsv⟩)))))))))

private theorem nine_head_row_consequences
    (w c n q v r z d s : Nat) (hr : r≤1) (hd : d≤1)
    (hrows : NineHeadRows w c n q v r z d s) :
    (w=7 → 4≤z ∧ z≤8 ∧ s=0) ∧
    (w=8 → 9≤z ∧ z≤12) ∧
    (w=9 → (z=13 ∨ z=14) ∧ s=1) ∧
    (s=0 → w=7 ∨ (w=8 ∧ c=0 ∧ q=0 ∧ v=13 ∧ z=9 ∧ d=0)) := by
  rcases hrows with
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩ |
    ⟨hw,hc,hn,hq,hv,hz,hs⟩ | ⟨hw,hc,hn,hq,hv,hz,hs⟩
  all_goals omega

abbrev NineHeadRelations (W A D Z G H : List Nat) : Prop :=
  NineHeadRows (W.headD 0) (exitCarry W.tail.reverse 1)
    (A.tail.headD 0) (exitCarry A.tail.tail.reverse 1)
    (D.tail.headD 0) (exitCarry D.tail.tail.reverse 0)
    (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0)
    (exitCarry Z.tail.reverse 0) ∧
  G.headD 0=H.headD 0+8 ∧ (H.headD 0=7 ∨ H.headD 0=8) ∧
  (W.headD 0=7 →
    4≤Z.tail.headD 0 ∧ Z.tail.headD 0≤8 ∧ G.headD 0=15 ∧ H.headD 0=7) ∧
  (W.headD 0=8 → 9≤Z.tail.headD 0 ∧ Z.tail.headD 0≤12) ∧
  (W.headD 0=9 →
    (Z.tail.headD 0=13 ∨ Z.tail.headD 0=14) ∧ G.headD 0=16 ∧ H.headD 0=8) ∧
  (H.headD 0=7 →
    W.headD 0=7 ∨
      (W.headD 0=8 ∧ exitCarry W.tail.reverse 1=0 ∧
       exitCarry A.tail.tail.reverse 1=0 ∧ D.tail.headD 0=13 ∧
       Z.tail.headD 0=9 ∧ exitCarry Z.tail.tail.reverse 0=0))

/-- The ten rows retain the actual suffix carries. In the sole neutral
second-nine row, the phase51 head is controlled by the same R.reverse0. -/
theorem nine_downstream_head_rows
    (W V A D Z G H : List Nat)
    (hwords : NineDownstreamWords W V A D Z G H) :
    NineDownstreamWords W V A D Z G H ∧ NineHeadRelations W A D Z G H := by
  have hkeep := hwords
  obtain ⟨w,n,v,z,s,P,E,F,Y,R,X,J,hWword,hw,hP,hPne,hPf,hsource,
    hn,hnlo,hnhi,hEword,hE,hEne,hNword,hVform,hAform,hFword,
    hF,hFne,hFlen,hFf,hv,hvlo,hvhi,hYword,hY,hDform,hz,
    hzlo,hzhi,hz9,hzhigh,hZform,hR,hRne,hRlen,hres48,hRf,
    hsdef,hs,hXword,hX,hGform,hHform,hres50⟩ := hwords
  have hc : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hq : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hr : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hd : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hsquot : s=(z+exitCarry R.reverse 0)/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hsdef
  have hrows := actual_nine_head_rows w (exitCarry P.reverse 1) n
    (exitCarry F.reverse 1) v (exitCarry Y.reverse 0) z
    (exitCarry R.reverse 0) s hw hc hq hr hd hsource hn hv hz9 hzhigh hsquot
  have hcns := nine_head_row_consequences w (exitCarry P.reverse 1) n
    (exitCarry F.reverse 1) v (exitCarry Y.reverse 0) z
    (exitCarry R.reverse 0) s hr hd hrows
  have hactualRows :
      NineHeadRows (W.headD 0) (exitCarry W.tail.reverse 1)
        (A.tail.headD 0) (exitCarry A.tail.tail.reverse 1)
        (D.tail.headD 0) (exitCarry D.tail.tail.reverse 0)
        (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0)
        (exitCarry Z.tail.reverse 0) := by
    have hh := hrows
    rw [hsdef] at hh
    simpa only [hWword,hAform,hDform,hZform,List.headD_cons,List.tail_cons] using hh
  refine ⟨hkeep,hactualRows,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hGform,hHform,List.headD_cons] using
      (show 15+s=(7+s)+8 by omega)
  · simpa only [hHform,List.headD_cons] using
      (show 7+s=7 ∨ 7+s=8 by omega)
  · simpa only [hWword,hZform,hGform,hHform,List.headD_cons,List.tail_cons] using
      (show w=7 → 4≤z ∧ z≤8 ∧ 15+s=15 ∧ 7+s=7 by
        intro hw7
        have hh := hcns.1 hw7
        omega)
  · simpa only [hWword,hZform,List.headD_cons,List.tail_cons] using hcns.2.1
  · simpa only [hWword,hZform,hGform,hHform,List.headD_cons,List.tail_cons] using
      (show w=9 → (z=13 ∨ z=14) ∧ 15+s=16 ∧ 7+s=8 by
        intro hw9
        have hh := hcns.2.2.1 hw9
        omega)
  · simpa only [hWword,hAform,hDform,hZform,hHform,List.headD_cons,List.tail_cons] using
      (show 7+s=7 → w=7 ∨
        (w=8 ∧ exitCarry P.reverse 1=0 ∧ exitCarry F.reverse 1=0 ∧
         v=13 ∧ z=9 ∧ exitCarry R.reverse 0=0) by
        intro hh
        have hs0 : s=0 := by omega
        exact hcns.2.2.2 hs0)

abbrev ThreeLaterHeadTrace (Q : Nat → List Nat) : Prop :=
  NineHeadRelations (Q 45).tail.tail (Q 47) (Q 48) (Q 49) (Q 50) (Q 51)

/-- Preserve the entire eight-field producer on the same original Q.
The head correlations only project its already identified W/F/Y/R words. -/
theorem returning_phase43_three_later_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q := by
  have hprior := returning_phase43_three_later Q h hsix hp hk3
  have htrace := hprior.2.2.2.2.2.2.2
  obtain ⟨U,W,h45,hUword,hThree,hwords⟩ := htrace
  have hrows := (nine_downstream_head_rows W (Q 46) (Q 47)
    (Q 48) (Q 49) (Q 50) (Q 51) hwords).2
  have hWactual : (Q 45).tail.tail=W := by
    simp only [h45,hUword,List.tail_cons]
  have hnew : ThreeLaterHeadTrace Q := by
    simpa only [ThreeLaterHeadTrace,hWactual] using hrows
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2.1,hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2,hnew⟩

#print axioms nine_downstream_head_rows
#print axioms returning_phase43_three_later_rows
end PhaseFortyThreeThreeLaterRows
end UniformCapLeftTailDynamics
