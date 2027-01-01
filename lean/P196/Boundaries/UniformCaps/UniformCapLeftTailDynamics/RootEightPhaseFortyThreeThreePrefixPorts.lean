import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTripleSources
import Lean.PrivateName

/-! Preserve the actual source and target prefix ports in the complete
phase50/52 trailing join. The shorter equation retains its nested inlet;
the preceding source cell is constrained by its real forward carry. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeLaterRows
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeThreeHeadSeven
open PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeFiveFollowing
open PhaseFortyThreeThreeTrailingSources PhaseFortyThreeThreeTrailingPairs
open PhaseFortyThreeThreeTargetPairs PhaseFortyThreeThreeTripleSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreePrefixPorts

macro "ffba_three_prefix_remove_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTripleSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTripleSources.residual_remove_last))

abbrev SourceBeforePairRows (p q c : Nat) : Prop :=
  (p=2 ∧ ((q=0 ∧ c=0) ∨ q=1 ∨ q=2 ∨
    (q=5 ∧ c=1) ∨ q=6 ∨ (q=7 ∧ c=0))) ∨
  (p=4 ∧ ((q=1 ∧ c=1) ∨ q=2 ∨ q=4 ∨ q=6 ∨
    (q=7 ∧ c=0) ∨ (q=8 ∧ c=1) ∨ (q=9 ∧ c=0))) ∨
  (p=6 ∧ ((q=9 ∧ c=1) ∨ (q=10 ∧ c=0) ∨ q=11 ∨ q=12 ∨
    (q=14 ∧ c=1) ∨ (q=15 ∧ c=1) ∨ q=16 ∨ (q=17 ∧ c=0))) ∨
  (p=8 ∧ ((q=11 ∧ c=1) ∨ q=12 ∨ (q=14 ∧ c=0) ∨
    q=16 ∨ (q=17 ∧ c=0) ∨ (q=18 ∧ c=1))) ∨
  (p=12 ∧ ((q=0 ∧ c=1) ∨ q=1 ∨ (q=2 ∧ c=0) ∨ q=5 ∨ q=6)) ∨
  (p=14 ∧ (q=1 ∨ (q=2 ∧ c=0) ∨ (q=3 ∧ c=1) ∨
    (q=4 ∧ c=0) ∨ (q=5 ∧ c=1) ∨ q=6 ∨ q=8 ∨ (q=9 ∧ c=0))) ∨
  (p=16 ∧ ((q=9 ∧ c=1) ∨ (q=10 ∧ c=1) ∨ q=11 ∨
    (q=12 ∧ c=0) ∨ (q=14 ∧ c=0) ∨ q=15 ∨ q=16)) ∨
  (p=18 ∧ (q=11 ∨ (q=12 ∧ c=0) ∨ (q=13 ∧ c=1) ∨
    (q=15 ∧ c=1) ∨ q=16 ∨ q=18))

private theorem paired_terminal_quotients
    (d p c a x j : Nat) (hrows : TrailingPairRows d p c a x j) :
    d/10=0 ∧ (j+1)/10=1 := by
  rcases hrows with
    ⟨rfl,_,_,_,_,rfl⟩|⟨rfl,_,_,_,_,rfl⟩|
    ⟨rfl,_,_,_,_,rfl⟩|⟨rfl,_,_,_,_,rfl⟩|
    ⟨rfl,_,_,_,_,rfl⟩|⟨rfl,_,_,_,_,rfl⟩|
    ⟨rfl,_,_,_,_,rfl⟩|⟨rfl,_,_,_,_,rfl⟩ <;> decide

private theorem source_before_pair_scalar
    (p q c d a x j b : Nat) (hq : q≤18) (hc : c≤1)
    (hrows : TrailingPairRows d p ((q+c)/10) a x j)
    (hb : b=(q+c)%10+(q+p/10)%10)
    (hfamily : EarlierAlignedCells a b) : SourceBeforePairRows p q c := by
  rcases hrows with
    ⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,hquot,rfl,rfl,rfl⟩|⟨rfl,rfl,hquot,rfl,rfl,rfl⟩
  all_goals
    first
    | refine Or.inl ⟨rfl,?_⟩
    | refine Or.inr (Or.inl ⟨rfl,?_⟩)
    | refine Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))
    | refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))
    | refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))
    | refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))))
    | refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))))))
    | refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,?_⟩))))))
  all_goals
    simp only [Nat.reduceDiv,Nat.add_zero] at hb
    by_cases hq8 : q≤8
    · have hqc : (q+c)%10=q+c := Nat.mod_eq_of_lt (by
        clear hfamily hb hquot
        omega)
      have hq0 : q%10=q := Nat.mod_eq_of_lt (by
        clear hfamily hb hquot
        omega)
      have hq1 : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by
        clear hfamily hb hquot
        omega)
      simp only [hqc,hq0,hq1] at hb
      clear hqc hq0 hq1
      rcases hfamily with ⟨ha,hfamily⟩|⟨ha,hfamily⟩|
        ⟨ha,hfamily⟩|⟨ha,hfamily⟩
      all_goals omega
    · by_cases hq9 : q=9
      · have hcc : c=0 ∨ c=1 := by
          clear hfamily hb hquot
          omega
        rcases hcc with rfl|rfl
        all_goals
          simp only [hq9,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb hquot <;>
            rcases hfamily with ⟨ha,hfamily⟩|⟨ha,hfamily⟩|
              ⟨ha,hfamily⟩|⟨ha,hfamily⟩ <;> omega
      · have hq10 : 10≤q := by
          clear hfamily hb hquot
          omega
        have hqc : (q+c)%10=q+c-10 := by
          clear hfamily hb hquot
          omega
        have hq0 : q%10=q-10 := by
          clear hfamily hb hquot
          omega
        have hq1 : (q+1)%10=q-9 := by
          clear hfamily hb hquot
          omega
        simp only [hqc,hq0,hq1] at hb
        clear hqc hq0 hq1
        rcases hfamily with ⟨ha,hfamily⟩|⟨ha,hfamily⟩|
          ⟨ha,hfamily⟩|⟨ha,hfamily⟩
        all_goals omega

private theorem residual_remove_two
    (C H : List Nat) (b a low high pad headpad g j : Nat)
    (hmap :
      List.zipWith (·+·) (digits ((C++[b])++[a]) low++[pad])
        (headpad::(digits ((C++[b])++[a]).reverse high).reverse)=
          (H++[g])++[j]) :
    List.zipWith (·+·) (digits C low++[(b+exitCarry C low)%10])
      (headpad::(digits C.reverse ((b+(a+high)/10)/10)).reverse)=H := by
  have hfirst := ffba_three_prefix_remove_last (C++[b]) (H++[g]) a
    low high pad headpad j hmap
  exact ffba_three_prefix_remove_last C H b low ((a+high)/10)
    ((a+exitCarry (C++[b]) low)%10) headpad g hfirst

abbrev Phase50PrefixPorts (D X J Y S : List Nat) : Prop :=
  Phase50TripleSources D X J Y S ∧
    exitCarry D.reverse 0=0 ∧ exitCarry J.reverse 1=1 ∧
    ∃ (E C H : List Nat) (q p d b a x g j : Nat),
      D=E++[q,p,d] ∧ X=C++[b,a,x] ∧ J=H++[g,j] ∧
      bounded E ∧ bounded C ∧ bounded H ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned E 0 ((q+p/10)/10) ∧
      b=(q+exitCarry E 0)%10+(q+p/10)%10 ∧
      g=(a+(b+exitCarry C 1)/10)%10+(b+(a+x/10)/10)%10 ∧
      TrailingPairRows d p ((q+exitCarry E 0)/10) a x j ∧
      TargetPrecedingRows j g (exitCarry H 0) ∧ EarlierAlignedCells a b ∧
      SourceBeforePairRows p q (exitCarry E 0) ∧
      exitCarry E.reverse ((q+p/10)/10)=0 ∧
      exitCarry H.reverse ((g+1)/10)=1 ∧
      H.length=E.length+1 ∧ H≠[] ∧
      List.zipWith (·+·) (digits C 1++[(b+exitCarry C 1)%10])
        (((15+exitCarry X.reverse 0)%10)::
          (digits C.reverse ((b+(a+x/10)/10)/10)).reverse)=H

/-- The complete parent remains intact. E and C may be empty; the exact
length equality derives H nonempty and is not an additional premise. -/
theorem phase50_complete_prefix_ports
    (D X J Y S : List Nat) (hD : bounded D)
    (hDr : exitCarry D.reverse 0=0) (hJr : exitCarry J.reverse 1=1)
    (htriple : Phase50TripleSources D X J Y S) :
    Phase50PrefixPorts D X J Y S := by
  have hsave := htriple
  obtain ⟨h50,h52,hmap50,hmap52,E,C,H,q,p,d,b,a,x,g,j,
    hDword,hXword,hJword,hE,hC,hH,hCword,hb,hg,hrows,hfamily,hcells,hcut⟩ :=
      htriple
  have hq : q≤18 := by
    apply hD q
    rw [hDword]
    exact List.mem_append_right E List.mem_cons_self
  have hc : exitCarry E 0≤1 := exit_bound E 0 (by decide) hE
  have hsourceRows := source_before_pair_scalar p q (exitCarry E 0) d a x j b
    hq hc hrows hb hcells
  have hquot := paired_terminal_quotients d p ((q+exitCarry E 0)/10) a x j hrows
  have hEr : exitCarry E.reverse ((q+p/10)/10)=0 := by
    have hh := hDr
    rw [hDword] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,Nat.add_zero,hquot.1] using hh
  have hHr : exitCarry H.reverse ((g+1)/10)=1 := by
    have hh := hJr
    rw [hJword] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,hquot.2] using hh
  have hcutTwo :
      List.zipWith (·+·)
        (digits ((C++[b])++[a]) 1++[(x+exitCarry (C++[b,a]) 1)%10])
        (((15+exitCarry X.reverse 0)%10)::
          (digits ((C++[b])++[a]).reverse (x/10)).reverse)=
            (H++[g])++[j] := by
    simpa only [hJword,List.append_assoc,List.cons_append,List.nil_append]
      using hcut
  have hprefix := residual_remove_two C H b a 1 (x/10)
    ((x+exitCarry (C++[b,a]) 1)%10) ((15+exitCarry X.reverse 0)%10)
    g j hcutTwo
  have hClen : C.length=E.length := by
    rw [hCword]
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hHlen : H.length=E.length+1 := by
    have hh := congrArg List.length hprefix
    simpa only [List.length_zipWith,List.length_append,List.length_cons,
      List.length_nil,digits_length,List.length_reverse,Nat.min_self,
      Nat.reduceAdd,hClen] using hh.symm
  have hHne : H≠[] := by
    intro hnil
    simp only [hnil,List.length_nil] at hHlen <;> omega
  exact ⟨hsave,hDr,hJr,E,C,H,q,p,d,b,a,x,g,j,hDword,hXword,hJword,
    hE,hC,hH,hCword,hb,hg,hrows,hfamily,hcells,hsourceRows,hEr,hHr,
    hHlen,hHne,hprefix⟩

abbrev ThreePrefixPortTrace (Q : Nat → List Nat) : Prop :=
  Phase50PrefixPorts (Q 49).tail (Q 50).tail (Q 51).tail
    (Q 52).tail (Q 53).tail

theorem returning_phase43_three_prefix_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q ∧ ThreeSameJTrace Q ∧
      ((Q 53).tail.headD 0=5 →
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q ∧ ThreeTrailingPairsTrace Q ∧ ThreeTargetPairsTrace Q ∧ ThreeTripleSourcesTrace Q ∧ ThreePrefixPortTrace Q := by
  have hprior := returning_phase43_three_triple_sources Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hTriple⟩ := hprior
  have hnew : ThreePrefixPortTrace Q := by
    obtain ⟨z,R,X,J,Y,S,h49,h50word,h51,h52,h53,hR,hRne,hX,hJ,hJne,
      hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
      hrows52,hrows50,hS9⟩ := hSame
    have hlate : FortySixFiftyTrace Q := hHead12.2.2.2.2.2.1
    obtain ⟨hEdges,U0,h45old,hUold,hUneold,hUrold,h45rold,h46old,
      h46bounded,h47bounded,h48bounded,h49bounded,h50bounded,hm46old,
      h47fold,h47rold,h48old,hm48old,h49fold,h49rold,h50old,hm50old⟩ := hlate
    have hD : bounded (z::R) := by
      intro a ha
      apply h49bounded a
      rw [h49]
      exact List.mem_cons_of_mem 7 ha
    have htripleCut : Phase50TripleSources (z::R) X J Y S := by
      simpa only [ThreeTripleSourcesTrace,h49,h50word,h51,h52,h53,
        List.tail_cons] using hTriple
    have hraw := phase50_complete_prefix_ports (z::R) X J Y S
      hD hzr hJr htripleCut
    simpa only [ThreePrefixPortTrace,h49,h50word,h51,h52,h53,List.tail_cons]
      using hraw
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hTriple,hnew⟩

#print axioms phase50_complete_prefix_ports
#print axioms returning_phase43_three_prefix_ports
end PhaseFortyThreeThreePrefixPorts
end UniformCapLeftTailDynamics
