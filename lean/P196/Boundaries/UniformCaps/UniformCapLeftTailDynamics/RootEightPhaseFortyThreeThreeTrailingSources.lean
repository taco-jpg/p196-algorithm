import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing

/-! Right-boundary sources of the SAME phase50/52 J word.
Both complete terminal16/10 equations and the original physical trace
are retained. The correlated carries belong to the actual prefixes. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeTrailingSources

private theorem nonempty_snoc
    (A : List Nat) (hA : A≠[]) : ∃ P a, A=P++[a] := by
  cases hr : A.reverse with
  | nil =>
    have hh := congrArg List.reverse hr
    have hnil : A=[] := by
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    exact False.elim (hA hnil)
  | cons a P =>
    refine ⟨P.reverse,a,?_⟩
    have hh := congrArg List.reverse hr
    simpa only [List.reverse_reverse,List.reverse_cons] using hh

private theorem aligned_snoc
    (P : List Nat) (a low high : Nat) :
    N152CarrySeparation.NeutralRunInverse.aligned (P++[a]) low high =
      N152CarrySeparation.NeutralRunInverse.aligned P low ((a+high)/10)++
        [(a+exitCarry P low)%10+(a+high)%10] := by
  have hsingle :
      N152CarrySeparation.NeutralRunInverse.aligned [a]
        (exitCarry P low) high =
        [(a+exitCarry P low)%10+(a+high)%10] := by rfl
  have hexit : exitCarry [a].reverse high=(a+high)/10 := by rfl
  simpa only [hsingle,hexit] using aligned_append P [a] low high

private theorem residual_last_cell
    (P T : List Nat) (a low high pad headpad terminal : Nat)
    (hmap :
      List.zipWith (·+·) (digits (P++[a]) low++[pad])
        (headpad::(digits (P++[a]).reverse high).reverse)=T++[terminal]) :
    pad+(a+high)%10=terminal := by
  let F := List.zipWith (fun a b : Nat => a+b)
    (digits P low++[(a+exitCarry P low)%10])
    (headpad::(digits P.reverse ((a+high)/10)).reverse)
  have hlo : digits (P++[a]) low=
      digits P low++[(a+exitCarry P low)%10] :=
    digits_append P [a] low
  have hhi : (digits (P++[a]).reverse high).reverse=
      (digits P.reverse ((a+high)/10)).reverse++[(a+high)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,digits]
  have hlen : (digits P low++[(a+exitCarry P low)%10]).length=
      (headpad::(digits P.reverse ((a+high)/10)).reverse).length := by
    simp [digits_length]
  have hfactor :
      List.zipWith (·+·) (digits (P++[a]) low++[pad])
        (headpad::(digits (P++[a]).reverse high).reverse)=
      F++[pad+(a+high)%10] := by
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [pad]) (l₂' := [(a+high)%10]) hlen
    simpa only [F,List.cons_append] using hz
  have hh := congrArg (fun A : List Nat => A.reverse.headD 0)
    (hfactor.symm.trans hmap)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.headD_cons] using hh

private theorem phase52_trailing_scalar
    (j c y e f : Nat)
    (hj : j≤18) (hc : c≤1) (hy : y≤18) (he : e≤1)
    (hsource : (j+c)/10=1)
    (halign : y=(j+c)%10+(j+1)%10)
    (hf : f=(y+e)/10)
    (hterminal : 4+f+(y+1)%10=10) :
    (j=12 ∧ c=0 ∧ y=5 ∧ f=0) ∨
      (j=16 ∧ c=1 ∧ y=14 ∧ f=1) := by
  have hfbit : f≤1 := by omega
  have hyrows : (y=5 ∧ f=0) ∨ (y=14 ∧ f=1) := by
    by_cases hlow : y<10
    · have hynine : y≠9 := by
        intro h9
        have hh := hterminal
        simp only [h9,Nat.reduceAdd,Nat.reduceMod] at hh
        omega
      have hy8 : y≤8 := by omega
      have hf0 : f=0 := by omega
      have hym : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      have hy5 : y=5 := by
        rw [hym] at hterminal
        omega
      exact Or.inl ⟨hy5,hf0⟩
    · have hy10 : 10≤y := by omega
      have hf1 : f=1 := by omega
      have hym : (y+1)%10=y-9 := by omega
      have hy14 : y=14 := by
        rw [hym] at hterminal
        omega
      exact Or.inr ⟨hy14,hf1⟩
  have hj9 : 9≤j := by omega
  have hjnot9 : j≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    have hy0 : y=0 := by
      simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using halign
    rcases hyrows with hrow|hrow <;> omega
  have hj10 : 10≤j := by omega
  have hjc : (j+c)%10=j+c-10 := by omega
  have hjp : (j+1)%10=j-9 := by omega
  have hlinear : y+19=2*j+c := by
    rw [hjc,hjp] at halign
    omega
  rcases hyrows with ⟨hy5,hf0⟩|⟨hy14,hf1⟩
  · exact Or.inl ⟨by omega,by omega,hy5,hf0⟩
  · exact Or.inr ⟨by omega,by omega,hy14,hf1⟩

private theorem phase50_trailing_scalar
    (a c x e f : Nat)
    (hc : c≤1) (hx : x≤18) (he : e≤1)
    (hsource : (a+c)/10=0)
    (halign : x=(a+c)%10+a%10)
    (hf : f=(x+e)/10)
    (hterminal : 8+f+x%10=16) :
    (a=4 ∧ c=0 ∧ x=8 ∧ f=0) ∨
      (a=8 ∧ c=1 ∧ x=17 ∧ f=1) := by
  have hac : a+c<10 := by omega
  have ha : a<10 := by omega
  have hacm : (a+c)%10=a+c := Nat.mod_eq_of_lt hac
  have ham : a%10=a := Nat.mod_eq_of_lt ha
  have hlinear : x=2*a+c := by
    rw [hacm,ham] at halign
    omega
  have hfbit : f≤1 := by omega
  by_cases hlow : x<10
  · have hxm : x%10=x := Nat.mod_eq_of_lt hlow
    have hx8 : x≤8 := by
      rw [hxm] at hterminal
      omega
    have hf0 : f=0 := by omega
    have hxeq : x=8 := by
      rw [hxm] at hterminal
      omega
    exact Or.inl ⟨by omega,by omega,hxeq,hf0⟩
  · have hx10 : 10≤x := by omega
    have hf1 : f=1 := by omega
    have hxm : x%10=x-10 := by omega
    have hxeq : x=17 := by
      rw [hxm] at hterminal
      omega
    exact Or.inr ⟨by omega,by omega,hxeq,hf1⟩

abbrev Phase52TrailingSources (J Y : List Nat) : Prop :=
  ∃ P A j y,
    J=P++[j] ∧ Y=A++[y] ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned P 0 ((j+1)/10) ∧
    ((j=12 ∧ exitCarry P 0=0 ∧ y=5 ∧ exitCarry Y 1=0) ∨
      (j=16 ∧ exitCarry P 0=1 ∧ y=14 ∧ exitCarry Y 1=1))

/-- The entire terminal10 equation determines the right boundary of
the SAME J and Y. Their initial segments may be empty. -/
theorem phase52_complete_trailing_sources
    (J Y S : List Nat) (hJ : bounded J) (hY : bounded Y)
    (hJf : exitCarry J 0=1)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hmap : phase52FifteenResidual Y=S++[10]) :
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
      phase52FifteenResidual Y=S++[10] ∧
      exitCarry J 0=1 ∧ Phase52TrailingSources J Y := by
  have hJne : J≠[] := by
    intro hnil
    have hbad : (0:Nat)=1 := by
      simpa only [hnil,exitCarry] using hJf
    omega
  obtain ⟨P,j,hJshape⟩ := nonempty_snoc J hJne
  have hP : bounded P := by
    intro a ha
    apply hJ a
    rw [hJshape]
    exact List.mem_append_left _ ha
  have hj : j≤18 := by
    apply hJ j
    rw [hJshape]
    exact List.mem_append_right P List.mem_cons_self
  let c := exitCarry P 0
  let A := N152CarrySeparation.NeutralRunInverse.aligned P 0 ((j+1)/10)
  let y := (j+c)%10+(j+1)%10
  have hYshape : Y=A++[y] := by
    have hh := hYword
    rw [hJshape] at hh
    exact hh.trans (aligned_snoc P j 0 1)
  have hA : bounded A := by
    intro a ha
    apply hY a
    rw [hYshape]
    exact List.mem_append_left _ ha
  have hy : y≤18 := by
    apply hY y
    rw [hYshape]
    exact List.mem_append_right A List.mem_cons_self
  let e := exitCarry A 1
  have hc : c≤1 := exit_bound P 0 (by decide) hP
  have he : e≤1 := exit_bound A 1 (by decide) hA
  have hsource : (j+c)/10=1 := by
    simpa only [hJshape,exit_append,exitCarry,c] using hJf
  have hf : exitCarry Y 1=(y+e)/10 := by
    simp only [hYshape,exit_append,exitCarry,e]
  have hterminal : 4+exitCarry Y 1+(y+1)%10=10 := by
    apply residual_last_cell A S y 1 1
      (4+exitCarry Y 1) (5+exitCarry Y.reverse 1) 10
    simpa only [phase52FifteenResidual,hYshape] using hmap
  have hrows := phase52_trailing_scalar j c y e (exitCarry Y 1)
    hj hc hy he hsource rfl hf hterminal
  refine ⟨hYword,hmap,hJf,P,A,j,y,hJshape,hYshape,rfl,?_⟩
  simpa only [c] using hrows

abbrev Phase50TrailingSources (D X : List Nat) : Prop :=
  ∃ P A d x,
    D=P++[d] ∧ X=A++[x] ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned P 0 (d/10) ∧
    ((d=4 ∧ exitCarry P 0=0 ∧ x=8 ∧ exitCarry X 1=0) ∨
      (d=8 ∧ exitCarry P 0=1 ∧ x=17 ∧ exitCarry X 1=1))

/-- The literal terminal16 excludes the empty source before extracting
the same final source cell. The true aligned reverse inlet remains0. -/
theorem phase50_complete_trailing_sources
    (D X J : List Nat) (hD : bounded D) (hX : bounded X)
    (hDf : exitCarry D 0=0)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (hmap : phase50SevenResidual X 15=J++[16]) :
    X=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 ∧
      phase50SevenResidual X 15=J++[16] ∧
      exitCarry D 0=0 ∧ Phase50TrailingSources D X := by
  have hDne : D≠[] := by
    intro hnil
    have hXnil : X=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hXword
    have hh := congrArg (fun A : List Nat => A.reverse.headD 0) hmap
    have hbad : (14:Nat)=16 := by
      simpa only [hXnil,phase50SevenResidual,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.reverse_append,List.reverse_cons,
        List.cons_append,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
        using hh
    omega
  obtain ⟨P,d,hDshape⟩ := nonempty_snoc D hDne
  have hP : bounded P := by
    intro a ha
    apply hD a
    rw [hDshape]
    exact List.mem_append_left _ ha
  let c := exitCarry P 0
  let A := N152CarrySeparation.NeutralRunInverse.aligned P 0 (d/10)
  let x := (d+c)%10+d%10
  have hXshape : X=A++[x] := by
    have hh := hXword
    rw [hDshape] at hh
    have hs := aligned_snoc P d 0 0
    have hsingle : N152CarrySeparation.NeutralRunInverse.aligned (P++[d]) 0 0=
        A++[x] := by
      simpa only [A,x,c,Nat.add_zero] using hs
    exact hh.trans hsingle
  have hA : bounded A := by
    intro a ha
    apply hX a
    rw [hXshape]
    exact List.mem_append_left _ ha
  have hx : x≤18 := by
    apply hX x
    rw [hXshape]
    exact List.mem_append_right A List.mem_cons_self
  let e := exitCarry A 1
  have hc : c≤1 := exit_bound P 0 (by decide) hP
  have he : e≤1 := exit_bound A 1 (by decide) hA
  have hsource : (d+c)/10=0 := by
    simpa only [hDshape,exit_append,exitCarry,c] using hDf
  have hf : exitCarry X 1=(x+e)/10 := by
    simp only [hXshape,exit_append,exitCarry,e]
  have hterminal : 8+exitCarry X 1+x%10=16 := by
    have hterm : 8+exitCarry X 1+(x+0)%10=16 := by
      apply residual_last_cell A J x 1 0
        (8+exitCarry X 1) ((15+exitCarry X.reverse 0)%10) 16
      simpa only [phase50SevenResidual,hXshape] using hmap
    simpa only [Nat.add_zero] using hterm
  have hrows := phase50_trailing_scalar d c x e (exitCarry X 1)
    hc hx he hsource rfl hf hterminal
  refine ⟨hXword,hmap,hDf,P,A,d,x,hDshape,hXshape,rfl,?_⟩
  simpa only [c] using hrows

abbrev ThreeTrailingTrace (Q : Nat → List Nat) : Prop :=
  Phase50TrailingSources (Q 49).tail (Q 50).tail ∧
    Phase52TrailingSources (Q 51).tail (Q 52).tail

/-- Retain all twelve old predicates and identify the right boundaries
through the same literal Q49/Q50/Q51/Q52 tails. -/
theorem returning_phase43_three_trailing_sources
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
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q := by
  have hprior := returning_phase43_three_five_following Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing⟩ := hprior
  have hnew : ThreeTrailingTrace Q := by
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
    have hDf : exitCarry (z::R) 0=0 := by
      simpa only [h49,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h49fold
    have hraw50 := phase50_complete_trailing_sources
      (z::R) X J hD hX hDf hXword hmap50
    have hraw52 := phase52_complete_trailing_sources
      J Y S hJ hY hJf hYword hmap52
    have hcuts : Phase50TrailingSources (z::R) X ∧
        Phase52TrailingSources J Y := ⟨hraw50.2.2.2,hraw52.2.2.2⟩
    simpa only [ThreeTrailingTrace,h49,h50word,h51,h52,List.tail_cons]
      using hcuts
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hnew⟩

#print axioms phase52_complete_trailing_sources
#print axioms phase50_complete_trailing_sources
#print axioms returning_phase43_three_trailing_sources
end PhaseFortyThreeThreeTrailingSources
end UniformCapLeftTailDynamics
