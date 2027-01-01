import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreePrefixPorts
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! Join the existing K3 suffix to the universal complete phase54--60
maps on the same Q53 word. The phase50/52 terminal equations and every
prior physical predicate remain intact. These are necessary source
conditions; no surviving row is asserted to be realizable. -/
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
open PhaseFortyThreeThreePrefixPorts
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeSixtySources

def ThreeSixtyRows (s t q a d : Nat) : Prop :=
  (s=5 ∧ t=1 ∧ q=0 ∧ a=11 ∧ d=3) ∨
  (s=7 ∧ t=0 ∧ q=0 ∧ a=14 ∧ d=9) ∨
  (s=7 ∧ t=0 ∧ q=1 ∧ a=14 ∧ d=10) ∨
  (s=7 ∧ t=1 ∧ q=1 ∧ a=15 ∧ d=12)

def ThreeSixtyPhase52Rows (j c y s e : Nat) : Prop :=
  (j=9 ∧ c=1 ∧ y=9 ∧ s=5 ∧ e=0) ∨
  (j=10 ∧ c=1 ∧ y=1 ∧ s=7) ∨
  (j=14 ∧ c=1 ∧ y=9 ∧ s=5 ∧ e=0) ∨
  (j=15 ∧ c=0 ∧ y=10 ∧ s=7)

def ThreeSixtyPhase50Rows (z r x j c : Nat) : Prop :=
  (z=4 ∧ r=0 ∧ x=8 ∧ j=14 ∧ c=1) ∨
  (z=6 ∧ r=0 ∧ x=12 ∧ j=9 ∧ c=1) ∨
  (z=6 ∧ r=1 ∧ x=13 ∧ j=10 ∧ c=1) ∨
  (z=8 ∧ r=1 ∧ x=17 ∧ j=14 ∧ c=1) ∨
  (z=9 ∧ r=0 ∧ x=18 ∧ j=15 ∧ c=0)

private theorem phase54_high_source_head
    (a : Nat) (V : List Nat) (ha : 10≤a) (ha' : a≤18)
    (hV : bounded V) : (phase54Prefix (a::V)).headD 0=a := by
  have hr : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hdiv : (a+exitCarry V.reverse 0)/10=1 := by omega
  have hsum : (a+1)%10+(8+1)=a := by omega
  have hrev : exitCarry (a::V).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (a+exitCarry V.reverse 0)/10=1
    exact hdiv
  simp only [phase54Prefix,hrev,digits,List.cons_append,
    List.zipWith_cons_cons,List.headD_cons,hsum]

private theorem three_sixty_scalar
    (s t q a d : Nat) (hs : 5≤s) (ht : t≤1) (hq : q≤1)
    (hst : s+t<10) (hfive : s=5 → t=1)
    (ha : a=2*s+t) (hd : d=(a+1)%10+(a+q)%10)
    (hset : d=1 ∨ d=3 ∨ d=9 ∨ d=10 ∨ d=12) :
    ThreeSixtyRows s t q a d := by
  have ha10 : 10≤a := by omega
  have ha18 : a≤18 := by omega
  have hm1 : (a+1)%10=a-9 := by omega
  have hm2 : (a+q)%10=a+q-10 := by omega
  have hlinear : d+19=2*a+q := by
    rw [hm1,hm2] at hd
    omega
  rcases hset with h1 | h3 | h9 | h10 | h12
  all_goals
    unfold ThreeSixtyRows
    omega

private theorem phase50_phase52_reduced_rows
    (z r x j c y s e t q a d : Nat) (he : e≤1)
    (hsixty : ThreeSixtyRows s t q a d)
    (h52 : FifteenNineSourceRows j c y s e)
    (h50 : SevenTailSourceRows z r x j c) :
    ThreeSixtyPhase52Rows j c y s e ∧
      ThreeSixtyPhase50Rows z r x j c := by
  have hs : s=5 ∨ s=7 := by
    rcases hsixty with ⟨hs,_,_,_,_⟩ | ⟨hs,_,_,_,_⟩ |
      ⟨hs,_,_,_,_⟩ | ⟨hs,_,_,_,_⟩ <;> omega
  have h52new : ThreeSixtyPhase52Rows j c y s e := by
    rcases h52 with h | h | h | h | h | h | h | h | h
    all_goals
      simp only [ThreeSixtyPhase52Rows]
      omega
  refine ⟨h52new,?_⟩
  rcases h50 with h | h | h | h | h | h
  all_goals
    simp only [ThreeSixtyPhase52Rows] at h52new
    simp only [ThreeSixtyPhase50Rows]
    omega

abbrev ThreeSixtySourceTrace (Q : Nat → List Nat) : Prop :=
  ∃ (z s t q a d : Nat) (R X J Y S T V B : List Nat),
    Q 49=7::z::R ∧ Q 50=15::X ∧ Q 51=7::J ∧
    Q 52=15::Y ∧ Q 53=9::S ∧ S=s::T ∧
    Q 54=(a::V)++[2] ∧ Q 55=a::B ∧
    Q 56=d::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    bounded R ∧ bounded X ∧ bounded J ∧ bounded Y ∧ bounded S ∧
    bounded T ∧ T≠[] ∧ bounded V ∧ bounded B ∧ B≠[] ∧
    t=exitCarry T.reverse 1 ∧ q=exitCarry B.reverse 0 ∧
    exitCarry S.reverse 1=0 ∧ exitCarry T 0=1 ∧ exitCarry B 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    a=2*s+t ∧ d=(a+1)%10+(a+q)%10 ∧
    phase54Prefix (a::V)=a::B ∧ B.length=V.length+1 ∧
    phase50SevenResidual X 15=J++[16] ∧
    phase52FifteenResidual Y=S++[10] ∧
    ThreeSixtyRows s t q a d ∧
    ThreeSixtyPhase52Rows (J.headD 0) (exitCarry J.tail.reverse 1)
      (Y.headD 0) s (exitCarry Y.tail.reverse 1) ∧
    ThreeSixtyPhase50Rows z (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1)

/-- The universal phase54--60 record is joined through the literal Q53.
All suffixes and carry values below are those of the existing K3 trace.
The nonempty following words are derived from the actual forward ports. -/
theorem three_same_j_sixty_sources
    (Q : Nat → List Nat) (hSame : ThreeSameJTrace Q)
    (hFollowing : (Q 53).tail.headD 0=5 →
      exitCarry (Q 53).tail.tail.reverse 1=1)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) :
    ThreeSixtySourceTrace Q := by
  obtain ⟨z,R,X,J,Y,S,h49,h50word,h51,h52,h53,hR,hRne,hX,hJ,hJne,
    hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
    hrows52,hrows50,hS9⟩ := hSame
  obtain ⟨hEdges,h54bounded,h55bounded,h56bounded,hmap54,h54f,h55f,
    h55r,h56aligned,T0,V0,h53T,hT0,hT0ne,hT0r,hT0f,hV0word,
    hV0,hV0ne,hV0len,h54V0,hV0map⟩ := h54
  have hST : T0=S := (List.cons.inj (h53T.symm.trans h53)).2
  have hSf : exitCarry S 0=1 := by
    simpa only [hST] using hT0f
  obtain ⟨s,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hT : bounded T := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem s hx
  let t := exitCarry T.reverse 1
  have ht : t≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hsquot : (s+t)/10=0 := by
    simpa only [hSshape,t,List.reverse_cons,exit_append,exitCarry] using hSr
  have hst : s+t<10 := by omega
  have hslt : s<10 := by omega
  have hs : 5≤s := by
    have hh := hrows52
    simp only [hSshape,List.headD_cons] at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh
    all_goals omega
  have hfive : s=5 → t=1 := by
    intro hs5
    have hh := hFollowing (by simpa only [h53,hSshape,List.tail_cons,
      List.headD_cons] using hs5)
    simpa only [h53,hSshape,List.tail_cons,t] using hh
  have hsq : s/10=0 := Nat.div_eq_of_lt hslt
  have hsm : s%10=s := Nat.mod_eq_of_lt hslt
  have hstm : (s+t)%10=s+t := Nat.mod_eq_of_lt hst
  have hTf : exitCarry T 0=1 := by
    simpa only [hSshape,exitCarry,Nat.add_zero,hsq] using hSf
  have hTne : T≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by
      simpa only [hn,exitCarry] using hTf
    exact Nat.zero_ne_one hz
  let a := 2*s+t
  let V := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  have ha10 : 10≤a := by
    dsimp only [a]
    omega
  have ha18 : a≤18 := by
    dsimp only [a]
    omega
  have hsum : s+(s+t)=a := by
    dsimp only [a]
    omega
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned S 0 1=a::V := by
    have hh := aligned_cons s T 0 1
    change N152CarrySeparation.NeutralRunInverse.aligned (s::T) 0 1=
      (s%10+(s+t)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned T (s/10) 1 at hh
    rw [hsm,hstm,hsq,hsum] at hh
    simpa only [hSshape,V] using hh
  have hV0shape : V0=a::V := by
    calc
      V0=N152CarrySeparation.NeutralRunInverse.aligned T0 0 1 := hV0word
      _=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by rw [hST]
      _=a::V := hAligned
  have hV : bounded V := by
    intro x hx
    apply hV0 x
    rw [hV0shape]
    exact List.mem_cons_of_mem a hx
  have h54shape : Q 54=(a::V)++[2] := by
    simpa only [hV0shape] using h54V0
  have hmapV : phase54Prefix (a::V)=Q 55 := by
    simpa only [hV0shape] using hV0map
  have h55head : (Q 55).headD 0=a := by
    rw [←hmapV]
    exact phase54_high_source_head a V ha10 ha18 hV
  have h55ne : Q 55≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using h55r
    exact Nat.zero_ne_one hz
  obtain ⟨b,B,h55shape⟩ := List.exists_cons_of_ne_nil h55ne
  have hb : b=a := by
    simpa only [h55shape,List.headD_cons] using h55head
  have h55word : Q 55=a::B := by
    simpa only [hb] using h55shape
  have hB : bounded B := by
    intro x hx
    apply h55bounded x
    rw [h55word]
    exact List.mem_cons_of_mem a hx
  have haq : (a+1)/10=1 := by omega
  have hBf : exitCarry B 1=0 := by
    simpa only [h55word,exitCarry,haq] using h55f
  have hBne : B≠[] := by
    intro hn
    have hz : (1:Nat)=0 := by
      simpa only [hn,exitCarry] using hBf
    exact (by decide : (1:Nat)≠0) hz
  have hmap : phase54Prefix (a::V)=a::B := hmapV.trans h55word
  have hBlen : B.length=V.length+1 := by
    have hh := congrArg List.length hmap
    simp only [phase54Prefix,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  let q := exitCarry B.reverse 0
  have hq : q≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  let d := (a+1)%10+(a+q)%10
  have h56word :
      Q 56=d::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    have hh := h56aligned
    rw [h55word] at hh
    have hstep := aligned_cons a B 1 0
    change N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 0=
      d::N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 0 at hstep
    rw [haq] at hstep
    exact hh.trans hstep
  have hdset : d=1 ∨ d=3 ∨ d=9 ∨ d=10 ∨ d=12 := by
    have hh := hHeads
    simp only [FiftySixSixtyHeadRows,FiftySixSixtyRows,h56word,
      List.headD_cons] at hh
    rcases hh with hh | hh | hh <;> omega
  have hsixty := three_sixty_scalar s t q a d hs ht hq hst hfive
    rfl rfl hdset
  have he : exitCarry Y.tail.reverse 1≤1 :=
    exit_bound Y.tail.reverse 1 (by decide)
      (fun x hx => hY x (List.mem_of_mem_tail (List.mem_reverse.mp hx)))
  have hrows52s : FifteenNineSourceRows (J.headD 0)
      (exitCarry J.tail.reverse 1) (Y.headD 0) s
      (exitCarry Y.tail.reverse 1) := by
    simpa only [hSshape,List.headD_cons] using hrows52
  have hreduced := phase50_phase52_reduced_rows z (exitCarry R.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
    (Y.headD 0) s (exitCarry Y.tail.reverse 1) t q a d
    he hsixty hrows52s hrows50
  exact ⟨z,s,t,q,a,d,R,X,J,Y,S,T,V,B,h49,h50word,h51,h52,h53,
    hSshape,h54shape,h55word,h56word,hR,hX,hJ,hY,hS,hT,hTne,
    hV,hB,hBne,rfl,rfl,hSr,hTf,hBf,rfl,rfl,rfl,hmap,hBlen,
    hmap50,hmap52,hsixty,hreduced.1,hreduced.2⟩

/-- All seventeen earlier K3 predicates remain a literal prefix.
The four universal records are attached unchanged before the new
same-word source restriction. No physical K2 wrapper is used. -/
theorem returning_phase43_three_sixty_sources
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
        exitCarry (Q 53).tail.tail.reverse 1=1) ∧ ThreeTrailingTrace Q ∧ ThreeTrailingPairsTrace Q ∧ ThreeTargetPairsTrace Q ∧ ThreeTripleSourcesTrace Q ∧ ThreePrefixPortTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      ThreeSixtySourceTrace Q := by
  have hprior := returning_phase43_three_prefix_ports Q h hsix hp hk3
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hTriple,hPrefix⟩ := hprior
  have hUniversal := returning_phase56_sixty_head_rows Q h
  obtain ⟨hHead12U,h50U,h5153,h5455,h5660,h60Rows⟩ := hUniversal
  have hnew := three_same_j_sixty_sources Q hSame hFollowing h5455 h60Rows
  exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hTriple,hPrefix,
    h5153,h5455,h5660,h60Rows,hnew⟩

#print axioms three_same_j_sixty_sources
#print axioms returning_phase43_three_sixty_sources
end PhaseFortyThreeThreeSixtySources
end UniformCapLeftTailDynamics
