import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources

/-! Complete HIGH-zero transport through the SAME phase54 and phase56 maps.
The literal phase53 prefix is transported without selecting unrelated carries.
The complete existing records, residual maps and terminal states remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeThreeSixtySources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighZeroFiftyFourFiftySeven

structure HighZeroFiftySevenData
    (Q : Nat → List Nat) (E F L J K : List Nat) (u v : Nat) : Prop where
  original_sixty : ThreeSixtySourceTrace Q
  original_fiftysix_sixty : FiftySixSixtyTrace Q
  word53 : Q 53=[9,5,17,16]++E
  following53_bounded : bounded E
  following53_reverse : exitCarry E.reverse 1=u
  following53_bit : u≤1
  image54 : F=aligned E 1 1
  image54_bounded : bounded F
  word54 : Q 54=([11,15,13+u]++F)++[2]
  word55 : Q 55=[11,8,10+u]++L
  following55_bounded : bounded L
  following55_forward : exitCarry L 1=0
  following55_reverse : exitCarry L.reverse 0=v
  following55_bit : v≤1
  phase54_residual :
    paddedScan F 1 0 (3+u+exitCarry F.reverse 0) 2=L
  following55_state : Terminal16State (L++[10]) (4+u)
  image56 : J=aligned L 1 0
  image56_bounded : bounded J
  word56 : Q 56=[3,18,2*u+v]++J
  word57 : Q 57=[8,12,9+2*u+v]++K
  following57_bounded : bounded K
  phase56_residual :
    paddedScan J 0 0 (2*u+v+exitCarry J.reverse 0) 8=K++[16]
  following57_state : Terminal16State (K++[16,16]) (2*u+v)

/-- The actual HIGH-zero phase53 prefix determines three complete later
prefixes, both residual maps, and the two literal terminal states. -/
theorem seventeen_sixteen_complete_fiftyfour_fiftyseven
    (Q : Nat → List Nat) (E : List Nat)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLate : FiftySixSixtyTrace Q)
    (hQ53 : Q 53=[9,5,17,16]++E) :
    ∃ F L J K u v, HighZeroFiftySevenData Q E F L J K u v := by
  have hKeepSixty := hSixty
  have hKeepLate := hLate
  obtain ⟨z0,s,t,q,a,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49,h50,h51,h52,h53,hS0,h54,h55,h56,
    hR0,hX0,hJ0,hY0,hSBound,hT0,hTNonempty,hV0,hB0,hBNonempty,
    ht,hq,hSReverse,hTForward,hBForward,hVDef,haRelation,hd0,
    hMap54,hLength,hMap50,hMap52,hRows,hRows52,hRows50⟩ := hSixty
  have hWhole53 : 9::s::T0=9::5::17::16::E := by
    simpa only [hS0,List.cons_append,List.nil_append] using
      h53.symm.trans hQ53
  have hs : s=5 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.tail.headD 0) hWhole53
  have hTWord : T0=17::16::E := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hWhole53
  have hRowsExact : a=11 ∧ q=0 ∧ d0=3 := by
    rcases hRows with hFive | hSeven0 | hSeven1 | hSeven2
    · exact ⟨hFive.2.2.2.1,hFive.2.2.1,hFive.2.2.2.2⟩
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven0.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven1.1
      omega
    · have hBad : (5 : Nat)=7 := hs.symm.trans hSeven2.1
      omega
  have hE : bounded E := fun n hn =>
    hT0 n (by rw [hTWord]; exact
      List.mem_cons_of_mem 17 (List.mem_cons_of_mem 16 hn))
  let u := exitCarry E.reverse 1
  have hu : u≤1 := exit_bound E.reverse 1 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  let F := aligned E 1 1
  have hSixteenReverse : exitCarry (16::E).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (16+u)/10=1
    omega
  have hMod16 : (16+u)%10=6+u := by omega
  have hSum16 : 7+(6+u)=13+u := by omega
  have hInner : aligned (16::E) 1 1=(13+u)::F := by
    rw [aligned_cons]
    change ((16+1)%10+(16+u)%10)::
      aligned E ((16+1)/10) 1=(13+u)::F
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod16,hSum16,F]
  have hVWord : V0=15::(13+u)::F := by
    rw [hVDef,hTWord,aligned_cons]
    simp only [hSixteenReverse,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hInner]
  have hF : bounded F := fun n hn =>
    hV0 n (by rw [hVWord]; exact
      List.mem_cons_of_mem 15 (List.mem_cons_of_mem (13+u) hn))
  let w := exitCarry F.reverse 0
  have hw : w≤1 := exit_bound F.reverse 0 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hVFollowingReverse : exitCarry ((13+u)::F).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (13+u+w)/10=1
    omega
  have hVReverse : exitCarry V0.reverse 0=1 := by
    rw [hVWord,List.reverse_cons,exit_append]
    change (15+exitCarry ((13+u)::F).reverse 0)/10=1
    rw [hVFollowingReverse]
  have hBMap : paddedScan V0 1 0 2 2=B0 := by
    change paddedScan (a::V0) 1 0
      (8+exitCarry (a::V0).reverse 0) 2=a::B0 at hMap54
    have hx := congrArg List.tail hMap54
    rw [hRowsExact.1,padded_scan_cons] at hx
    simp only [List.tail_cons] at hx
    change paddedScan V0 ((11+1)/10) 0
      ((11+exitCarry V0.reverse 0)%10) 2=B0 at hx
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hx
  let L := paddedScan F 1 0 (3+u+w) 2
  have hSecondMod : (13+u+1)%10=4+u := by omega
  have hSecondDiv : (13+u+1)/10=1 := by omega
  have hSecondPad : (13+u+w)%10=3+u+w := by omega
  have hSecondSum : (4+u)+6=10+u := by omega
  have hBWord : B0=8::(10+u)::L := by
    have hx := hBMap
    rw [hVWord,padded_scan_cons,hVFollowingReverse] at hx
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hx
    rw [padded_scan_cons] at hx
    change 8::((13+u+1)%10+6)::
      paddedScan F ((13+u+1)/10) 0 ((13+u+w)%10) 2=B0 at hx
    simpa only [hSecondMod,hSecondDiv,hSecondPad,hSecondSum,L] using hx.symm
  have hL : bounded L := fun n hn =>
    hB0 n (by rw [hBWord]; exact
      List.mem_cons_of_mem 8 (List.mem_cons_of_mem (10+u) hn))
  have hTenDiv : (10+u)/10=1 := by omega
  have hLForward : exitCarry L 1=0 := by
    have hx := hBForward
    rw [hBWord] at hx
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hTenDiv] using hx
  let v := exitCarry L.reverse 0
  have hv : v≤1 := exit_bound L.reverse 0 (by decide)
    (fun n hn => hL n (List.mem_reverse.mp hn))
  have hLState : Terminal16State (L++[10]) (4+u) := by
    have hx := padded_terminal16_state F L 1 0 (3+u+w) 2 (4+u)
      hF (by decide) (by decide) (by decide) (by dsimp only [w]; omega) rfl
    simpa only [Nat.reduceAdd] using hx
  have hWord54 : Q 54=([11,15,13+u]++F)++[2] := by
    simpa only [hRowsExact.1,hVWord,List.cons_append,List.nil_append] using h54
  have hWord55 : Q 55=[11,8,10+u]++L := by
    simpa only [hRowsExact.1,hBWord,List.cons_append,List.nil_append] using h55
  let J := aligned L 1 0
  let A := 2*u+v
  have hA : A≤3 := by dsimp only [A]; omega
  have hTenReverse : exitCarry ((10+u)::L).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+u+v)/10=1
    omega
  have hTenMod : (10+u)%10=u := by omega
  have hTenVMod : (10+u+v)%10=u+v := by omega
  have hASum : u+(u+v)=A := by dsimp only [A]; omega
  have hTenImage : aligned ((10+u)::L) 0 0=A::J := by
    rw [aligned_cons]
    change ((10+u+0)%10+(10+u+v)%10)::
      aligned L ((10+u+0)/10) 0=A::J
    simp only [Nat.add_zero,hTenMod,hTenVMod,hTenDiv,hASum,J]
  have hAlignedB : aligned B0 1 0=18::A::J := by
    rw [hBWord,aligned_cons]
    simp only [hTenReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hTenImage]
  have hWord56 : Q 56=[3,18,A]++J := by
    simpa only [hRowsExact.2.2,hAlignedB,List.cons_append,List.nil_append] using h56
  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Word,hMap58,h59Forward,h59Reverse,
    h60Word,hMap60⟩ := hLate
  have hJ : bounded J := fun n hn =>
    h56Bound n (by rw [hWord56]; exact
      List.mem_cons_of_mem 3 (List.mem_cons_of_mem 18
        (List.mem_cons_of_mem A hn)))
  let c := exitCarry J.reverse 0
  have hc : c≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hAReverse : exitCarry (A::J).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (A+c)/10=0
    omega
  have hEighteenReverse : exitCarry (18::A::J).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (18+exitCarry (A::J).reverse 0)/10=1
    rw [hAReverse]
  have hQ56Reverse : exitCarry (Q 56).reverse 0=0 := by
    rw [hWord56]
    change exitCarry (3::18::A::J).reverse 0=0
    rw [List.reverse_cons,exit_append]
    change (3+exitCarry (18::A::J).reverse 0)/10=0
    rw [hEighteenReverse]
  have hAMod : (A+1)%10=A+1 := by omega
  have hADiv : (A+1)/10=0 := by omega
  have hAPad : (A+c)%10=A+c := by omega
  have hASum57 : (A+1)+8=9+A := by omega
  have hFull56 :
      8::12::(9+A)::paddedScan J 0 0 (A+c) 8=Q 57++[16] := by
    change paddedScan (Q 56) 1 0
      (4+exitCarry (Q 56).reverse 0) 8=Q 57++[16] at hMap56
    have hx := hMap56
    rw [hQ56Reverse,hWord56] at hx
    simp only [List.cons_append,List.nil_append,Nat.add_zero] at hx
    rw [padded_scan_cons,hEighteenReverse] at hx
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hx
    rw [padded_scan_cons,hAReverse] at hx
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hx
    rw [padded_scan_cons] at hx
    change 8::12::((A+1)%10+8)::
      paddedScan J ((A+1)/10) 0 ((A+c)%10) 8=Q 57++[16] at hx
    simpa only [hAMod,hADiv,hAPad,hASum57] using hx
  have hLength57 : 3≤(Q 57).length := by
    have hx := congrArg List.length hFull56
    simp only [List.length_cons,padded_scan_length,List.length_append,
      List.length_nil] at hx
    omega
  have h57Ne : Q 57≠[] := by
    intro hNil
    simp only [hNil,List.length_nil] at hLength57
    omega
  obtain ⟨x57,R57,hFirst⟩ := List.exists_cons_of_ne_nil h57Ne
  have hR57Ne : R57≠[] := by
    intro hNil
    simp only [hFirst,hNil,List.length_cons,List.length_nil] at hLength57
    omega
  obtain ⟨y57,S57,hSecond⟩ := List.exists_cons_of_ne_nil hR57Ne
  have hS57Ne : S57≠[] := by
    intro hNil
    simp only [hFirst,hSecond,hNil,List.length_cons,List.length_nil] at hLength57
    omega
  obtain ⟨z57,K,hThird⟩ := List.exists_cons_of_ne_nil hS57Ne
  have hWord57Raw : Q 57=x57::y57::z57::K := by rw [hFirst,hSecond,hThird]
  have hFull56Raw := hFull56
  rw [hWord57Raw] at hFull56Raw
  simp only [List.cons_append] at hFull56Raw
  have hP1 := List.cons.inj hFull56Raw
  have hP2 := List.cons.inj hP1.2
  have hP3 := List.cons.inj hP2.2
  have hWord57 : Q 57=[8,12,9+A]++K := by
    simpa only [←hP1.1,←hP2.1,←hP3.1,List.cons_append,List.nil_append]
      using hWord57Raw
  have hResidual56 : paddedScan J 0 0 (A+c) 8=K++[16] := hP3.2
  have hK : bounded K := fun n hn =>
    h57Bound n (by rw [hWord57]; exact
      List.mem_cons_of_mem 8 (List.mem_cons_of_mem 12
        (List.mem_cons_of_mem (9+A) hn)))
  have hKState : Terminal16State (K++[16,16]) A := by
    have hx := padded_terminal16_state J (K++[16]) 0 0 (A+c) 8 A
      hJ (by decide) (by decide) (by decide) (by dsimp only [c]; omega)
      hResidual56.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hx
  refine ⟨F,L,J,K,u,v,{
    original_sixty := hKeepSixty
    original_fiftysix_sixty := hKeepLate
    word53 := hQ53
    following53_bounded := hE
    following53_reverse := rfl
    following53_bit := hu
    image54 := rfl
    image54_bounded := hF
    word54 := hWord54
    word55 := hWord55
    following55_bounded := hL
    following55_forward := hLForward
    following55_reverse := rfl
    following55_bit := hv
    phase54_residual := rfl
    following55_state := hLState
    image56 := rfl
    image56_bounded := hJ
    word56 := hWord56
    word57 := ?_
    following57_bounded := hK
    phase56_residual := hResidual56
    following57_state := hKState }⟩
  have hSum : 9+A=9+2*u+v := by dsimp only [A]; omega
  simpa only [hSum] using hWord57

end B581DHighZeroFiftyFourFiftySeven
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighZeroFiftyFourFiftySeven.seventeen_sixteen_complete_fiftyfour_fiftyseven
