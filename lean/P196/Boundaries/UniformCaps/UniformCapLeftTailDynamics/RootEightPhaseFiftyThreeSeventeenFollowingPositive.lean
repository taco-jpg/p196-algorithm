import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources

/-! SAME-word third17 continuation. The zero reverse-carry branch at
Q53.drop3 forces Q61.head10 through the complete54/56/58/60 maps.
The actual phase60 target is 5::Q61. The independently stated61--68
collar then excludes that branch. The remaining tail may be empty.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeThreeSixtySources PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty PhaseSixtyFiveTwelveForced
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace PhaseFiftyThreeSeventeenFollowingPositive

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons a A =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem seventeen_zero_forces_ten
    (Q : Nat → List Nat) (C : List Nat)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h53 : Q 53=[9,5,17]++C)
    (hCzero : exitCarry C.reverse 1=0) :
    (Q 61).headD 0=10 := by
  obtain ⟨z0,s,t,q0,a0,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49S,h50S,h51S,h52S,h53S,hS0,h54,h55,h56,hR0,hX0,hJ0,hY0,hSBound,
    hT0,hTne,hV0,hB0,hBne,ht,hq0,hSReverse,hTForward,hBForward,hVDef,
    haRelation,hd0,hMap54,hLength54,hMap50S,hMap52S,hSixtyRows,hRows52,hRows50⟩ :=
    hSixty
  have hST : s::T0=5::17::C := by
    have hh := congrArg List.tail (h53S.symm.trans h53)
    simpa only [hS0,List.cons_append,List.nil_append,List.tail_cons] using hh
  have hs5 : s=5 := (List.cons.inj hST).1
  have hTword : T0=17::C := (List.cons.inj hST).2
  have hValues : t=1 ∧ q0=0 ∧ a0=11 ∧ d0=3 := by
    rcases hSixtyRows with h0|h1|h2|h3 <;> omega
  have ha11 : a0=11 := hValues.2.2.1
  have hd3 : d0=3 := hValues.2.2.2
  let G := aligned C 1 1
  have hVword : V0=14::G := by
    have hh : aligned (17::C) 0 1=14::G := by
      simpa only [hCzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G] using
        aligned_cons 17 C 0 1
    exact hVDef.trans ((congrArg (fun W : List Nat => aligned W 0 1) hTword).trans hh)
  have hG : bounded G := fun x hx => hV0 x
    (by rw [hVword]; exact List.mem_cons_of_mem 14 hx)
  have hGbit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hVReverse : exitCarry V0.reverse 0=1 := by
    rw [hVword,List.reverse_cons,exit_append]
    change (14+exitCarry G.reverse 0)/10=1
    omega
  have hBMap : paddedScan V0 1 0 2 2=B0 := by
    change paddedScan (a0::V0) 1 0
      (8+exitCarry (a0::V0).reverse 0) 2=a0::B0 at hMap54
    have hh := congrArg List.tail hMap54
    rw [ha11,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan V0 1 0 ((11+exitCarry V0.reverse 0)%10) 2=B0 at hh
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceMod] using hh
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b=7 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  subst b
  have hD : bounded D := fun x hx => hB0 x
    (by rw [hBword]; exact List.mem_cons_of_mem 7 hx)
  let delta := exitCarry D.reverse 0
  have hDelta : delta≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hResidual54 : paddedScan G 1 0 (4+exitCarry G.reverse 0) 2=D := by
    have hh := congrArg List.tail hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.tail_cons] at hh
    change paddedScan G 1 0 ((14+exitCarry G.reverse 0)%10) 2=D at hh
    have hm : (14+exitCarry G.reverse 0)%10=4+exitCarry G.reverse 0 := by omega
    simpa only [hm] using hh

  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Aligned,hMap58,h59Forward,h59Reverse,
    h60Aligned,hMap60⟩ := hLater
  have hHead56 : (Q 56).headD 0=3 := by
    simp only [h56,hd3,List.headD_cons]
  have hHeadRows :
      (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 ∧
      (Q 59).headD 0=14 ∧ exitCarry (Q 59).tail.reverse 1=1 ∧
      (Q 60).headD 0=9 ∧ exitCarry (Q 60).tail.reverse 0=0 := by
    rcases hHeads with h0|h1|h2 <;> omega
  let J56 := aligned D 0 0
  have hBImage : aligned B0 1 0=(15+delta)::J56 := by
    rw [hBword,aligned_cons]
    change ((7+1)%10+(7+delta)%10)::aligned D ((7+1)/10) 0=
      (15+delta)::J56
    have hm : (7+delta)%10=7+delta := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J56] <;>
      congr 1 <;> omega
  have h56Word : Q 56=3::(15+delta)::J56 := by
    simpa only [hd3,hBImage] using h56
  have hJ56 : bounded J56 := fun x hx => h56Bound x
    (by rw [h56Word]; exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem (15+delta) hx))
  have hJ56bit : exitCarry J56.reverse 0≤1 := exit_bound J56.reverse 0 (by decide)
    (fun x hx => hJ56 x (List.mem_reverse.mp hx))
  have hTail56Reverse : exitCarry ((15+delta)::J56).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+delta+exitCarry J56.reverse 0)/10=1
    omega
  have h56Reverse : exitCarry (Q 56).reverse 0=0 := by
    rw [h56Word,List.reverse_cons,exit_append]
    change (3+exitCarry ((15+delta)::J56).reverse 0)/10=0
    simpa only [hTail56Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have h57Word0 : Q 57=8::(Q 57).tail :=
    head_word (Q 57) 8 (by decide) hHeadRows.1
  have hFull56 : paddedScan (Q 56) 1 0 4 8=Q 57++[16] := by
    change paddedScan (Q 56) 1 0 (4+exitCarry (Q 56).reverse 0) 8=Q 57++[16] at hMap56
    simpa only [h56Reverse,Nat.add_zero] using hMap56
  have hTail56 : paddedScan ((15+delta)::J56) 0 0 4 8=(Q 57).tail++[16] := by
    have hh := congrArg List.tail hFull56
    rw [h56Word,padded_scan_cons,h57Word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan ((15+delta)::J56) 0 0
      ((3+exitCarry ((15+delta)::J56).reverse 0)%10) 8=(Q 57).tail++[16] at hh
    simpa only [hTail56Reverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have h57TailNe : (Q 57).tail≠[] := by
    intro hn
    have hh := congrArg List.length hTail56
    simp only [padded_scan_length,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a57,E,h57TailWord⟩ := List.exists_cons_of_ne_nil h57TailNe
  have ha57 : a57=9+delta := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [padded_scan_cons,h57TailWord] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    have hm : (15+delta)%10=5+delta := by omega
    rw [hm] at hh
    omega
  have h57Word : Q 57=8::(9+delta)::E := by
    simpa only [h57TailWord,ha57] using h57Word0
  have hE : bounded E := fun x hx => h57Bound x
    (by rw [h57Word]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem (9+delta) hx))
  let eps := exitCarry E.reverse 1
  have hEps : eps≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hEQuot : (9+delta+eps)/10=1 := by
    have hh := hHeadRows.2.1
    simpa only [h57Word,List.tail_cons,List.reverse_cons,exit_append,exitCarry,eps] using hh

  let k := (9+delta)%10+(9+delta+eps)%10
  let J58 := aligned E delta 1
  have hForward58 : (9+delta)/10=delta := by omega
  have hInner58 : aligned ((9+delta)::E) 0 1=k::J58 := by
    have hh := aligned_cons (9+delta) E 0 1
    simpa only [Nat.add_zero,hForward58,k,J58,eps] using hh
  have hTail57Reverse : exitCarry ((9+delta)::E).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,eps] using hEQuot
  have h58Word : Q 58=17::k::J58 := by
    have hh : aligned (8::(9+delta)::E) 0 1=17::k::J58 := by
      rw [aligned_cons]
      simpa only [hTail57Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hInner58]
    exact h58Aligned.trans ((congrArg (fun W : List Nat => aligned W 0 1) h57Word).trans hh)
  have hk : k≤9 := by
    dsimp only [k]
    omega
  have hJ58 : bounded J58 := fun x hx => h58Bound x
    (by rw [h58Word]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem k hx))
  let j := exitCarry J58.reverse 1
  have hj : j≤1 := exit_bound J58.reverse 1 (by decide)
    (fun x hx => hJ58 x (List.mem_reverse.mp hx))
  let q := (k+j)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have hTail58Reverse : exitCarry (k::J58).reverse 1=q := by
    simp only [List.reverse_cons,exit_append,exitCarry,q,j]
  have h58Reverse : exitCarry (Q 58).reverse 1=1 := by
    rw [h58Word,List.reverse_cons,exit_append]
    change (17+exitCarry (k::J58).reverse 1)/10=1
    rw [hTail58Reverse]
    omega
  have hFull58 : paddedScan (Q 58) 1 1 6 4=Q 59++[10] := by
    change paddedScan (Q 58) 1 1 (5+exitCarry (Q 58).reverse 1) 4=Q 59++[10] at hMap58
    simpa only [h58Reverse,Nat.reduceAdd] using hMap58
  have h59Word0 : Q 59=14::(Q 59).tail :=
    head_word (Q 59) 14 (by decide) hHeadRows.2.2.1
  have hTail58 : paddedScan (k::J58) 1 1 (7+q) 4=(Q 59).tail++[10] := by
    have hh := congrArg List.tail hFull58
    rw [h58Word,padded_scan_cons,h59Word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan (k::J58) 1 1
      ((17+exitCarry (k::J58).reverse 1)%10) 4=(Q 59).tail++[10] at hh
    have hm : (17+q)%10=7+q := by omega
    simpa only [hTail58Reverse,hm] using hh
  have h59TailNe : (Q 59).tail≠[] := by
    intro hn
    have hh := congrArg List.length hTail58
    simp only [padded_scan_length,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨f,F,h59TailWord⟩ := List.exists_cons_of_ne_nil h59TailNe
  have hf : f=(k+1)%10+7+q := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail58
    rw [padded_scan_cons,h59TailWord] at hh
    simp only [List.cons_append,List.headD_cons] at hh
    omega
  have hF : bounded F := fun x hx => h59Bound x
    (by rw [h59Word0,h59TailWord]; exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem f hx))
  let v := exitCarry F.reverse 1
  have hv : v≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hFQuot : (f+v)/10=1 := by
    have hh := hHeadRows.2.2.2.1
    simpa only [h59TailWord,List.reverse_cons,exit_append,exitCarry,v] using hh
  have hDeltaOne : delta=1 := by
    by_cases hdZero : delta=0
    · have heOne : eps=1 := by omega
      have hkNine : k=9 := by
        simp only [k,hdZero,heOne,Nat.reduceAdd,Nat.reduceMod]
      have hfSmall : f≤8 := by
        simp only [hkNine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hf
        omega
      omega
    · omega

  have hkEq : k=eps := by
    dsimp only [k]
    rw [hDeltaOne]
    have hm : (10+eps)%10=eps := by omega
    simpa only [Nat.reduceAdd,Nat.reduceMod,hm,Nat.zero_add]
  have hqZero : q=0 := by
    dsimp only [q]
    rw [hkEq]
    omega
  have hfEq : f=8+eps := by
    have hh := hf
    rw [hkEq,hqZero] at hh
    have hm : (eps+1)%10=eps+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    omega
  have hEpsOne : eps=1 := by omega
  have hvOne : v=1 := by omega
  have hfNine : f=9 := by omega
  have h59Word : Q 59=14::9::F := by
    simpa only [h59TailWord,hfNine] using h59Word0
  have hFReverse : exitCarry F.reverse 1=1 := hvOne
  let J60 := aligned F 1 1
  have hInner60 : aligned (9::F) 1 1=0::J60 := by
    simpa only [hFReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J60] using
      aligned_cons 9 F 1 1
  have hTail59Reverse : exitCarry (9::F).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hFReverse,Nat.reduceAdd,Nat.reduceDiv]
  have h60Word : Q 60=9::0::J60 := by
    have hh : aligned (14::9::F) 0 1=9::0::J60 := by
      rw [aligned_cons]
      simpa only [hTail59Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hInner60]
    exact h60Aligned.trans ((congrArg (fun W : List Nat => aligned W 0 1) h59Word).trans hh)
  have hJ60 : bounded J60 := fun x hx => h60Bound x
    (by rw [h60Word]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 0 hx))
  have hJ60bit : exitCarry J60.reverse 0≤1 := exit_bound J60.reverse 0 (by decide)
    (fun x hx => hJ60 x (List.mem_reverse.mp hx))
  have hTail60Reverse : exitCarry (0::J60).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry J60.reverse 0)/10=0
    omega
  have h60Reverse : exitCarry (Q 60).reverse 0=0 := by
    rw [h60Word,List.reverse_cons,exit_append]
    change (9+exitCarry (0::J60).reverse 0)/10=0
    simpa only [hTail60Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have hFull60 : paddedScan (Q 60) 1 0 5 2=5::Q 61 := by
    change paddedScan (Q 60) 1 0 (5+exitCarry (Q 60).reverse 0) 2=5::Q 61 at hMap60
    simpa only [h60Reverse,Nat.add_zero] using hMap60
  have hTail60 : paddedScan (0::J60) 1 0 9 2=Q 61 := by
    have hh := congrArg List.tail hFull60
    rw [h60Word,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan (0::J60) 1 0
      ((9+exitCarry (0::J60).reverse 0)%10) 2=Q 61 at hh
    simpa only [hTail60Reverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have hh := congrArg (fun W : List Nat => W.headD 0) hTail60
  rw [padded_scan_cons] at hh
  simp only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
  omega

/-- Complete original records retained; the following tail may be empty. -/
structure SeventeenFollowingPositiveData (Q : Nat → List Nat) (C : List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  sixty : ThreeSixtySourceTrace Q
  later : FiftySixSixtyTrace Q
  heads : FiftySixSixtyHeadRows Q
  word53 : Q 53=[9,5,17]++C
  canonical_tail : C=(Q 53).drop 3
  bounded_tail : bounded C
  reverse_tail : exitCarry C.reverse 1=1
  forward_tail : exitCarry C 1=1

theorem phase53_seventeen_following_zero_impossible
    (Q : Nat → List Nat) (C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h53 : Q 53=[9,5,17]++C)
    (hCzero : exitCarry C.reverse 1=0) : False := by
  have hTen := seventeen_zero_forces_ten Q C hSixty hLater hHeads h53 hCzero
  obtain ⟨A,B,hCollar,hCases⟩ :=
    phase61_high_head_cases Q hReturn (by omega)
  rcases hCases with h11|h13|h15|h17|h18 <;> omega

theorem phase53_seventeen_following_positive
    (Q : Nat → List Nat) (C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h53 : Q 53=[9,5,17]++C) :
    SeventeenFollowingPositiveData Q C := by
  have hSixtyKeep := hSixty
  obtain ⟨z0,s,t,q0,a0,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49S,h50S,h51S,h52S,h53S,hS0,h54,h55,h56,hR0,hX0,hJ0,hY0,hSBound,
    hT0,hTne,hV0,hB0,hBne,ht,hq0,hSReverse,hTForward,hBForward,hVDef,
    haRelation,hd0,hMap54,hLength54,hMap50S,hMap52S,hSixtyRows,hRows52,hRows50⟩ :=
    hSixty
  have hTword : T0=17::C := by
    have hh := congrArg List.tail (h53S.symm.trans h53)
    have he : s::T0=5::17::C := by
      simpa only [hS0,List.cons_append,List.nil_append,List.tail_cons] using hh
    exact (List.cons.inj he).2
  have hC : bounded C := fun x hx => hT0 x
    (by rw [hTword]; exact List.mem_cons_of_mem 17 hx)
  have hCbit : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hCpositive : exitCarry C.reverse 1=1 := by
    by_cases hz : exitCarry C.reverse 1=0
    · exact False.elim
        (phase53_seventeen_following_zero_impossible Q C hReturn hSixtyKeep hLater hHeads h53 hz)
    · omega
  have hCforward : exitCarry C 1=1 := by
    have hh := hTForward
    rw [hTword] at hh
    change exitCarry C 1=1 at hh
    exact hh
  refine ⟨hReturn,hSixtyKeep,hLater,hHeads,h53,?_,hC,hCpositive,hCforward⟩
  simp only [h53,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]

#print axioms phase53_seventeen_following_zero_impossible
#print axioms phase53_seventeen_following_positive
end PhaseFiftyThreeSeventeenFollowingPositive
end UniformCapLeftTailDynamics
