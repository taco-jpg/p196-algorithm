import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME phase24/26 words in the q21=0, s27=0 branch.
The complete phase26 leading cell forces both earlier source ports to one.
The complete phase24 map then forces the state3 excess13 cell with its
actual following reverse1 port equal to one, contradicting the existing
terminal16 excess theorem. All full maps and literal borders are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyFourTwentySixZeroCut

private theorem phase24_state_three_head_scalar
    (x a b c g y : Nat)
    (hx : x≤13) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hSource : (x+a)/10=1)
    (hImage : g=x%10+(x+a)%10)
    (hTarget : y=(g+1)%10+(1+(g+b)/10))
    (hTargetPort : (y+c)/10=1) :
    x=13 ∧ a=1 := by
  have hxLower : 9≤x := by omega
  by_cases hxNine : x=9
  · have haOne : a=1 := by omega
    have hgNine : g=9 := by
      simpa only [hxNine,haOne,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hySmall : y≤2 := by
      rw [hgNine] at hTarget
      omega
    omega
  · have hxTen : 10≤x := by omega
    have hModX : x%10=x-10 := by omega
    have hModSource : (x+a)%10=x+a-10 := by omega
    have hgSmall : g≤7 := by omega
    have hForwardMod : (g+1)%10=g+1 := by omega
    have hImagePort : (g+b)/10=0 := by omega
    have hyLinear : y=g+2 := by omega
    have hgSeven : g=7 := by omega
    exact ⟨by omega,by omega⟩

private theorem phase26_zero_port_head_scalar
    (t r u : Nat) (ht : t≤1) (hr : r≤1) (hu : u≤1)
    (hHead : (6+2*t+r+1)%10+(4+(6+2*t+r+u)/10)≤9) :
    t=1 ∧ r=1 := by
  have htOne : t=1 := by omega
  have hrOne : r=1 := by omega
  exact ⟨htOne,hrOne⟩

/-- The full state3 phase24 source cannot have both positive source and
target ports. The following source tail may be empty; its literal13 border
is retained when the existing excess theorem is applied. -/
theorem phase24_state_three_positive_ports_impossible
    (U R : List Nat)
    (hU : bounded U) (hR : bounded R)
    (hImage : bounded (aligned U 0 1))
    (hState : Terminal16State (U++[13]) 3)
    (hSourcePort : exitCarry U.reverse 1=1)
    (hTargetPort : exitCarry R.reverse 0=1)
    (hMap : paddedScan (aligned U 0 1) 1 0
      (1+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]) : False := by
  have hLength : R.length=U.length := by
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact (Nat.add_right_cancel hh).symm
  have hRNe : R≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hTargetPort
    exact (by decide : (0 : Nat)≠1) hBad
  have hUNe : U≠[] := by
    intro hNil
    have hZero : R.length=0 := by
      simpa only [hNil,List.length_nil] using hLength
    exact hRNe (List.length_eq_zero.mp hZero)
  obtain ⟨x,C,hUWord⟩ := List.exists_cons_of_ne_nil hUNe
  obtain ⟨y,D,hRWord⟩ := List.exists_cons_of_ne_nil hRNe
  have hC : bounded C := fun n hn => hU n
    (by rw [hUWord]; exact List.mem_cons_of_mem x hn)
  have hD : bounded D := fun n hn => hR n
    (by rw [hRWord]; exact List.mem_cons_of_mem y hn)
  let a := exitCarry C.reverse 1
  let c := exitCarry D.reverse 0
  have ha : a≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hc : c≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  have hx : x≤13 := by
    have hh := (terminal16_head_bounds (U++[13]) 3 hState).2
    simpa only [hUWord,List.cons_append,List.headD_cons] using hh
  have hSource : (x+a)/10=1 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,a] using hSourcePort
  have hTarget : (y+c)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,c] using hTargetPort
  let g := x%10+(x+a)%10
  let G := aligned C (x/10) 1
  have hImageWord : aligned U 0 1=g::G := by
    simp only [hUWord,aligned_cons,Nat.add_zero,g,G,a]
  have hG : bounded G := fun n hn => hImage n
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hn)
  let b := exitCarry G.reverse 0
  have hb : b≤1 := exit_bound G.reverse 0 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hImagePort : exitCarry (aligned U 0 1).reverse 0=(g+b)/10 := by
    simp only [hImageWord,List.reverse_cons,exit_append,exitCarry,b]
  have hY : y=(g+1)%10+(1+(g+b)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImagePort,hImageWord,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh.symm
  obtain ⟨hxThirteen,haOne⟩ :=
    phase24_state_three_head_scalar x a b c g y hx ha hb hc hSource rfl hY hTarget
  have hLiteralBound : bounded (C++[13]) := by
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · exact hC n hn
    · have he : n=13 := List.mem_singleton.mp hn
      rw [he]
      decide
  have hLiteralPort : exitCarry (C++[13]).reverse 1=1 := by
    simpa only [a,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using haOne
  have hExcessState : Terminal16State ((3+10)::(C++[13])) 3 := by
    simpa only [hUWord,hxThirteen,List.cons_append,Nat.reduceAdd] using hState
  exact terminal16_excess_reverse_impossible (C++[13]) 3
    hExcessState hLiteralBound hLiteralPort

/-- Complete q21=0 input, with independent canonical t23/r25/u26 carries.
The phase24 and phase26 frames, exact scans and terminal borders are kept. -/
structure PhaseTwentyFourTwentySixZeroData
    (U R S W : List Nat) (t r u : Nat) : Prop where
  source_bounded : bounded U
  middle_bounded : bounded R
  following_bounded : bounded S
  word27_bounded : bounded W
  image24_bounded : bounded (aligned U 0 1)
  image26_bounded : bounded (aligned R 0 0)
  source_carry : t=exitCarry U.reverse 1
  middle_carry : r=exitCarry R.reverse 0
  image_carry : u=exitCarry (aligned R 0 0).reverse 0
  source_bit : t≤1
  middle_bit : r≤1
  image_bit : u≤1
  state23 : Terminal16State (U++[13]) 3
  state25 : Terminal16State (R++[4,10]) (1+t)
  state27_tail : Terminal16State (S++[16,16])
    ((6+2*t+r+u)%10+(6+2*t+r+1)/10-u)
  state27 : Terminal16State (W++[16,16]) 5
  frame24 : AlignedPaddedState U (R++[4]) 0 1 0 (1+t) 2 t
  map24 : paddedScan (aligned U 0 1) 1 0
    (t+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]
  frame26 : AlignedPaddedState R (S++[16]) 0 0 0
    ((6+2*t+r+u)%10+(6+2*t+r+1)/10-u) 8 r
  map26 : paddedScan (aligned R 0 0) ((6+2*t+r+1)/10) 0
    ((6+2*t+r+u)%10) 8=S++[16]
  length24 : R.length=U.length
  length26 : S.length=R.length
  word27 : W=((6+2*t+r+1)%10+(4+(6+2*t+r+u)/10))::S
  word27_reverse : exitCarry W.reverse 1=0

/-- The retained full q21=0 phase24/26 data exclude a zero phase27
reverse-inlet1 port. No phase28 map or original-orbit theorem is imported. -/
theorem phase24_phase26_zero_port_impossible
    (U R S W : List Nat) (t r u : Nat)
    (hCut : PhaseTwentyFourTwentySixZeroData U R S W t r u) : False := by
  have hHeadPort :
      (((6+2*t+r+1)%10+(4+(6+2*t+r+u)/10))+
        exitCarry S.reverse 1)/10=0 := by
    simpa only [hCut.word27,List.reverse_cons,exit_append,exitCarry]
      using hCut.word27_reverse
  have hHead : (6+2*t+r+1)%10+(4+(6+2*t+r+u)/10)≤9 := by
    omega
  obtain ⟨htOne,hrOne⟩ := phase26_zero_port_head_scalar t r u
    hCut.source_bit hCut.middle_bit hCut.image_bit hHead
  have hSourcePort : exitCarry U.reverse 1=1 :=
    hCut.source_carry.symm.trans htOne
  have hTargetPort : exitCarry R.reverse 0=1 :=
    hCut.middle_carry.symm.trans hrOne
  have hMap : paddedScan (aligned U 0 1) 1 0
      (1+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] := by
    simpa only [htOne] using hCut.map24
  exact phase24_state_three_positive_ports_impossible U R
    hCut.source_bounded hCut.middle_bounded hCut.image24_bounded hCut.state23
    hSourcePort hTargetPort hMap

#print axioms phase24_state_three_positive_ports_impossible
#print axioms phase24_phase26_zero_port_impossible
end B581U9PhaseTwentyFourTwentySixZeroCut
end UniformCapLeftTailDynamics
