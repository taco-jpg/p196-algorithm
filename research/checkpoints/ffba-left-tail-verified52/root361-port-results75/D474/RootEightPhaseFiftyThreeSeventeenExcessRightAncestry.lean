import P196.UniformCapLeftTailDynamics.RootEightPaddedFifteenZeroTail
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenBackwardRightBoundary

/-! Exact ancestry of the two retained right-end excess15 cases.
The phase50 reflection supplies the literal phase51 right state.
Both excess reductions reuse the accepted aligned padded +10 endpoint.
The phase59 result retains the SAME complete60 map and actual right61
outlets. These conditional trace consequences do not assert impossibility.
No excess15 is treated as a normal state step.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeSixtySources
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenReflectedTailChain PhaseFiftyThreeSeventeenPairedRightBoundary
open PhaseFiftyThreeSeventeenBackwardRightBoundary
open PaddedScanReflection PaddedTenReflectedBoundary PaddedFifteenZeroTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenExcessRightAncestry

private theorem bit_mods (q : Nat) (hq : q≤1) :
    (15+q)%10=5+q ∧ (14+q)%10=4+q ∧
      (5+q)%10=5+q ∧ (11+q)%10=1+q := by
  have hCases : q=0 ∨ q=1 := by omega
  rcases hCases with hZero|hOne <;> subst q <;> decide

private theorem seven_tail_head_bound (G : List Nat) (q : Nat) (hq : q≤1) :
    (paddedScan G 1 0 (4+q) 7).headD 0≤14 := by
  cases G with
  | nil =>
    change (7+1)+(4+q)≤14
    omega
  | cons g G =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    have hm : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

theorem phase51_complete_reflected_state
    (Q : Nat → List Nat) (C X : List Nat)
    (h : SeventeenPhase51PrefixData Q C X) :
    Terminal16State (X.reverse++[13,14,14]) 8 := by
  obtain ⟨z0,s0,t0,q0,a0,d0,R0,Y0,J0,Y1,S0,T0,V0,B0,
    h49,h50,h51,h52,h53,hST,h54,h55,h56,hR,hY0,hJ,hY1,hS,
    hT,hTne,hV,hB,hBne,ht,hq,hSr,hTf,hBf,hVDef,ha,hd,hMap54,hLength54,
    hMap50,hMap52,hRows60,hRows52,hRows50⟩ := h.earlier
  have hSource : bounded (Q 50).tail := by
    simpa only [h50,List.tail_cons] using hY0
  have hBit : exitCarry ((Q 50).tail).reverse 0≤1 :=
    exit_bound ((Q 50).tail).reverse 0 (by decide)
      (fun y hy => hSource y (List.mem_reverse.mp hy))
  have hMap := h.residual50
  change paddedScan (Q 50).tail 1 0
    ((15+exitCarry ((Q 50).tail).reverse 0)%10) 8=
      (14::13::X)++[16] at hMap
  rw [(bit_mods _ hBit).1] at hMap
  have hReflected :=
    padded_scan_reflected_terminal_state (Q 50).tail ((14::13::X)++[16])
      1 0 5 8 hSource (by decide) (by decide) (by decide) hMap
  have hState16 : Terminal16State (16::(X.reverse++[13,14,14])) 8 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc,Nat.reduceAdd] using hReflected
  exact terminal16_normal_step (X.reverse++[13,14,14]) 8 16 hState16
    (by decide) (by decide)

structure SeventeenLast53FifteenRightData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat) : Prop where
  earlier : SeventeenBackwardRightBoundaryData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W
  last53 : c=15
  last51 : x=12
  right_state51 : Terminal16State (X.reverse++[13,14,14]) 8
  prefix_state51 : Terminal16State (W++[13,14,14]) 4
  prefix_reverse51 : exitCarry W.reverse 1=0
  prefix_forward51 : exitCarry W 1=0
  excess : FifteenZeroTailData W V [13,14,14] 7 z Z
  source_tail_forward : exitCarry Z ((z+1)/10)=0
  target_reverse : exitCarry V.reverse 1=0
  target_forward : exitCarry V 1=1

theorem phase53_last_fifteen_right_ancestry
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat)
    (h : SeventeenBackwardRightBoundaryData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W)
    (hc : c=15) :
    ∃ z Z, SeventeenLast53FifteenRightData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z := by
  have hVzero : exitCarry V.reverse 1=0 := by
    rcases h.rows with h10|h15|h12
    · omega
    · exact h15.2.2.2
    · omega
  have hVne : V≠[] := by
    intro hn
    have hBad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hVzero
    exact (by decide : ¬((1:Nat)=0)) hBad
  have hWImageBit := h.boundary52.image_tail_exit_bound
  have hx12 : x=12 := by
    rcases h.boundary52.rows with h12|h16
    · exact h12.1
    · have hMap : paddedScan (aligned W 1 1) 1 0
          (4+exitCarry (aligned W 1 1).reverse 0) 7=15::V := by
        have hm := (bit_mods _ hWImageBit).2.1
        simpa only [h16.1,h16.2,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
          Nat.reduceDiv,hm,h.reverse_word53,hc] using h.boundary52.full_reverse_tail
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      have hb := seven_tail_head_bound (aligned W 1 1)
        (exitCarry (aligned W 1 1).reverse 0) hWImageBit
      simp only [List.headD_cons] at hh
      omega
  have hWzero : exitCarry W.reverse 1=0 := by
    rcases h.boundary52.rows with h12|h16
    · exact h12.2
    · omega
  have hState51 := phase51_complete_reflected_state Q C X h.phase51
  have hWState : Terminal16State (W++[13,14,14]) 4 := by
    exact terminal16_normal_step (W++[13,14,14]) 8 12
      (by simpa only [h.boundary52.reverse_word,hx12,List.cons_append] using hState51)
      (by decide) (by decide)
  have hWForward : exitCarry W 1=0 := by
    simpa only [h.boundary52.reverse_word,hx12,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using h.phase51.reverse51
  have hMap : paddedScan (aligned W 1 1) 0 0
      (5+exitCarry (aligned W 1 1).reverse 0) 7=15::V := by
    have hm := (bit_mods _ hWImageBit).2.2.1
    simpa only [hx12,hWzero,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
      Nat.reduceDiv,hm,h.reverse_word53,hc] using h.boundary52.full_reverse_tail
  obtain ⟨z,Z,hExcess⟩ := state_four_excess_fifteen_zero_tail W V [13,14,14] 7
    h.boundary52.bounded_prefix h.boundary52.bounded_tail_image
    hWState hWzero hVne hMap
  have h17 : SeventeenHeadSeventeenData Q C D E F K R A B :=
    h.earlier.earlier.earlier
  have hVForward : exitCarry V 1=1 := by
    simpa only [h.reverse_word53,hc,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
      using h17.earlier.earlier.reverse_tail
  exact ⟨z,Z,{
    earlier := h
    last53 := hc
    last51 := hx12
    right_state51 := hState51
    prefix_state51 := hWState
    prefix_reverse51 := hWzero
    prefix_forward51 := hWForward
    excess := hExcess
    source_tail_forward := hExcess.tail_forward.trans hWForward
    target_reverse := hVzero
    target_forward := hVForward }⟩

structure SeventeenLast59FifteenRightData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T : List Nat) (z : Nat) (Z : List Nat) : Prop where
  earlier : SeventeenPairedRightBoundaryData Q C D E F K R A B
    a f J H last57 last63 P T
  last59 : f=15
  last57_twelve : last57=12
  last61_four : a=4
  prefix_reverse57 : exitCarry P.reverse 1=0
  prefix_forward57 : exitCarry P 1=1
  prefix_state57 : Terminal16State (P++[17]) 4
  excess : FifteenZeroTailData P J [17] 5 z Z
  source_tail_forward : exitCarry Z ((z+1)/10)=1
  target_reverse : exitCarry J.reverse 1=0
  target_forward : exitCarry J 1=0
  target_state : Terminal16State ((15::J)++[13]) 5
  next_bounded : bounded H
  next_nonempty : H≠[]
  next_reverse : exitCarry H.reverse 1=0
  next_forward : exitCarry H 0=1
  next_state : Terminal16State (H++[15]) 2
  full_next_map : paddedScan (aligned J 1 1) 1 0
    (1+exitCarry (aligned J 1 1).reverse 0) 7=H

theorem phase59_last_fifteen_right_ancestry
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T : List Nat)
    (h : SeventeenPairedRightBoundaryData Q C D E F K R A B
      a f J H last57 last63 P T)
    (hf : f=15) :
    ∃ z Z, SeventeenLast59FifteenRightData Q C D E F K R A B
      a f J H last57 last63 P T z Z := by
  have hLast12 : last57=12 := h.excess15_predecessor hf
  have hPzero : exitCarry P.reverse 1=0 := by
    rcases h.boundary58.rows with h12|h16
    · exact h12.2
    · omega
  have hJzero : exitCarry J.reverse 1=0 := by
    rcases h.earlier.rows with h10|h12|h15
    · omega
    · omega
    · exact h15.2.1
  have hA4 : a=4 := by
    rcases h.earlier.rows with h10|h12|h15
    · omega
    · omega
    · exact h15.2.2.1
  have hHzero : exitCarry H.reverse 1=0 := by
    rcases h.earlier.rows with h10|h12|h15
    · omega
    · omega
    · exact h15.2.2.2
  have hPState := h.right_state57_prefix_twelve hLast12
  have hMap : paddedScan (aligned P 1 1) 0 0
      (5+exitCarry (aligned P 1 1).reverse 0) 5=15::J := by
    have hm := (bit_mods _ h.boundary58.image_tail_exit_bound).2.2.1
    simpa only [hLast12,hPzero,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
      Nat.reduceDiv,hm,h.earlier.reverse_word59_tail,hf]
      using h.boundary58.full_reverse_tail
  obtain ⟨z,Z,hExcess⟩ := state_four_excess_fifteen_zero_tail P J [17] 5
    h.boundary58.bounded_prefix h.boundary58.bounded_tail_image
    hPState hPzero h.earlier.nonempty59_prefix hMap
  have hTargetState : Terminal16State ((15::J)++[13]) 5 := by
    simpa only [h.earlier.reverse_word59_tail,hf] using h.earlier.right_state59_tail
  have hNextMap : paddedScan (aligned J 1 1) 1 0
      (1+exitCarry (aligned J 1 1).reverse 0) 7=H := by
    have hm := (bit_mods _ h.earlier.image60_exit_bound).2.2.2
    simpa only [hf,hJzero,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
      Nat.reduceDiv,hm] using h.earlier.full_tail60
  exact ⟨z,Z,{
    earlier := h
    last59 := hf
    last57_twelve := hLast12
    last61_four := hA4
    prefix_reverse57 := hPzero
    prefix_forward57 := h.forward57_prefix
    prefix_state57 := hPState
    excess := hExcess
    source_tail_forward := hExcess.tail_forward.trans h.forward57_prefix
    target_reverse := hJzero
    target_forward := h.earlier.forward59_prefix
    target_state := hTargetState
    next_bounded := h.earlier.bounded61_prefix
    next_nonempty := h.earlier.nonempty61_prefix
    next_reverse := hHzero
    next_forward := h.earlier.forward61_prefix
    next_state := h.earlier.right_state61_prefix_four hA4
    full_next_map := hNextMap }⟩

#print axioms phase51_complete_reflected_state
#print axioms phase53_last_fifteen_right_ancestry
#print axioms phase59_last_fifteen_right_ancestry
end PhaseFiftyThreeSeventeenExcessRightAncestry
end UniformCapLeftTailDynamics
