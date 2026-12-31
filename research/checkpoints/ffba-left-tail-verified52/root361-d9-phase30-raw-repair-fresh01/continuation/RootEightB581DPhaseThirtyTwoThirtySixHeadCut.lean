import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase32/34/36 refinement after the phase30 positive tail.
All residual maps, independent carries and literal states remain.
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
namespace B581DPhaseThirtyTwoThirtySixHeadCut

private theorem image_three_decimal (u : Nat) (hu : u≤1) :
    (3+u)/10=0 ∧
    (3+u)%10=3+u := by
  refine ⟨?_,?_⟩ <;> omega

private theorem source_seven_decimal (t : Nat) (ht : t≤1) :
    (7+t)/10=0 ∧
    (7+t)%10=7+t ∧
    8+(7+t)=15+t := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem image_fifteen_decimal (t w : Nat) (ht : t≤1) (hw : w≤1) :
    (15+t+w)/10=1 ∧
    (15+t+w)%10=5+t+w ∧
    (15+t)/10=1 ∧
    (15+t)%10=5+t ∧
    (5+t)+6=11+t := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem source_eleven_decimal (t r : Nat) (ht : t≤1) (hr : r≤1) :
    (11+t+1)/10=1 ∧
    (11+t+1)%10=2+t ∧
    (11+t+r)/10=1 ∧
    (11+t+r)%10=1+t+r ∧
    (2+t)+(1+t+r)=3+2*t+r ∧
    5≤11+t ∧
    11+t≤5+9 ∧
    (11+t)-5=6+t ∧
    (11+t=11 ∨ 11+t=12) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem image_small_decimal (t r k : Nat) (ht : t≤1) (hr : r≤1) (hk : k≤1) :
    (3+2*t+r+k)/10=0 ∧
    (3+2*t+r+k)%10=3+2*t+r+k ∧
    (3+2*t+r)/10=0 ∧
    (3+2*t+r)%10=3+2*t+r ∧
    (3+2*t+r)+6=9+2*t+r ∧
    9≤9+2*t+r ∧
    9+2*t+r≤12 ∧
    6≤9+2*t+r ∧
    9+2*t+r≤6+9 ∧
    (9+2*t+r)-6=3+2*t+r := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

structure DPhaseThirtySixHeadData (W V P Z : List Nat) : Prop where
  word31 : W=11::W.tail
  tail31_reverse : exitCarry W.tail.reverse 0=1
  tail31_bounded : bounded W.tail
  tail31_state : Terminal16State (W.tail++[10]) 8
  image32_tail_bounded : bounded (aligned W.tail 1 0)
  image32_word : aligned W 0 0=3::aligned W.tail 1 0
  image32_reverse : exitCarry (aligned W 0 0).reverse 0=0
  word33 : V=7::V.tail
  reverse33 : exitCarry V.reverse 1=0
  tail33_bounded : bounded V.tail
  tail33_reverse_bit : exitCarry V.tail.reverse 1≤1
  tail33_state : Terminal16State (V.tail++[16,16]) 3
  image34_tail_bounded : bounded (aligned V.tail 0 1)
  image34_word : aligned V 1 1=(15+exitCarry V.tail.reverse 1)::aligned V.tail 0 1
  image34_reverse : exitCarry (aligned V 1 1).reverse 1=1
  word35 : P=(11+exitCarry V.tail.reverse 1)::P.tail
  reverse35 : exitCarry P.reverse 1=1
  tail35_bounded : bounded P.tail
  tail35_reverse_bit : exitCarry P.tail.reverse 1≤1
  tail35_state : Terminal16State (P.tail++[10,13]) (6+exitCarry V.tail.reverse 1)
  image36_tail_bounded : bounded (aligned P.tail 1 1)
  image36_word : aligned P 1 1=(3+2*exitCarry V.tail.reverse 1+exitCarry P.tail.reverse 1)::
      aligned P.tail 1 1
  image36_reverse : exitCarry (aligned P 1 1).reverse 0=0
  word37 : Z=(9+2*exitCarry V.tail.reverse 1+exitCarry P.tail.reverse 1)::Z.tail
  tail37_bounded : bounded Z.tail
  state37 : Terminal16State (Z++[4,10]) 6
  tail37_state : Terminal16State (Z.tail++[4,10])
    (3+2*exitCarry V.tail.reverse 1+exitCarry P.tail.reverse 1)
  head35_cases : P.headD 0=11 ∨ P.headD 0=12
  head37_bounds : 9≤Z.headD 0 ∧ Z.headD 0≤12
  phase32_tail_map : paddedScan (aligned W.tail 1 0) 0 0
    (3+exitCarry (aligned W.tail 1 0).reverse 0) 8=V.tail++[16]
  phase34_tail_map : paddedScan (aligned V.tail 0 1) 1 1
    (5+exitCarry V.tail.reverse 1+exitCarry (aligned V.tail 0 1).reverse 1) 4=
      P.tail++[10]
  phase36_tail_map : paddedScan (aligned P.tail 1 1) 0 0
    (3+2*exitCarry V.tail.reverse 1+exitCarry P.tail.reverse 1+
      exitCarry (aligned P.tail 1 1).reverse 0) 2=Z.tail++[4]
  image32_tail_reverse_bit : exitCarry (aligned W.tail 1 0).reverse 0≤1
  image34_tail_reverse_bit : exitCarry (aligned V.tail 0 1).reverse 1≤1
  image36_tail_reverse_bit : exitCarry (aligned P.tail 1 1).reverse 0≤1

theorem phase32_phase34_phase36_eleven_positive_tail_complete
    (W V P Z : List Nat)
    (hW : bounded W) (hV : bounded V) (hP : bounded P) (hZ : bounded Z)
    (hImage32 : bounded (aligned W 0 0))
    (hImage34 : bounded (aligned V 1 1))
    (hImage36 : bounded (aligned P 1 1))
    (hVNe : V≠[]) (hPNe : P≠[]) (hZNe : Z≠[])
    (hWWord : W=11::W.tail)
    (hTailReverse : exitCarry W.tail.reverse 0=1)
    (hWState : Terminal16State (W++[10]) 3)
    (hVState : Terminal16State (V++[16,16]) 4)
    (hPState : Terminal16State (P++[10,13]) 5)
    (hZState : Terminal16State (Z++[4,10]) (5+exitCarry P.reverse 1))
    (hMap32 : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=V++[16])
    (hMap34 : paddedScan (aligned V 1 1) 0 1
      (5+exitCarry (aligned V 1 1).reverse 1) 4=P++[10])
    (hMap36 : paddedScan (aligned P 1 1) 0 0
      (5+exitCarry P.reverse 1+exitCarry (aligned P 1 1).reverse 0) 2=Z++[4]) :
    DPhaseThirtySixHeadData W V P Z := by
  let A := W.tail
  have hA : bounded A := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem 11 hx)
  let G := aligned A 1 0
  have hImage32Form : aligned W 0 0=3::G := by
    have hh : aligned (11::W.tail) 0 0=3::G := by
      simpa only [hTailReverse,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,
        Nat.reduceAdd,G,A] using (aligned_cons 11 W.tail 0 0)
    exact (congrArg (fun L : List Nat => aligned L 0 0) hWWord).trans hh
  have hG : bounded G := fun x hx => hImage32 x
    (by rw [hImage32Form]; exact List.mem_cons_of_mem 3 hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hD32 := image_three_decimal u hu
  have hImage32Reverse : exitCarry (aligned W 0 0).reverse 0=0 := by
    simpa only [hImage32Form,List.reverse_cons,exit_append,exitCarry,u] using hD32.1
  have hFull32 : paddedScan (3::G) 1 0 3 8=V++[16] := by
    have hh := hMap32
    rw [hImage32Reverse,hImage32Form] at hh
    simpa only [Nat.add_zero] using hh
  obtain ⟨v,J,hVShape⟩ := List.exists_cons_of_ne_nil hVNe
  have hVHead : v=7 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull32
    rw [padded_scan_cons,hVShape] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
      using hh.symm
  have hVWord : V=7::J := by simpa only [hVHead] using hVShape
  have hJ : bounded J := fun x hx => hV x
    (by rw [hVWord]; exact List.mem_cons_of_mem 7 hx)
  let t := exitCarry J.reverse 1
  have ht : t≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hD7 := source_seven_decimal t ht
  have hVReverse : exitCarry V.reverse 1=0 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,t] using hD7.1
  have hTail32 : paddedScan G 0 0 (3+u) 8=J++[16] := by
    have hh := congrArg List.tail hFull32
    rw [padded_scan_cons,hVWord] at hh
    change paddedScan G 0 0 ((3+u)%10) 8=J++[16] at hh
    simpa only [hD32.2] using hh

  let K := aligned J 0 1
  have hImage34Form : aligned V 1 1=(15+t)::K := by
    have hh := aligned_cons 7 J 1 1
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hD7.2.1,hD7.2.2,t,K]
      using (congrArg (fun L : List Nat => aligned L 1 1) hVWord).trans hh
  have hK : bounded K := fun x hx => hImage34 x
    (by rw [hImage34Form]; exact List.mem_cons_of_mem (15+t) hx)
  let w := exitCarry K.reverse 1
  have hw : w≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hD34 := image_fifteen_decimal t w ht hw
  have hImage34Reverse : exitCarry (aligned V 1 1).reverse 1=1 := by
    simpa only [hImage34Form,List.reverse_cons,exit_append,exitCarry,w] using hD34.1
  have hFull34 : paddedScan ((15+t)::K) 0 1 6 4=P++[10] := by
    have hh := hMap34
    rw [hImage34Reverse,hImage34Form] at hh
    simpa only [Nat.reduceAdd] using hh
  obtain ⟨p,B,hPShape⟩ := List.exists_cons_of_ne_nil hPNe
  have hPHead : p=11+t := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull34
    rw [padded_scan_cons,hPShape] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,
      hD34.2.2.2.1,hD34.2.2.2.2] using hh.symm
  have hPWord : P=(11+t)::B := by simpa only [hPHead] using hPShape
  have hB : bounded B := fun x hx => hP x
    (by rw [hPWord]; exact List.mem_cons_of_mem (11+t) hx)
  let r := exitCarry B.reverse 1
  have hr : r≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hD11 := source_eleven_decimal t r ht hr
  have hPReverse : exitCarry P.reverse 1=1 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,r]
      using hD11.2.2.1
  have hTail34 : paddedScan K 1 1 (5+t+w) 4=B++[10] := by
    have hh := congrArg List.tail hFull34
    rw [padded_scan_cons,hPWord] at hh
    change paddedScan K ((15+t)/10) 1 ((15+t+w)%10) 4=B++[10] at hh
    simpa only [hD34.2.2.1,hD34.2.1] using hh

  obtain ⟨hQ35,hR35,hPR,hR35Back,hImage36Linear,hPLo,hPHi,hPSub,hPCases⟩ := hD11
  let F := aligned B 1 1
  have hImage36Form : aligned P 1 1=(3+2*t+r)::F := by
    have hh := aligned_cons (11+t) B 1 1
    simpa only [hQ35,hR35,hR35Back,hImage36Linear,r,F]
      using (congrArg (fun L : List Nat => aligned L 1 1) hPWord).trans hh
  have hF : bounded F := fun x hx => hImage36 x
    (by rw [hImage36Form]; exact List.mem_cons_of_mem (3+2*t+r) hx)
  let k := exitCarry F.reverse 0
  have hk : k≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  obtain ⟨hQ36,hR36,hQ36F,hR36F,hHead36,hZLo,hZHi,hZNormLo,hZNormHi,hZSub⟩ :=
    image_small_decimal t r k ht hr hk
  have hImage36Reverse : exitCarry (aligned P 1 1).reverse 0=0 := by
    simpa only [hImage36Form,List.reverse_cons,exit_append,exitCarry,k] using hQ36
  have hFull36 : paddedScan ((3+2*t+r)::F) 0 0 6 2=Z++[4] := by
    have hh := hMap36
    rw [hPReverse,hImage36Reverse,hImage36Form] at hh
    simpa only [Nat.add_zero,Nat.reduceAdd] using hh
  obtain ⟨z,E,hZShape⟩ := List.exists_cons_of_ne_nil hZNe
  have hZHead : z=9+2*t+r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull36
    rw [padded_scan_cons,hZShape] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hR36F,hHead36]
      using hh.symm
  have hZWord : Z=(9+2*t+r)::E := by simpa only [hZHead] using hZShape
  have hE : bounded E := fun x hx => hZ x
    (by rw [hZWord]; exact List.mem_cons_of_mem (9+2*t+r) hx)
  have hTail36 : paddedScan F 0 0 (3+2*t+r+k) 2=E++[4] := by
    have hh := congrArg List.tail hFull36
    rw [padded_scan_cons,hZWord] at hh
    change paddedScan F ((3+2*t+r)/10) 0 ((3+2*t+r+k)%10) 2=E++[4] at hh
    simpa only [hQ36F,hR36] using hh
  have hAState : Terminal16State (A++[10]) 8 := by
    have hh : Terminal16State (11::(A++[10])) 3 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++[10]) 3) hWWord) hWState
    have hn := terminal16_normal_step (A++[10]) 3 11 hh (by decide) (by decide)
    simpa only [Nat.reduceSub] using hn
  have hJState : Terminal16State (J++[16,16]) 3 := by
    have hh : Terminal16State (7::(J++[16,16])) 4 := by
      simpa only [hVWord,List.cons_append] using hVState
    have hn := terminal16_normal_step (J++[16,16]) 4 7 hh (by decide) (by decide)
    simpa only [Nat.reduceSub] using hn
  have hBState : Terminal16State (B++[10,13]) (6+t) := by
    have hh : Terminal16State ((11+t)::(B++[10,13])) 5 := by
      simpa only [hPWord,List.cons_append] using hPState
    have hn := terminal16_normal_step (B++[10,13]) 5 (11+t) hh hPLo hPHi
    simpa only [hPSub] using hn
  have hZStateSix : Terminal16State (Z++[4,10]) 6 := by
    simpa only [hPReverse,Nat.reduceAdd] using hZState
  have hEState : Terminal16State (E++[4,10]) (3+2*t+r) := by
    have hh : Terminal16State ((9+2*t+r)::(E++[4,10])) 6 := by
      simpa only [hZWord,List.cons_append] using hZStateSix
    have hn := terminal16_normal_step (E++[4,10]) 6 (9+2*t+r) hh hZNormLo hZNormHi
    simpa only [hZSub] using hn

  have hPHeadCases : P.headD 0=11 ∨ P.headD 0=12 := by
    simpa only [hPWord,List.headD_cons] using hPCases
  have hZHeadBounds : 9≤Z.headD 0 ∧ Z.headD 0≤12 := by
    simpa only [hZWord,List.headD_cons] using (And.intro hZLo hZHi)
  have hJCanonical : J=V.tail := (congrArg List.tail hVWord).symm
  have hBCanonical : B=P.tail := (congrArg List.tail hPWord).symm
  have hECanonical : E=Z.tail := (congrArg List.tail hZWord).symm
  subst J
  subst B
  subst E
  exact
    { word31 := hWWord
      tail31_reverse := hTailReverse
      tail31_bounded := hA
      tail31_state := hAState
      image32_tail_bounded := hG
      image32_word := hImage32Form
      image32_reverse := hImage32Reverse
      word33 := hVWord
      reverse33 := hVReverse
      tail33_bounded := hJ
      tail33_reverse_bit := ht
      tail33_state := hJState
      image34_tail_bounded := hK
      image34_word := hImage34Form
      image34_reverse := hImage34Reverse
      word35 := hPWord
      reverse35 := hPReverse
      tail35_bounded := hB
      tail35_reverse_bit := hr
      tail35_state := hBState
      image36_tail_bounded := hF
      image36_word := hImage36Form
      image36_reverse := hImage36Reverse
      word37 := hZWord
      tail37_bounded := hE
      state37 := hZStateSix
      tail37_state := hEState
      head35_cases := hPHeadCases
      head37_bounds := hZHeadBounds
      phase32_tail_map := hTail32
      phase34_tail_map := hTail34
      phase36_tail_map := hTail36
      image32_tail_reverse_bit := hu
      image34_tail_reverse_bit := hw
      image36_tail_reverse_bit := hk }

end B581DPhaseThirtyTwoThirtySixHeadCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyTwoThirtySixHeadCut.phase32_phase34_phase36_eleven_positive_tail_complete
