import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! SAME phase30/32/34 predecessor restriction. The existing phase30
carry complement supplies the zero source-tail port; no carry table is
reproved here. All three consumed-cell maps and literal states remain.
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
namespace B581DSourceNinePhaseThirtyFiveTenCut

private theorem small_image_eight (u : Nat) (hu : u≤1) :
    (8+u)/10=0 ∧ (8+u)%10=8+u := by
  constructor <;> omega

private theorem phase32_decimal (s u : Nat) (hs : s≤1) (hu : u≤1) :
    (11+s)%10=1+s ∧
    (2+s+u)/10=0 ∧ (2+s+u)%10=2+s+u ∧
    (2+s+1)/10=0 ∧ (2+s+1)%10=3+s := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem phase34_decimal (s t u : Nat)
    (hs : s≤1) (ht : t≤1) (hu : u≤1) :
    (6+s+1)/10=0 ∧ (6+s+1)%10=7+s ∧
    (6+s+t)%10=6+s+t ∧
    (13+2*s+t+u)/10=1 ∧
    (13+2*s+t+u)%10=3+2*s+t+u ∧
    (13+2*s+t)%10=3+2*s+t := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

private theorem phase34_select_ten (s t p : Nat)
    (hs : s≤1) (ht : t≤1)
    (hHead : 9+2*s+t=p) (hP : p=10 ∨ p=15) :
    s=0 ∧ t=1 ∧ p=10 := by
  rcases hP with hP|hP <;> omega

theorem phase30_four_zero_tail_complete
    (A W : List Nat) (hReverse : exitCarry A.reverse 1=0)
    (hImage : bounded (aligned (4::A) 0 1))
    (hMap : paddedScan (aligned (4::A) 0 1) 1 0
      (2+exitCarry (aligned (4::A) 0 1).reverse 0) 2=W) :
    aligned (4::A) 0 1=8::aligned A 0 1 ∧
      bounded (aligned A 0 1) ∧
      exitCarry (aligned (4::A) 0 1).reverse 0=0 ∧
      W=11::W.tail ∧
      paddedScan (aligned A 0 1) 0 0
        (8+exitCarry (aligned A 0 1).reverse 0) 2=W.tail := by
  let G := aligned A 0 1
  have hForm : aligned (4::A) 0 1=8::G := by
    simp only [aligned_cons,hReverse,Nat.add_zero,Nat.reduceMod,
      Nat.reduceDiv,Nat.reduceAdd,G]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hForm]; exact List.mem_cons_of_mem 8 hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hDecimal := small_image_eight u hu
  have hWholeReverse : exitCarry (aligned (4::A) 0 1).reverse 0=0 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hDecimal.1
  have hFull : paddedScan (8::G) 1 0 2 2=W := by
    have hh := hMap
    rw [hWholeReverse,hForm] at hh
    simpa only [Nat.add_zero] using hh
  have hWord : W=11::paddedScan G 0 0 (8+u) 2 := by
    simpa only [padded_scan_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      hDecimal.2,u] using hFull.symm
  have hTail : paddedScan G 0 0 (8+u) 2=W.tail := by
    simpa only [List.tail_cons] using (congrArg List.tail hWord).symm
  have hCanonical : W=11::W.tail :=
    hWord.trans (congrArg (fun L : List Nat => 11::L) hTail)
  exact ⟨hForm,hG,hWholeReverse,hCanonical,hTail⟩

structure PhaseThirtyFiveTenData (W V P : List Nat) : Prop where
  word31 : W=11::W.tail
  tail31_bounded : bounded W.tail
  tail31_reverse : exitCarry W.tail.reverse 0=0
  tail31_state : Terminal16State (W.tail++[10]) 8
  image32_bounded : bounded (aligned W.tail 1 0)
  image32_word : aligned W 0 0=2::aligned W.tail 1 0
  image32_reverse : exitCarry (aligned W 0 0).reverse 0=0
  word33 : V=6::V.tail
  tail33_bounded : bounded V.tail
  tail33_reverse : exitCarry V.tail.reverse 1=1
  tail33_state : Terminal16State (V.tail++[16,16]) 2
  image34_bounded : bounded (aligned V.tail 0 1)
  image34_word : aligned V 1 1=14::aligned V.tail 0 1
  image34_reverse : exitCarry (aligned V 1 1).reverse 1=1
  word35 : P=10::P.tail
  tail35_bounded : bounded P.tail
  tail35_state : Terminal16State (P.tail++[10,13]) 5
  phase32_tail_map :
    paddedScan (aligned W.tail 1 0) 0 0
      (2+exitCarry (aligned W.tail 1 0).reverse 0) 8=V.tail++[16]
  phase34_tail_map :
    paddedScan (aligned V.tail 0 1) 1 1
      (4+exitCarry (aligned V.tail 0 1).reverse 1) 4=P.tail++[10]

theorem phase32_phase34_eleven_to_ten_complete
    (W V P : List Nat) (hW : bounded W) (hV : bounded V) (hP : bounded P)
    (hImage32 : bounded (aligned W 0 0))
    (hImage34 : bounded (aligned V 1 1))
    (hVNe : V≠[]) (hPNe : P≠[])
    (hWWord : W=11::W.tail)
    (hPHeads : P.headD 0=10 ∨ P.headD 0=15)
    (hWState : Terminal16State (W++[10]) 3)
    (hVState : Terminal16State (V++[16,16]) 4)
    (hPState : Terminal16State (P++[10,13]) 5)
    (hMap32 : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=V++[16])
    (hMap34 : paddedScan (aligned V 1 1) 0 1
      (5+exitCarry (aligned V 1 1).reverse 1) 4=P++[10]) :
    PhaseThirtyFiveTenData W V P := by
  let A := W.tail
  have hA : bounded A := fun x hx => hW x
    (by rw [hWWord]; exact List.mem_cons_of_mem 11 hx)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let G := aligned A 1 0
  have hD32first := phase32_decimal s 0 hs (by decide)
  have hImage32Form : aligned W 0 0=(2+s)::G := by
    have hh := aligned_cons 11 A 0 0
    have hLinear : 1+(1+s)=2+s := by omega
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,
      hD32first.1,hLinear,s,G] using
      (congrArg (fun L : List Nat => aligned L 0 0) hWWord).trans hh
  have hG : bounded G := fun x hx => hImage32 x
    (by rw [hImage32Form]; exact List.mem_cons_of_mem (2+s) hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hD32 := phase32_decimal s u hs hu
  have hImage32Reverse : exitCarry (aligned W 0 0).reverse 0=0 := by
    simpa only [hImage32Form,List.reverse_cons,exit_append,exitCarry,u]
      using hD32.2.1
  have hFull32 : paddedScan ((2+s)::G) 1 0 3 8=V++[16] := by
    have hh := hMap32
    rw [hImage32Reverse,hImage32Form] at hh
    simpa only [Nat.add_zero] using hh
  obtain ⟨v,J,hVShape⟩ := List.exists_cons_of_ne_nil hVNe
  have hVHead : v=6+s := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull32
    rw [padded_scan_cons,hVShape] at hh
    have he : (3+s)+3=6+s := by omega
    simpa only [List.cons_append,List.headD_cons,hD32.2.2.2.2,he] using hh.symm
  have hVWord : V=(6+s)::J := by simpa only [hVHead] using hVShape
  have hJ : bounded J := fun x hx => hV x
    (by rw [hVWord]; exact List.mem_cons_of_mem (6+s) hx)
  let t := exitCarry J.reverse 1
  have ht : t≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  let K := aligned J 0 1
  have hD34first := phase34_decimal s t 0 hs ht (by decide)
  have hImage34Form : aligned V 1 1=(13+2*s+t)::K := by
    have hh := aligned_cons (6+s) J 1 1
    have hLinear : (7+s)+(6+s+t)=13+2*s+t := by omega
    simpa only [hD34first.1,hD34first.2.1,hD34first.2.2.1,
      hLinear,t,K] using
      (congrArg (fun L : List Nat => aligned L 1 1) hVWord).trans hh
  have hK : bounded K := fun x hx => hImage34 x
    (by rw [hImage34Form]; exact List.mem_cons_of_mem (13+2*s+t) hx)
  let w := exitCarry K.reverse 1
  have hw : w≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hD34 := phase34_decimal s t w hs ht hw
  have hImage34Reverse : exitCarry (aligned V 1 1).reverse 1=1 := by
    simpa only [hImage34Form,List.reverse_cons,exit_append,exitCarry,w]
      using hD34.2.2.2.1
  have hFull34 :
      paddedScan ((13+2*s+t)::K) 0 1 6 4=P++[10] := by
    have hh := hMap34
    rw [hImage34Reverse,hImage34Form] at hh
    simpa only [Nat.reduceAdd] using hh
  obtain ⟨p,B,hPShape⟩ := List.exists_cons_of_ne_nil hPNe
  have hPChoices : p=10 ∨ p=15 := by
    simpa only [hPShape,List.headD_cons] using hPHeads
  have hPHead : 9+2*s+t=p := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull34
    rw [padded_scan_cons,hPShape] at hh
    have he : (3+2*s+t)+6=9+2*s+t := by omega
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,
      hD34.2.2.2.2.2,he] using hh
  obtain ⟨hs0,ht1,hp10⟩ := phase34_select_ten s t p hs ht hPHead hPChoices
  have hVFixed : V=6::J := by simpa only [hs0,Nat.add_zero] using hVWord
  have hPFixed : P=10::B := by simpa only [hp10] using hPShape
  have hGFixed : aligned W 0 0=2::G := by
    simpa only [hs0,Nat.add_zero] using hImage32Form
  have hKFixed : aligned V 1 1=14::K := by
    simpa only [hs0,ht1,Nat.reduceMul,Nat.reduceAdd] using hImage34Form
  have hTail32 : paddedScan G 0 0 (2+u) 8=J++[16] := by
    have hh := congrArg List.tail hFull32
    rw [padded_scan_cons,hVFixed] at hh
    change paddedScan G ((2+s+1)/10) 0 ((2+s+u)%10) 8=J++[16] at hh
    rw [hD32.2.2.2.1,hD32.2.2.1] at hh
    simpa only [hs0,Nat.add_zero] using hh
  have hTail34 : paddedScan K 1 1 (4+w) 4=B++[10] := by
    have hh := congrArg List.tail hFull34
    rw [padded_scan_cons,hPFixed] at hh
    change paddedScan K ((13+2*s+t)/10) 1
      ((13+2*s+t+w)%10) 4=B++[10] at hh
    have hQ : (13+2*s+t)/10=1 :=
      (phase34_decimal s t 0 hs ht (by decide)).2.2.2.1
    rw [hQ,hD34.2.2.2.2.1] at hh
    simpa only [hs0,ht1,Nat.reduceMul,Nat.reduceAdd] using hh
  have hAState : Terminal16State (A++[10]) 8 := by
    have hh : Terminal16State (11::(A++[10])) 3 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++[10]) 3)
        hWWord) hWState
    have hn := terminal16_normal_step (A++[10]) 3 11 hh
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hn
  have hJState : Terminal16State (J++[16,16]) 2 := by
    have hh : Terminal16State (6::(J++[16,16])) 4 := by
      simpa only [hVFixed,List.cons_append] using hVState
    have hn := terminal16_normal_step (J++[16,16]) 4 6 hh
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hn
  have hBState : Terminal16State (B++[10,13]) 5 := by
    have hh : Terminal16State (10::(B++[10,13])) 5 := by
      simpa only [hPFixed,List.cons_append] using hPState
    have hn := terminal16_normal_step (B++[10,13]) 5 10 hh
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hn
  have hB : bounded B := fun x hx => hP x
    (by rw [hPFixed]; exact List.mem_cons_of_mem 10 hx)
  have hJCanonical : J=V.tail := (congrArg List.tail hVFixed).symm
  have hBCanonical : B=P.tail := (congrArg List.tail hPFixed).symm
  subst J
  subst B
  exact
    { word31 := hWWord
      tail31_bounded := hA
      tail31_reverse := hs0
      tail31_state := hAState
      image32_bounded := hG
      image32_word := hGFixed
      image32_reverse := hImage32Reverse
      word33 := hVFixed
      tail33_bounded := hJ
      tail33_reverse := ht1
      tail33_state := hJState
      image34_bounded := hK
      image34_word := hKFixed
      image34_reverse := hImage34Reverse
      word35 := hPFixed
      tail35_bounded := hB
      tail35_state := hBState
      phase32_tail_map := hTail32
      phase34_tail_map := hTail34 }

end B581DSourceNinePhaseThirtyFiveTenCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DSourceNinePhaseThirtyFiveTenCut.phase30_four_zero_tail_complete
#print axioms UniformCapLeftTailDynamics.B581DSourceNinePhaseThirtyFiveTenCut.phase32_phase34_eleven_to_ten_complete
