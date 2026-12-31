import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenCompleteCoupling

/-! Exact earlier carry restrictions in the high14 zero following-port arm.
The phase42 first-cell equation is coupled to the SAME phase38 witnesses.
The phase41 head16 branch retains both complete residual maps.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHighFourteenCompleteCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenZeroPhaseFortyTwo

private theorem exact_phase42_head
    (n e f b : Nat) (hn : n=15+2*e+f)
    (he : e≤1) (hf : f≤1) (hb : b≤1) (hef : e+f≤1) :
    ((n+1)%10+(n+b)%10)%10+6=7+4*e+2*f+b := by
  have hn15 : 15≤n := by omega
  have hn17 : n≤17 := by omega
  have hFirst : (n+1)%10=n-9 := by omega
  have hSecond : (n+b)%10=n+b-10 := by omega
  have hMod : ((n-9)+(n+b-10))%10=(n-9)+(n+b-10)-10 := by omega
  rw [hFirst,hSecond,hMod]
  omega

private theorem split_large_four
    (R F : List Nat) (x : Nat) (hx : 7≤x) (h : x::F=R++[4]) :
    R=x::R.tail ∧ F=R.tail++[4] := by
  cases R with
  | nil =>
    have hh : x=4 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) h
    omega
  | cons y A =>
    have hh : x=y := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) h
    have ht : F=A++[4] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
    exact ⟨congrArg (fun k : Nat => k::A) hh.symm,ht⟩

private theorem zero_phase42_ports
    (e f b r : Nat) (h : (7+4*e+2*f+b+r)/10=0) :
    e=0 ∧ (f=1 → b=0 ∧ r=0) := by
  constructor
  · omega
  · intro hf
    constructor <;> omega

structure ZeroFollowingData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : HighFourteenCompleteData W V P Z U T S L a
  following37_zero : exitCarry Z.tail.tail.reverse 0=0
  word39 : U=4::3::U.tail.tail
  map38 : U.tail.tail=phase38Scan (aligned Z.tail.tail 0 0) 1
    (1+exitCarry (aligned Z.tail.tail 0 0).reverse 0)
  word41 : T=12::(15+exitCarry U.tail.tail.reverse 1)::T.tail.tail
  word43 : S=12::9::(7+2*exitCarry U.tail.tail.reverse 1+
    exitCarry T.tail.tail.reverse 1)::S.tail.tail.tail
  following41_cases : T.tail.headD 0=15 ∨ T.tail.headD 0=16
  following43_upper : S.tail.tail.headD 0≤9
  sixteen_ports : exitCarry U.tail.tail.reverse 1=1 →
    exitCarry T.tail.tail.reverse 1=0 ∧ exitCarry S.tail.tail.tail.reverse 0=0

/-- A zero phase43 following port excludes the SAME phase38 e=1 witness.
It leaves phase41 head15/16 and keeps the exact phase38 residual. -/
theorem phase43_zero_forces_phase37_following_zero
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0) :
    ZeroFollowingData W V P Z U T S L a := by
  obtain ⟨e,f,v,F,heEq,hfEq,hvEq,he,hf,hv,hef,hUWord,hFMap,hTWord⟩ :=
    hData.following38
  let G := T.tail.tail
  let R := S.tail.tail
  let H := S.tail.tail.tail
  let n := 15+2*e+f
  let b := exitCarry G.reverse 1
  have hG : bounded G := fun k hk =>
    hData.later.bounded41 k (List.mem_of_mem_tail (List.mem_of_mem_tail hk))
  have hb : b≤1 := exit_bound G.reverse 1 (by decide)
    (fun k hk => hG k (List.mem_reverse.mp hk))
  have hTExact : T.tail=n::G := hTWord
  let g := (n+1)%10+(n+b)%10
  let J := aligned G ((n+1)/10) 1
  have hImage : aligned T.tail 1 1=g::J :=
    (congrArg (fun X : List Nat => aligned X 1 1) hTExact).trans
      (aligned_cons n G 1 1)
  have hHead : g%10+6=7+4*e+2*f+b :=
    exact_phase42_head n e f b rfl he hf hb hef
  have hCons : (7+4*e+2*f+b)::paddedScan J (g/10) 0
      ((g+exitCarry J.reverse 0)%10) 2=R++[4] := by
    have hh := hData.phase42_second_residual
    change paddedScan (aligned T.tail 1 1) 0 0 6 2=R++[4] at hh
    rw [hImage,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hHead] using hh
  obtain ⟨hRShape,_⟩ := split_large_four R
    (paddedScan J (g/10) 0 ((g+exitCarry J.reverse 0)%10) 2)
    (7+4*e+2*f+b) (by omega) hCons
  have hRWord : R=(7+4*e+2*f+b)::H := hRShape
  have hPort : (7+4*e+2*f+b+exitCarry H.reverse 0)/10=0 := by
    have hh : exitCarry R.reverse 0=0 := hZero
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry] using hh
  obtain ⟨heZero,hIfOne⟩ := zero_phase42_ports e f b (exitCarry H.reverse 0) hPort
  have hUZero : U.tail=3::F := by
    simpa only [heZero,Nat.add_zero] using hUWord
  have hFTail : U.tail.tail=F := by
    simpa only [List.tail_cons] using congrArg List.tail hUZero
  have hFCary : f=exitCarry U.tail.tail.reverse 1 := by
    simpa only [hFTail] using hfEq
  have hGWord : T.tail=(15+exitCarry U.tail.tail.reverse 1)::G := by
    simpa only [heZero,Nat.reduceMul,Nat.add_zero,hFCary] using hTWord
  have hRFinal : R=(7+2*exitCarry U.tail.tail.reverse 1+b)::H := by
    simpa only [heZero,Nat.reduceMul,Nat.add_zero,hFCary] using hRWord
  have hFBit : exitCarry U.tail.tail.reverse 1≤1 := by
    simpa only [hFCary] using hf
  have hUpper : R.headD 0≤9 := by
    have hp : 7+4*e+2*f+b≤9 := by omega
    simpa only [hRWord,List.headD_cons] using hp
  refine
    { earlier := hData
      following37_zero := ?_
      word39 := ?_
      map38 := ?_
      word41 := ?_
      word43 := ?_
      following41_cases := ?_
      following43_upper := hUpper
      sixteen_ports := ?_ }
  · exact heEq.symm.trans heZero
  · have hh : U.tail=3::U.tail.tail := by
      simpa only [hFTail] using hUZero
    exact hData.word39.trans (congrArg (fun X : List Nat => 4::X) hh)
  · have hh := hFMap
    rw [heZero] at hh
    simpa only [Nat.add_zero,hvEq,←hFTail] using hh
  · exact hData.word41.trans (congrArg (fun X : List Nat => 12::X) hGWord)
  · exact hData.word43.trans (congrArg (fun X : List Nat => 12::9::X) hRFinal)
  · have hHeadT : T.tail.headD 0=15+exitCarry U.tail.tail.reverse 1 := by
      simpa only [List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hGWord
    omega
  · intro hFOne
    have hfOne : f=1 := hFCary.trans hFOne
    exact hIfOne hfOne

private theorem zero_reverse_four_border_upper
    (H : List Nat) (hZero : exitCarry H.reverse 0=0) :
    (H++[4]).headD 0≤9 := by
  cases H with
  | nil => decide
  | cons x A =>
    have hh : (x+exitCarry A.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZero
    have hx : x≤9 := by omega
    simpa only [List.cons_append,List.headD_cons] using hx

private theorem phase42_zero_target_nine
    (x c g k w : Nat) (hx7 : 7≤x) (hc : c≤1) (hk : k≤1)
    (hSource : (x+c)/10=0)
    (hG : g=(x+1)%10+(x+c)%10)
    (hW : w=(g+k)/10)
    (hOut : (g+1)%10+(3+w)≤9) :
    x=9 ∧ c=0 := by
  have hx9 : x≤9 := by omega
  by_cases hx8 : x≤8
  · have hFirst : (x+1)%10=x+1 := by omega
    have hSecond : (x+c)%10=x+c := by omega
    have hg : g=2*x+1+c := by
      rw [hFirst,hSecond] at hG
      omega
    have hg15 : 15≤g := by omega
    have hg18 : g≤18 := by omega
    have hwOne : w=1 := by omega
    have hRem : (g+1)%10=g-9 := by omega
    rw [hRem,hwOne] at hOut
    omega
  · constructor <;> omega

/-- In the same zero following-port arm, phase41 second16 forces its
third coefficient9 and a zero following reverse1 port. The complete
phase40/42 residuals and the literal [10,13] state2 remain. -/
theorem phase41_sixteen_forces_next_nine
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0)
    (hSixteen : T.tail.headD 0=16) :
    ZeroFollowingData W V P Z U T S L a ∧
    exitCarry U.tail.tail.reverse 1=1 ∧
    T=12::16::9::T.tail.tail.tail ∧
    exitCarry T.tail.tail.tail.reverse 1=0 ∧
    exitCarry S.tail.tail.tail.reverse 0=0 ∧
    Terminal16State (T.tail.tail.tail++[10,13]) 2 ∧
    paddedScan (aligned U.tail.tail 0 1) 0 1
      (7+exitCarry (aligned U.tail.tail 0 1).reverse 1) 4=
        T.tail.tail++[10] ∧
    paddedScan (aligned T.tail.tail 1 1) 1 0
      (3+exitCarry (aligned T.tail.tail 1 1).reverse 0) 2=
        S.tail.tail.tail++[4] := by
  have hCut := phase43_zero_forces_phase37_following_zero
    W V P Z U T S L a hData hZero
  let F := U.tail.tail
  let G := T.tail.tail
  let H := S.tail.tail.tail
  have hFOne : exitCarry F.reverse 1=1 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hCut.word41
    simp only [List.tail_cons,List.headD_cons] at hh
    rw [hSixteen] at hh
    change (16 : Nat)=15+exitCarry F.reverse 1 at hh
    omega
  have hPorts := hCut.sixteen_ports hFOne
  have hGZero : exitCarry G.reverse 1=0 := hPorts.1
  have hHZero : exitCarry H.reverse 0=0 := hPorts.2
  have hTWord : T.tail=16::G := by
    have hh := congrArg List.tail hCut.word41
    simp only [List.tail_cons] at hh
    change T.tail=(15+exitCarry F.reverse 1)::G at hh
    simpa only [hFOne,Nat.reduceAdd] using hh
  have hUWord : U.tail=3::F := by
    simpa only [List.tail_cons] using congrArg List.tail hCut.word39
  have hRWord : S.tail.tail=9::H := by
    have hh := congrArg (fun X : List Nat => X.tail.tail) hCut.word43
    simp only [List.tail_cons] at hh
    change S.tail.tail=(7+2*exitCarry F.reverse 1+exitCarry G.reverse 1)::H at hh
    simpa only [hFOne,hGZero,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hh
  have hG : bounded G := fun n hn =>
    hData.later.bounded41 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hGNe : G≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hGZero
    omega
  have hImageU : aligned U 1 1=9::aligned U.tail 0 1 := by
    simpa only [hData.tail39_reverse,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hData.word39).trans
        (aligned_cons 4 U.tail 1 1)
  have hImageUTail : aligned U.tail 0 1=7::aligned F 0 1 := by
    simpa only [hFOne,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 0 1) hUWord).trans
        (aligned_cons 3 F 0 1)
  have hImageUTailBound : bounded (aligned U.tail 0 1) := fun n hn =>
    hData.later.image40_bounded n
      (by rw [hImageU]; exact List.mem_cons_of_mem 9 hn)
  have hImageF : bounded (aligned F 0 1) := fun n hn =>
    hImageUTailBound n
      (by rw [hImageUTail]; exact List.mem_cons_of_mem 7 hn)
  let j := exitCarry (aligned F 0 1).reverse 1
  have hj : j≤1 := exit_bound (aligned F 0 1).reverse 1 (by decide)
    (fun n hn => hImageF n (List.mem_reverse.mp hn))
  have hMap40 : paddedScan (aligned F 0 1) 0 1 (7+j) 4=G++[10] := by
    have hh := hData.phase40_residual
    rw [hImageUTail,padded_scan_cons,hTWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    change paddedScan (aligned F 0 1) 0 1 ((7+j)%10) 4=G++[10] at ht
    have hm : (7+j)%10=7+j := by omega
    simpa only [hm] using ht
  have hImageT : aligned T.tail 1 1=13::aligned G 1 1 := by
    simpa only [hGZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hTWord).trans
        (aligned_cons 16 G 1 1)
  have hImageTTailBound : bounded (aligned T.tail 1 1) := fun n hn =>
    hData.later.image42_bounded n
      (by rw [hData.image42_word]; exact List.mem_cons_of_mem 5 hn)
  have hImageG : bounded (aligned G 1 1) := fun n hn =>
    hImageTTailBound n (by rw [hImageT]; exact List.mem_cons_of_mem 13 hn)
  let w := exitCarry (aligned G 1 1).reverse 0
  have hw : w≤1 := exit_bound (aligned G 1 1).reverse 0 (by decide)
    (fun n hn => hImageG n (List.mem_reverse.mp hn))
  have hMap42 : paddedScan (aligned G 1 1) 1 0 (3+w) 2=H++[4] := by
    have hh := hData.phase42_second_residual
    rw [hImageT,padded_scan_cons,hRWord,List.cons_append] at hh
    have ht := congrArg List.tail hh
    change paddedScan (aligned G 1 1) 1 0 ((13+w)%10) 2=H++[4] at ht
    have hm : (13+w)%10=3+w := by omega
    simpa only [hm] using ht
  obtain ⟨x,A,hGWord⟩ := List.exists_cons_of_ne_nil hGNe
  have hA : bounded A := fun n hn =>
    hG n (by rw [hGWord]; exact List.mem_cons_of_mem x hn)
  let c := exitCarry A.reverse 1
  have hc : c≤1 := exit_bound A.reverse 1 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hSource : (x+c)/10=0 := by
    simpa only [hGWord,List.reverse_cons,exit_append,exitCarry,c] using hGZero
  have hx7 : 7≤x := by
    have hh := (scan4_head_bounds (aligned F 0 1) 0 1 (7+j) (by decide)).1
    rw [hMap40,hGWord,List.cons_append,List.headD_cons] at hh
    omega
  let g := (x+1)%10+(x+c)%10
  let K := aligned A ((x+1)/10) 1
  have hImageGWord : aligned G 1 1=g::K :=
    (congrArg (fun X : List Nat => aligned X 1 1) hGWord).trans
      (aligned_cons x A 1 1)
  have hK : bounded K := fun n hn =>
    hImageG n (by rw [hImageGWord]; exact List.mem_cons_of_mem g hn)
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hW : w=(g+k)/10 := by
    simp only [w,hImageGWord,List.reverse_cons,exit_append,exitCarry,k]
  have hHead42 : (g+1)%10+(3+w)=(H++[4]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap42
    rw [hImageGWord,padded_scan_cons] at hh
    simpa only [List.headD_cons] using hh
  have hOut : (g+1)%10+(3+w)≤9 := by
    rw [hHead42]
    exact zero_reverse_four_border_upper H hHZero
  obtain ⟨hxNine,hcZero⟩ :=
    phase42_zero_target_nine x c g k w hx7 hc hk hSource rfl hW hOut
  have hGFinal : G=9::A := by
    simpa only [hxNine] using hGWord
  have hAZero : exitCarry A.reverse 1=0 := hcZero
  have hATail : T.tail.tail.tail=A := by
    simpa only [List.tail_cons] using congrArg List.tail hGFinal
  have hTFull : T=12::16::9::A :=
    hData.word41.trans
      ((congrArg (fun X : List Nat => 12::X) hTWord).trans
        (congrArg (fun X : List Nat => 12::16::X) hGFinal))
  have hStateT : Terminal16State (T++[10,13]) 3 := by
    have hh := padded_terminal16_state (aligned U 1 1) (T++[10]) 0 1
      (a+exitCarry (aligned U 1 1).reverse 1) 4 3
      hData.later.image40_bounded (by decide) (by decide) (by decide)
      (by simp only [hData.coefficient40,Nat.add_zero]) hData.later.map40.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hStateSixteen : Terminal16State ((16::9::A)++[10,13]) 9 := by
    have hh : Terminal16State (12::((16::9::A)++[10,13])) 3 := by
      simpa only [hTFull,List.cons_append] using hStateT
    simpa only [Nat.reduceSub] using
      terminal16_normal_step ((16::9::A)++[10,13]) 3 12 hh (by decide) (by decide)
  have hStateNine : Terminal16State ((9::A)++[10,13]) 7 := by
    have hh : Terminal16State (16::((9::A)++[10,13])) 9 := by
      simpa only [List.cons_append] using hStateSixteen
    simpa only [Nat.reduceSub] using
      terminal16_normal_step ((9::A)++[10,13]) 9 16 hh (by decide) (by decide)
  have hStateA : Terminal16State (A++[10,13]) 2 := by
    have hh : Terminal16State (9::(A++[10,13])) 7 := by
      simpa only [List.cons_append] using hStateNine
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (A++[10,13]) 7 9 hh (by decide) (by decide)
  refine ⟨hCut,hFOne,?_,?_,hHZero,?_,hMap40,hMap42⟩
  · simpa only [hATail] using hTFull
  · simpa only [hATail] using hAZero
  · simpa only [hATail] using hStateA

end B581DHighFourteenZeroPhaseFortyTwo
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenZeroPhaseFortyTwo.phase43_zero_forces_phase37_following_zero
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenZeroPhaseFortyTwo.phase41_sixteen_forces_next_nine
