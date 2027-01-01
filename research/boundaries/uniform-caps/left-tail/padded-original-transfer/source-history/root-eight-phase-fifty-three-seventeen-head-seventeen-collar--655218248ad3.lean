import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive

/-! The head17/state7 row retains the complete earlier recurrence and the
actual61--68 collar. Its same phase61 tail has positive reverse-zero
outlet, and the complete60/62 maps exclude phase59 tail head5.
All full residual maps and both future tails remain explicit.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenSecondPositive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenHeadSeventeenCollar

private theorem low_tail_head_impossible
    (k u q z v : Nat)
    (hk0 : 9≤k) (hk1 : k≤10)
    (hu : u≤1) (hq : q≤1) (hv : v≤1)
    (hK : (k+u)/10=1)
    (hHead : ((k+1)%10+(k+u)%10+1)%10+5+
      ((k+1)%10+(k+u)%10+q)/10=z)
    (hR : (z+v)/10=1) : False := by
  by_cases hkNine : k=9
  · have huOne : u=1 := by omega
    subst k
    subst u
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hHead
    have hqZero : q/10=0 := by omega
    rw [hqZero] at hHead
    omega
  · have hkTen : k=10 := by omega
    subst k
    have hMod : (10+u)%10=u := by omega
    have hImage : (10+1)%10+(10+u)%10=1+u := by
      rw [hMod]
      simp only [Nat.reduceAdd,Nat.reduceMod]
    rw [hImage] at hHead
    have hDigit : (1+u+1)%10=2+u := by
      rw [Nat.mod_eq_of_lt (show 1+u+1<10 by omega)]
      omega
    have hQuot : (1+u+q)/10=0 := by omega
    rw [hDigit,hQuot] at hHead
    omega

structure SeventeenHeadSeventeenData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat) : Prop where
  earlier : SeventeenLateRecurrenceData Q C D E F K 1 1 0
  frames61_64 : SixtyOneSixtyFourReturningData Q
  later65_69 : SixtyFiveTwelveSixtyNineData Q A B
  word62 : Q 62=15::aligned K 1 0
  word63 : Q 63=8::R
  word64 : Q 64=18::aligned R 0 1
  canonical63 : R=(Q 63).tail
  bounded63_tail : bounded R
  bounded61_image : bounded (aligned K 1 0)
  bounded63_image : bounded (aligned R 0 1)
  nonempty63_tail : R≠[]
  reverse61_tail : exitCarry K.reverse 0=1
  forward61_tail : exitCarry K 1=0
  reverse63_tail : exitCarry R.reverse 1=1
  forward63_tail : exitCarry R 0=1
  state63_tail : Terminal16State (R++[16,16]) 6
  residual62 : paddedScan (aligned K 1 0) 1 0
    (5+exitCarry (aligned K 1 0).reverse 0) 8=R++[16]
  residual64 : paddedScan (aligned R 0 1) 1 1
    (8+exitCarry (aligned R 0 1).reverse 1) 4=A++[10]
  length63_tail : R.length=K.length
  length65_tail : A.length=R.length
  source59_head_lower : 6≤F.headD 0
  source59_head_upper : F.headD 0≤9

private theorem phase60_head_five_impossible
    (Q : Nat → List Nat) (C D E F K R : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 1 1 0)
    (hR : bounded R) (hRne : R≠[])
    (hKImage : bounded (aligned K 1 0))
    (hKReverse : exitCarry K.reverse 0=1)
    (hRReverse : exitCarry R.reverse 1=1)
    (h62 : paddedScan (aligned K 1 0) 1 0
      (5+exitCarry (aligned K 1 0).reverse 0) 8=R++[16])
    (hFive : F.headD 0=5) : False := by
  have hFne : F≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hFive
    omega
  obtain ⟨f,U,hFWord⟩ := List.exists_cons_of_ne_nil hFne
  have hf : f=5 := by simpa only [hFWord,List.headD_cons] using hFive
  subst f
  have hU : bounded U := fun x hx => h.third_bounded x
    (by rw [hFWord]; exact List.mem_cons_of_mem 5 hx)
  let u := exitCarry U.reverse 1
  have hu : u≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  let G := aligned U 0 1
  have hSmall : (5+u)%10=5+u := Nat.mod_eq_of_lt (by omega)
  have hCoeff : (5+1)%10+(5+u)%10=11+u := by
    rw [hSmall]
    simp only [Nat.reduceAdd,Nat.reduceMod]
    omega
  have hGWord : aligned F 1 1=(11+u)::G := by
    rw [hFWord,aligned_cons]
    change ((5+1)%10+(5+u)%10)::G=(11+u)::G
    exact congrArg (fun n : Nat => n::G) hCoeff
  have hG : bounded G := fun x hx => h.image60_bounded x
    (by rw [hGWord]; exact List.mem_cons_of_mem (11+u) hx)
  let j := exitCarry G.reverse 0
  have hj : j≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hGExit : exitCarry (aligned F 1 1).reverse 0=1 := by
    rw [hGWord,List.reverse_cons,exit_append]
    change (11+u+j)/10=1
    omega
  have hm60 : paddedScan (aligned F 1 1) 0 0
      (7+exitCarry (aligned F 1 1).reverse 0) 2=K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using h.residual60
  obtain ⟨k,A,hKWord⟩ := List.exists_cons_of_ne_nil h.final_nonempty
  have hk : k=9+u := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm60
    rw [hGExit,hGWord,padded_scan_cons] at hh
    have hDigit : (11+u)%10=1+u := by omega
    simp only [hKWord,List.headD_cons,Nat.add_zero,Nat.reduceAdd,hDigit] at hh
    omega
  have hA : bounded A := fun x hx => h.final_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let t := exitCarry A.reverse 0
  have ht : t≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hKq : (k+t)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,t] using hKReverse
  let g := (k+1)%10+(k+t)%10
  let I := aligned A ((k+1)/10) 0
  have hIWord : aligned K 1 0=g::I := by
    simp only [hKWord,aligned_cons,g,I,t]
  have hI : bounded I := fun x hx => hKImage x
    (by rw [hIWord]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry I.reverse 0
  have hq : q≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  obtain ⟨z,B,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hB : bounded B := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem z hx)
  let v := exitCarry B.reverse 1
  have hv : v≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hRq : (z+v)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,v] using hRReverse
  have hHead : ((k+1)%10+(k+t)%10+1)%10+5+
      ((k+1)%10+(k+t)%10+q)/10=z := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h62
    rw [hIWord,padded_scan_cons] at hh
    simp only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry] at hh
    change (g+1)%10+(5+(g+q)/10)=z at hh
    simpa only [g,Nat.add_assoc] using hh
  exact low_tail_head_impossible k t q z v (by omega) (by omega)
    ht hq hv hKq hHead hRq

theorem phase53_seventeen_head17_collar
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 1 1 0) :
    ∃ R A B, SeventeenHeadSeventeenData Q C D E F K R A B := by
  have hFrames := phase61_phase64_returning_trace Q h.earlier.returning
  obtain ⟨A65,B67,hLater⟩ := phase64_phase68_forced_twelve Q h.earlier.returning
  have h61Word : Q 61=17::K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.phase61
  let r := exitCarry K.reverse 0
  have hr : r≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => h.final_bounded x (List.mem_reverse.mp hx))
  let J := aligned K 1 0
  have h62WordRaw : Q 62=(14+r)::J := by
    have hh := hFrames.full61
    rw [h61Word,aligned_cons] at hh
    have hMod : (17+r)%10=7+r := by omega
    have hCoeff : 17%10+(17+r)%10=14+r := by
      rw [hMod]
      simp only [Nat.reduceMod]
      omega
    simpa only [Nat.add_zero,Nat.reduceDiv,hCoeff,J,r] using hh
  have hJ : bounded J := fun x hx => hFrames.bounded62 x
    (by rw [h62WordRaw]; exact List.mem_cons_of_mem (14+r) hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h62Reverse : exitCarry (Q 62).reverse 0=1 := by
    rw [h62WordRaw,List.reverse_cons,exit_append]
    change (14+r+j)/10=1
    omega
  have h63ne : Q 63≠[] := by
    intro hn
    have hh := hFrames.reverse63
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨z,R,h63WordRaw⟩ := List.exists_cons_of_ne_nil h63ne
  have hR : bounded R := fun x hx => hFrames.bounded63 x
    (by rw [h63WordRaw]; exact List.mem_cons_of_mem z hx)
  let v := exitCarry R.reverse 1
  have hv : v≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hz : z=7+r := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hFrames.full62
    rw [h62Reverse,h62WordRaw,padded_scan_cons] at hh
    have hDigit : (14+r+1)%10=5+r := by omega
    simp only [h63WordRaw,List.cons_append,List.headD_cons,Nat.reduceAdd,
      hDigit] at hh
    omega
  have hzQuot : (z+1)/10=0 := by omega
  have hCoeff : (z+1)%10+(z+v)%10=15+2*r+v := by
    rw [Nat.mod_eq_of_lt (show z+1<10 by omega),
      Nat.mod_eq_of_lt (show z+v<10 by omega)]
    omega
  let I := aligned R 0 1
  have h64WordRaw : Q 64=(15+2*r+v)::I := by
    have hh := hFrames.full63
    rw [h63WordRaw,aligned_cons] at hh
    simpa only [hCoeff,hzQuot,I,v] using hh
  have hI : bounded I := fun x hx => hFrames.bounded64 x
    (by rw [h64WordRaw]; exact List.mem_cons_of_mem (15+2*r+v) hx)
  let w := exitCarry I.reverse 1
  have hw : w≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have h64Reverse : exitCarry (Q 64).reverse 1=1 := by
    rw [h64WordRaw,List.reverse_cons,exit_append]
    change (15+2*r+v+w)/10=1
    omega
  have hPorts : r=1 ∧ v=1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hFrames.full64
    rw [h64Reverse,h64WordRaw,padded_scan_cons] at hh
    have hDigit : (15+2*r+v)%10=5+2*r+v := by omega
    simp only [hLater.word65,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceAdd,hDigit] at hh
    omega
  have hKReverse : exitCarry K.reverse 0=1 := hPorts.1
  have hRReverse : exitCarry R.reverse 1=1 := hPorts.2
  have word62 : Q 62=15::J := by
    simpa only [hPorts.1,Nat.reduceAdd] using h62WordRaw
  have word63 : Q 63=8::R := by
    have hz8 : z=8 := by omega
    simpa only [hz8] using h63WordRaw
  have word64 : Q 64=18::I := by
    simpa only [hPorts.1,hPorts.2,Nat.reduceMul,Nat.reduceAdd] using h64WordRaw
  have hKForward : exitCarry K 1=0 := by
    simpa only [h61Word,exitCarry,Nat.add_zero,Nat.reduceDiv] using hFrames.forward61
  have hRForward : exitCarry R 0=1 := by
    simpa only [word63,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hFrames.forward63
  have hRne : R≠[] := by
    intro hn
    have hh := hRForward
    simp only [hn,exitCarry] at hh
    omega
  have hResidual62 : paddedScan J 1 0 (5+j) 8=R++[16] := by
    have hh := hFrames.full62
    rw [h62Reverse,word62,padded_scan_cons,word63] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 1 0 ((15+j)%10) 8=R++[16] at ht
    have hDigit : (15+j)%10=5+j := by omega
    simpa only [hDigit] using ht
  have hResidual64 : paddedScan I 1 1 (8+w) 4=A65++[10] := by
    have hh := hFrames.full64
    rw [h64Reverse,word64,padded_scan_cons,hLater.word65] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan I 1 1 ((18+w)%10) 4=A65++[10] at ht
    have hDigit : (18+w)%10=8+w := by omega
    simpa only [hDigit] using ht
  have hRState : Terminal16State (R++[16,16]) 6 := by
    have hh := padded_terminal16_state J (R++[16]) 1 0 (5+j) 8 6
      hJ (by decide) (by decide) (by decide) (by change 5+j+1=6+j; omega)
      hResidual62.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hRLength : R.length=K.length := by
    have hh := congrArg List.length hResidual62
    simp only [padded_scan_length,J,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hALength : A65.length=R.length := by
    have hh := congrArg List.length hResidual64
    simp only [padded_scan_length,I,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hFReverse : exitCarry F.reverse 1=0 := h.third_port.symm
  have hFne : F≠[] := by
    intro hn
    have hh := hFReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨f,X,hFWord⟩ := List.exists_cons_of_ne_nil hFne
  have hX : bounded X := fun x hx => h.third_bounded x
    (by rw [hFWord]; exact List.mem_cons_of_mem f hx)
  have hf9 : f≤9 := by
    have hh := hFReverse
    simp only [hFWord,List.reverse_cons,exit_append,exitCarry] at hh
    omega
  have hEne : E≠[] := by
    intro hn
    have hh := congrArg List.length h.residual58
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hn,
      List.length_nil,List.length_append,List.length_cons] at hh
    have hLength : F.length=0 := by omega
    exact hFne (List.eq_nil_of_length_eq_zero hLength)
  obtain ⟨e,Y,hEWord⟩ := List.exists_cons_of_ne_nil hEne
  let gE := (e+1)%10+(e+exitCarry Y.reverse 1)%10
  let IE := aligned Y ((e+1)/10) 1
  have hEImage : aligned E 1 1=gE::IE := by
    simp only [hEWord,aligned_cons,gE,IE]
  have hf5 : 5≤f := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual58
    rw [hEImage,padded_scan_cons] at hh
    simp only [hFWord,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] at hh
    omega
  have hfNotFive : f≠5 := by
    intro hf
    have hFive : F.headD 0=5 := by
      simpa only [hFWord,List.headD_cons] using hf
    exact phase60_head_five_impossible Q C D E F K R h
      hR hRne hJ hKReverse hRReverse hResidual62 hFive
  have hFLower : 6≤F.headD 0 := by
    simp only [hFWord,List.headD_cons]
    omega
  have hFUpper : F.headD 0≤9 := by
    simpa only [hFWord,List.headD_cons] using hf9
  refine ⟨R,A65,B67,?_⟩
  exact
    { earlier := h
      frames61_64 := hFrames
      later65_69 := hLater
      word62 := word62
      word63 := word63
      word64 := word64
      canonical63 := by simp only [word63,List.tail_cons]
      bounded63_tail := hR
      bounded61_image := hJ
      bounded63_image := hI
      nonempty63_tail := hRne
      reverse61_tail := hKReverse
      forward61_tail := hKForward
      reverse63_tail := hRReverse
      forward63_tail := hRForward
      state63_tail := hRState
      residual62 := hResidual62
      residual64 := hResidual64
      length63_tail := hRLength
      length65_tail := hALength
      source59_head_lower := hFLower
      source59_head_upper := hFUpper }

#print axioms phase53_seventeen_head17_collar
end PhaseFiftyThreeSeventeenHeadSeventeenCollar
end UniformCapLeftTailDynamics
