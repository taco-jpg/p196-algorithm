import P196.UniformCapLeftTailDynamics.RootEightB581DSourceNinePhaseThirtyFiveTenCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyHighSecondCut
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut

/-! Complete phase30--36 prefix refinement for the literal phase29 tail 8,0.
The arbitrary source suffix, full earlier record and terminal borders remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open B581DSourceNinePhaseThirtyFiveTenCut B581DPhaseThirtyHighSecondCut
open B581DPhaseThirtyTwoThirtySixHeadCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseTwentyNineEightZeroPrefix

private theorem reverse_cons_exit (a h : Nat) (A : List Nat) :
    exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

private theorem small_decimal (u : Nat) (hu : u≤1) :
    u/10=0 ∧ u%10=u ∧ (u+1)/10=0 ∧ (u+1)%10=u+1 ∧ (u+1)+6=7+u := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem two_bit_decimal (u v : Nat) (hu : u≤1) (hv : v≤1) :
    (u+v)/10=0 ∧ (u+v)%10=u+v := by
  constructor <;> omega

private theorem phase32_prefix_decimal (u b q : Nat)
    (hu : u≤1) (hb : b≤1) (hq : q≤1) :
    (7+u+b)/10=0 ∧ (7+u+b)%10=7+u+b ∧
      (7+u+1)/10=0 ∧ (7+u+1)%10=8+u ∧
      (8+u)+(7+u+b)=15+2*u+b ∧ (15+2*u+b+q)/10=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem phase34_prefix_decimal (s q : Nat) (hs : s≤1) (hq : q≤1) :
    (11+s)/10=1 ∧ (11+s)%10=1+s ∧ 2+(1+s)=3+s ∧
      (3+s+q)/10=0 ∧ (3+s+q)%10=3+s+q ∧
      (3+s)/10=0 ∧ (3+s)%10=3+s ∧ (3+s)+1=4+s ∧ 4+s≠10 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem phase36_prefix_decimal (s k q : Nat)
    (hs : s≤1) (hk : k≤1) (hq : q≤1) :
    (4+s+k)/10=0 ∧ (17+q)/10=1 ∧ (17+q)%10=7+q := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem append_singleton_cons_cut
    (L F : List Nat) (a terminal : Nat) (hne : a≠terminal)
    (h : L++[terminal]=a::F) :
    ∃ A, L=a::A ∧ F=A++[terminal] := by
  cases L with
  | nil =>
      have hh : terminal=a := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) h
      exact False.elim (hne hh.symm)
  | cons x A =>
      have hx : x=a := by
        simpa only [List.cons_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) h
      have hTail : A++[terminal]=F := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
      exact ⟨A,by rw [hx],hTail.symm⟩

structure EightZeroPrefixData (C W V P Z : List Nat) : Prop where
  earlier : DPhaseThirtySixHeadData W V P Z
  source_word : C=8::0::C.drop 2
  source_bounded : bounded C
  image30_bounded : bounded (aligned (4::9::C) 0 1)
  phase30_map : paddedScan (aligned (4::9::C) 0 1) 1 0
    (2+exitCarry (aligned (4::9::C) 0 1).reverse 0) 2=W
  refined :
    ∃ u s B J K L,
      u=exitCarry (C.drop 2).reverse 1 ∧ u≤1 ∧
      s=exitCarry J.reverse 1 ∧ s≤1 ∧
      B=W.drop 4 ∧ J=V.drop 3 ∧ K=P.drop 3 ∧ L=Z.drop 2 ∧
      bounded B ∧ bounded J ∧ bounded K ∧ bounded L ∧
      W=11::17::16::(7+u)::B ∧ V=7::10::11::J ∧
      P=12::8::(4+s)::K ∧ Z=11::13::L ∧
      exitCarry V.tail.reverse 1=1 ∧ exitCarry P.tail.reverse 1=0 ∧
      paddedScan (aligned (C.drop 2) 0 1) 0 0
        (u+exitCarry (aligned (C.drop 2) 0 1).reverse 0) 2=B ∧
      paddedScan ((15+2*u+exitCarry B.reverse 0)::aligned B 0 0)
        1 0 4 8=J++[16] ∧
      paddedScan (aligned J 1 1) 0 1
        (3+s+exitCarry (aligned J 1 1).reverse 1) 4=K++[10] ∧
      paddedScan (aligned ((4+s)::K) 0 1) 1 0
        (7+exitCarry (aligned ((4+s)::K) 0 1).reverse 0) 2=L++[4]

theorem phase29_eight_zero_phase30_phase36_complete_prefix
    (C W V P Z : List Nat)
    (hC : bounded C) (hCWord : C=8::0::C.drop 2)
    (hImage30 : bounded (aligned (4::9::C) 0 1))
    (hMap30 : paddedScan (aligned (4::9::C) 0 1) 1 0
      (2+exitCarry (aligned (4::9::C) 0 1).reverse 0) 2=W)
    (hData : DPhaseThirtySixHeadData W V P Z) :
    EightZeroPrefixData C W V P Z := by
  obtain ⟨D,hCForm⟩ : ∃ D : List Nat, C=8::0::D := ⟨C.drop 2,hCWord⟩
  have hDCanonical : D=C.drop 2 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      (congrArg (fun X : List Nat => X.drop 2) hCForm).symm
  have hD : bounded D := fun x hx => hC x
    (by rw [hCForm]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem 0 hx))
  let u := exitCarry D.reverse 1
  have hu : u≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  obtain ⟨huDiv,huMod,huOneDiv,huOneMod,huHead⟩ := small_decimal u hu
  have hZeroReverse : exitCarry (0::D).reverse 1=0 := by
    simpa only [reverse_cons_exit,Nat.zero_add,u] using huDiv
  have hCReverse : exitCarry C.reverse 1=0 := by
    rw [hCForm,reverse_cons_exit,hZeroReverse]
  have hNineReverse : exitCarry (9::C).reverse 1=0 := by
    rw [reverse_cons_exit,hCReverse]
  obtain ⟨hImageFour,hImageNine,hImageFourReverse,hWFirst,hMapNine⟩ :=
    phase30_four_zero_tail_complete (9::C) W hNineReverse hImage30 hMap30
  obtain ⟨c,q,F,hc,hq,hcq,hqBit,hF,hFBound,hWSecond,hWLo,hWHi,hMapC⟩ :=
    phase30_eight_tail_complete C W.tail 1
      (by simpa only [Nat.reduceAdd] using hNineReverse)
      (by simpa only [Nat.reduceAdd] using hImageNine)
      (by simpa only [Nat.reduceAdd] using hMapNine)
  have hcZero : c=0 := by omega
  let G := aligned D 0 1
  have hZeroImage : aligned (0::D) 0 1=u::G := by
    simp only [aligned_cons,Nat.zero_add,Nat.reduceMod,Nat.reduceDiv,huMod,u,G]
  have hCImage : aligned C 0 1=16::u::G := by
    rw [hCForm,aligned_cons]
    simpa only [hZeroReverse,hZeroImage,Nat.add_zero,
      Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
  have hFForm : F=16::u::G := hF.trans hCImage
  have hG : bounded G := fun x hx => hFBound x
    (by rw [hFForm]; exact List.mem_cons_of_mem 16 (List.mem_cons_of_mem u hx))
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  obtain ⟨huvDiv,huvMod⟩ := two_bit_decimal u v hu hv
  have hUImageReverse : exitCarry (u::G).reverse 0=0 := by
    simpa only [reverse_cons_exit,v] using huvDiv
  have hFReverse : exitCarry F.reverse 0=1 := by
    rw [hFForm,reverse_cons_exit,hUImageReverse]
  have hqOne : q=1 := hq.trans hFReverse
  have hWTail : W.tail=17::W.tail.tail := by
    simpa only [hcZero,Nat.reduceMul,Nat.reduceAdd] using hWSecond
  have hCFull : paddedScan (16::u::G) 1 0 9 2=W.tail.tail := by
    have hh := hMapC
    rw [hcZero,hqOne,hFForm] at hh
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hh
  have hCTwo : W.tail.tail=16::(7+u)::paddedScan G 0 0 (u+v) 2 := by
    have hh := hCFull
    rw [padded_scan_cons,hUImageReverse] at hh
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
    rw [padded_scan_cons] at hh
    change 16::((u+1)%10+6)::paddedScan G ((u+1)/10) 0 ((u+v)%10) 2=
      W.tail.tail at hh
    simpa only [huOneMod,huOneDiv,huvMod,huHead] using hh.symm
  let B := paddedScan G 0 0 (u+v) 2
  have hWTailFull : W.tail=17::16::(7+u)::B :=
    hWTail.trans (congrArg (fun X : List Nat => 17::X) hCTwo)
  have hWFull : W=11::17::16::(7+u)::B :=
    hWFirst.trans (congrArg (fun X : List Nat => 11::X) hWTailFull)
  have hB : bounded B := fun x hx => hData.tail31_bounded x
    (by rw [hWTailFull]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem 16 (List.mem_cons_of_mem (7+u) hx)))
  have hBCanonical : B=W.drop 4 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      (congrArg (fun X : List Nat => X.drop 4) hWFull).symm

  let b := exitCarry B.reverse 0
  have hb : b≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  obtain ⟨hLastDiv,hLastMod,hLowDiv,hLowMod,hLastSum,hUnused32⟩ :=
    phase32_prefix_decimal u b 0 hu hb (by decide)
  let g := 15+2*u+b
  let G32 := aligned B 0 0
  have hLastReverse : exitCarry ((7+u)::B).reverse 0=0 := by
    simpa only [reverse_cons_exit,b] using hLastDiv
  have hMiddleReverse : exitCarry (16::(7+u)::B).reverse 0=1 := by
    rw [reverse_cons_exit,hLastReverse]
  have hLastImage : aligned ((7+u)::B) 1 0=g::G32 := by
    simp only [aligned_cons,hLowDiv,hLowMod,hLastMod,hLastSum,b,g,G32]
  have hImage32Form : aligned W.tail 1 0=16::13::g::G32 := by
    rw [hWTailFull,aligned_cons]
    simp only [hMiddleReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [aligned_cons]
    simp only [hLastReverse,hLastImage,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG32 : bounded G32 := fun x hx => hData.image32_tail_bounded x
    (by rw [hImage32Form]; exact List.mem_cons_of_mem 16 (List.mem_cons_of_mem 13 (List.mem_cons_of_mem g hx)))
  let q32 := exitCarry G32.reverse 0
  have hq32 : q32≤1 := exit_bound G32.reverse 0 (by decide)
    (fun x hx => hG32 x (List.mem_reverse.mp hx))
  have hg32 : (g+q32)/10=1 :=
    (phase32_prefix_decimal u b q32 hu hb hq32).2.2.2.2.2
  have hLastImageReverse : exitCarry (g::G32).reverse 0=1 := by
    simpa only [reverse_cons_exit,q32] using hg32
  have hMiddleImageReverse : exitCarry (13::g::G32).reverse 0=1 := by
    rw [reverse_cons_exit,hLastImageReverse]
  have hImage32Reverse : exitCarry (aligned W.tail 1 0).reverse 0=1 := by
    rw [hImage32Form,reverse_cons_exit,hMiddleImageReverse]
  let Q32 := paddedScan (g::G32) 1 0 4 8
  have hCut32 : V.tail++[16]=10::11::Q32 := by
    have hh := hData.phase32_tail_map
    rw [hImage32Reverse,hImage32Form,padded_scan_cons,hMiddleImageReverse] at hh
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
    rw [padded_scan_cons,hLastImageReverse] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Q32] using hh.symm
  obtain ⟨V1,hV1,hV1Map⟩ := append_singleton_cons_cut V.tail (11::Q32) 10 16
    (by decide) hCut32
  obtain ⟨J,hJWord,hMap32⟩ := append_singleton_cons_cut V1 Q32 11 16
    (by decide) hV1Map.symm
  have hVTail : V.tail=10::11::J :=
    hV1.trans (congrArg (fun X : List Nat => 10::X) hJWord)
  have hVFull : V=7::10::11::J :=
    hData.word33.trans (congrArg (fun X : List Nat => 7::X) hVTail)
  have hJ : bounded J := fun x hx => hData.tail33_bounded x
    (by rw [hVTail]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 11 hx))
  have hJCanonical : J=V.drop 3 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      (congrArg (fun X : List Nat => X.drop 3) hVFull).symm

  let s := exitCarry J.reverse 1
  have hs : s≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  obtain ⟨hElevenDiv,hElevenMod,hImageSum,hUnused34a,hUnused34b,
    hSmallImageDiv,hSmallImageMod,hTargetSum,hFourNe⟩ :=
    phase34_prefix_decimal s 0 hs (by decide)
  have hElevenReverse : exitCarry (11::J).reverse 1=1 := by
    simpa only [reverse_cons_exit,s] using hElevenDiv
  have hVTailReverse : exitCarry V.tail.reverse 1=1 := by
    rw [hVTail,reverse_cons_exit,hElevenReverse]
  let G34 := aligned J 1 1
  have hElevenImage : aligned (11::J) 1 1=(3+s)::G34 := by
    simp only [aligned_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      hElevenMod,hImageSum,s,G34]
  have hImage34Form : aligned V.tail 0 1=1::(3+s)::G34 := by
    rw [hVTail,aligned_cons]
    simpa only [hElevenReverse,hElevenImage,Nat.add_zero,
      Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
  have hG34 : bounded G34 := fun x hx => hData.image34_tail_bounded x
    (by rw [hImage34Form]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem (3+s) hx))
  let q34 := exitCarry G34.reverse 1
  have hq34 : q34≤1 := exit_bound G34.reverse 1 (by decide)
    (fun x hx => hG34 x (List.mem_reverse.mp hx))
  have hDecimal34 := phase34_prefix_decimal s q34 hs hq34
  have hSecondImageReverse : exitCarry ((3+s)::G34).reverse 1=0 := by
    simpa only [reverse_cons_exit,q34] using hDecimal34.2.2.2.1
  have hImage34Reverse : exitCarry (aligned V.tail 0 1).reverse 1=0 := by
    rw [hImage34Form,reverse_cons_exit,hSecondImageReverse]
  let Q34 := paddedScan G34 0 1 (3+s+q34) 4
  have hCut34 : P.tail++[10]=8::(4+s)::Q34 := by
    have hh := hData.phase34_tail_map
    rw [hVTailReverse,hImage34Reverse,hImage34Form,padded_scan_cons,
      hSecondImageReverse] at hh
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
    rw [padded_scan_cons] at hh
    change 8::((3+s)%10+1)::paddedScan G34 ((3+s)/10) 1 ((3+s+q34)%10) 4=
      P.tail++[10] at hh
    simpa only [hSmallImageMod,hSmallImageDiv,hTargetSum,hDecimal34.2.2.2.2.1,Q34]
      using hh.symm
  obtain ⟨P1,hP1,hP1Map⟩ := append_singleton_cons_cut P.tail ((4+s)::Q34) 8 10
    (by decide) hCut34
  obtain ⟨K,hKWord,hMap34⟩ := append_singleton_cons_cut P1 Q34 (4+s) 10 hFourNe hP1Map.symm
  have hPTail : P.tail=8::(4+s)::K :=
    hP1.trans (congrArg (fun X : List Nat => 8::X) hKWord)
  have hPFull : P=12::8::(4+s)::K := by
    simpa only [hVTailReverse,Nat.reduceAdd,hPTail] using hData.word35
  have hK : bounded K := fun x hx => hData.tail35_bounded x
    (by rw [hPTail]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem (4+s) hx))
  have hKCanonical : K=P.drop 3 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      (congrArg (fun X : List Nat => X.drop 3) hPFull).symm

  let k := exitCarry K.reverse 1
  have hk : k≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hFourDiv : (4+s+k)/10=0 :=
    (phase36_prefix_decimal s k 0 hs hk (by decide)).1
  have hFourReverse : exitCarry ((4+s)::K).reverse 1=0 := by
    simpa only [reverse_cons_exit,k] using hFourDiv
  have hPTailReverse : exitCarry P.tail.reverse 1=0 := by
    rw [hPTail,reverse_cons_exit,hFourReverse]
  let G36 := aligned ((4+s)::K) 0 1
  have hImage36Form : aligned P.tail 1 1=17::G36 := by
    rw [hPTail,aligned_cons]
    simpa only [hFourReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G36]
  have hG36 : bounded G36 := fun x hx => hData.image36_tail_bounded x
    (by rw [hImage36Form]; exact List.mem_cons_of_mem 17 hx)
  let q36 := exitCarry G36.reverse 0
  have hq36 : q36≤1 := exit_bound G36.reverse 0 (by decide)
    (fun x hx => hG36 x (List.mem_reverse.mp hx))
  have hDecimal36 := phase36_prefix_decimal s k q36 hs hk hq36
  have hImage36Reverse : exitCarry (aligned P.tail 1 1).reverse 0=1 := by
    simpa only [hImage36Form,reverse_cons_exit,q36] using hDecimal36.2.1
  let Q36 := paddedScan G36 1 0 (7+q36) 2
  have hCut36 : Z.tail++[4]=13::Q36 := by
    have hh := hData.phase36_tail_map
    rw [hVTailReverse,hPTailReverse,hImage36Reverse,hImage36Form,padded_scan_cons] at hh
    change (17%10+6)::paddedScan G36 (17/10) 0 ((17+q36)%10) 2=Z.tail++[4] at hh
    simpa only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,hDecimal36.2.2,Q36] using hh.symm
  obtain ⟨L,hLTail,hMap36⟩ := append_singleton_cons_cut Z.tail Q36 13 4 (by decide) hCut36
  have hZFull : Z=11::13::L := by
    simpa only [hVTailReverse,hPTailReverse,Nat.reduceMul,Nat.reduceAdd,hLTail] using hData.word37
  have hL : bounded L := fun x hx => hData.tail37_bounded x
    (by rw [hLTail]; exact List.mem_cons_of_mem 13 hx)
  have hLCanonical : L=Z.drop 2 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      (congrArg (fun X : List Nat => X.drop 2) hZFull).symm
  refine
    { earlier := hData
      source_word := hCWord
      source_bounded := hC
      image30_bounded := hImage30
      phase30_map := hMap30
      refined := ⟨u,s,B,J,K,L,?_,hu,rfl,hs,hBCanonical,hJCanonical,
        hKCanonical,hLCanonical,hB,hJ,hK,hL,hWFull,hVFull,hPFull,hZFull,
        hVTailReverse,hPTailReverse,?_,?_,?_,?_⟩ }
  · exact congrArg (fun X : List Nat => exitCarry X.reverse 1) hDCanonical
  · exact (congrArg (fun X : List Nat =>
      paddedScan (aligned X 0 1) 0 0
        (u+exitCarry (aligned X 0 1).reverse 0) 2) hDCanonical).symm
  · exact hMap32
  · exact hMap34
  · exact hMap36

end B581DPhaseTwentyNineEightZeroPrefix
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseTwentyNineEightZeroPrefix.phase29_eight_zero_phase30_phase36_complete_prefix
