import P196.UniformCapLeftTailDynamics.RootEightB581U9ThreeMapHeadCases

/-! The SAME original U9 D-head7 cut, retaining both exact later scans.
The complete three-map head cover is reused. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9ThreeMapHeadCases
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenCompleteCut

theorem phase4_phase6_phase8_u9_seven_complete_cut
    (D Z F E : List Nat)
    (hDHead : D.headD 0=7)
    (hDState : Terminal16State D 1)
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) :
    ∃ A V K, D=7::8::A ∧ Z=14::13::V ∧ F=10::9::K ∧
      bounded K ∧ exitCarry K.reverse 0=1 ∧
      AlignedPaddedState A (V++[10]) 0 1 1 8 4 1 ∧
      paddedScan (aligned A 0 1) 1 1
        (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] ∧
      AlignedPaddedState V K 1 1 0 8 2 1 ∧
      paddedScan (aligned V 1 1) 0 0
        (8+exitCarry (aligned V 1 1).reverse 0) 2=K := by
  obtain ⟨d,A0,z,V0,f,K0,rD,rZ,rF,hDWord,hZWord,hFWord,hK0Ne,hCases,
      hA0Map,hV0Map,hK0Map⟩ :=
    phase4_phase6_phase8_u9_head_cases D Z F E hDMap hZMap hFMap hEState
  have hd : d=7 := by simpa only [hDWord,List.headD_cons] using hDHead
  have hPorts : d=7 ∧ rD=0 ∧ z=14 ∧ rZ=1 ∧ f=10 ∧ rF=1 := by
    unfold U9ThreeMapHeadCase at hCases
    omega
  rcases hPorts with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hA0State : Terminal16State A0 6 :=
    terminal16_normal_step A0 1 7
      (by simpa only [hDWord] using hDState) (by decide) (by decide)
  have hV0State : Terminal16State (V0++[10,13]) 5 :=
    terminal16_normal_step (V0++[10,13]) 9 14
      (by simpa only [hZWord,List.cons_append] using hZState) (by decide) (by decide)
  have hV0Reverse : exitCarry V0.reverse 1=1 := hV0Map.source_reverse
  have hZForm : aligned Z 1 1=10::aligned V0 1 1 := by
    simp only [hZWord,aligned_cons,hV0Reverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod]
  have hV0ImageBit : exitCarry (aligned V0 1 1).reverse 0≤1 :=
    exit_bound (aligned V0 1 1).reverse 0 (by decide)
      (fun x hx => hV0Map.image_bounded x (List.mem_reverse.mp hx))
  have hZPad : (10+exitCarry (aligned V0 1 1).reverse 0)%10=
      exitCarry (aligned V0 1 1).reverse 0 := by omega
  have hV0Exact : paddedScan (aligned V0 1 1) 1 0
      (exitCarry (aligned V0 1 1).reverse 0) 2=K0 := by
    have hh := congrArg List.tail hZExact
    simpa only [hZForm,padded_scan_cons,hFWord,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,hZPad] using hh
  have hV0Ne : V0≠[] := by
    intro hn
    have hh := hV0Exact
    rw [hn] at hh
    change [3]=K0 at hh
    have hPort := hK0Map.source_reverse
    rw [←hh] at hPort
    change (0 : Nat)=1 at hPort
    omega
  obtain ⟨v,V,hV0Word⟩ : ∃ v V, V0=v::V := by
    cases V0 with
    | nil => exact False.elim (hV0Ne rfl)
    | cons v V => exact ⟨v,V,rfl⟩
  obtain ⟨k,K,hK0Word⟩ : ∃ k K, K0=k::K := by
    cases K0 with
    | nil => exact False.elim (hK0Ne rfl)
    | cons k K => exact ⟨k,K,rfl⟩
  have hV : bounded V := fun x hx => hV0Map.source_bounded x
    (by rw [hV0Word]; exact List.mem_cons_of_mem v hx)
  have hK : bounded K := fun x hx => hK0Map.source_bounded x
    (by rw [hK0Word]; exact List.mem_cons_of_mem k hx)
  let s := exitCarry V.reverse 1
  let c := exitCarry K.reverse 0
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hc : c≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hSource : (v+s)/10=1 := by
    simpa only [hV0Word,List.reverse_cons,exit_append,exitCarry,s] using hV0Reverse
  have hTarget : (k+c)/10=1 := by
    simpa only [hK0Word,List.reverse_cons,exit_append,exitCarry,c]
      using hK0Map.source_reverse
  have hvUpper : v≤15 := by
    have hh := (terminal16_head_bounds (V0++[10,13]) 5 hV0State).2
    simpa only [hV0Word,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let g := (v+1)%10+(v+s)%10
  let G := aligned V ((v+1)/10) 1
  have hForm : aligned V0 1 1=g::G := by
    simp only [hV0Word,aligned_cons,g,G,s]
  have hG : bounded G := fun x hx => hV0Map.image_bounded x
    (by rw [hForm]; exact List.mem_cons_of_mem g hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hImage : exitCarry (aligned V0 1 1).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(g+u)/10=k := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hV0Exact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [hK0Word,List.headD_cons] using hh
  have hForced : v=13 ∧ s=1 ∧ k=9 ∧ c=1 := by
    dsimp only [g] at hHead
    omega
  obtain ⟨hv,hsOne,hk,hcOne⟩ := hForced
  have hV0Thirteen : V0=13::V := by simpa only [hv] using hV0Word
  have hK0Nine : K0=9::K := by simpa only [hk] using hK0Word
  have hVReverse : exitCarry V.reverse 1=1 := hsOne
  have hKReverse : exitCarry K.reverse 0=1 := hcOne
  have hGV : bounded (aligned V 1 1) := by
    simpa only [G,hv,Nat.reduceAdd,Nat.reduceDiv] using hG
  have hGVBit : exitCarry (aligned V 1 1).reverse 0≤1 :=
    exit_bound (aligned V 1 1).reverse 0 (by decide)
      (fun x hx => hGV x (List.mem_reverse.mp hx))
  have hV0Form : aligned V0 1 1=8::aligned V 1 1 := by
    simp only [hV0Thirteen,aligned_cons,hVReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod]
  have hVPad : (8+exitCarry (aligned V 1 1).reverse 0)%10=
      8+exitCarry (aligned V 1 1).reverse 0 := by omega
  have hVExact : paddedScan (aligned V 1 1) 0 0
      (8+exitCarry (aligned V 1 1).reverse 0) 2=K := by
    have hh := congrArg List.tail hV0Exact
    simpa only [hV0Form,padded_scan_cons,hK0Nine,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hVPad] using hh
  have hVFrame : AlignedPaddedState V K 1 1 0 8 2 1 :=
    { source_bounded := hV
      image_bounded := hGV
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hVReverse
      source_reverse_bit := by decide
      scan := ⟨0,8+exitCarry (aligned V 1 1).reverse 0,by decide,by omega,hVExact⟩ }
  obtain ⟨a,A,t,kA,hA0Word,ha,ht,hkA,hCell,hATail⟩ :=
    aligned_padded_normal_step A0 (V++[10]) 0 1 1 5 4 0 8
      (by simpa only [hV0Thirteen,List.cons_append,Nat.reduceSub] using hA0Map)
      (by simp) (by decide) (by decide)
  have hALower : 6≤a+1 := by
    have hh := (terminal16_head_bounds A0 6 hA0State).1
    simpa only [hA0Word,List.cons_append,List.headD_cons] using hh
  have hAForced : a=8 ∧ t=1 := by omega
  obtain ⟨haEight,htOne⟩ := hAForced
  have hA0Eight : A0=8::A := by simpa only [haEight] using hA0Word
  have hAFrame : AlignedPaddedState A (V++[10]) 0 1 1 8 4 1 := by
    simpa only [htOne] using hATail
  have hA0Zero : exitCarry A0.reverse 1=0 := hA0Map.source_reverse
  have hA0Form : aligned A0 0 1=17::aligned A 0 1 := by
    simp only [hA0Eight,aligned_cons,hAFrame.source_reverse,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hDForm : aligned D 0 1=14::17::aligned A 0 1 := by
    rw [hDWord,aligned_cons,hA0Zero]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun W : List Nat => 14::W) hA0Form
  have hABit : exitCarry (aligned A 0 1).reverse 1≤1 :=
    exit_bound (aligned A 0 1).reverse 1 (by decide)
      (fun x hx => hAFrame.image_bounded x (List.mem_reverse.mp hx))
  have hAPad : (17+exitCarry (aligned A 0 1).reverse 1)%10=
      7+exitCarry (aligned A 0 1).reverse 1 := by omega
  have hAExact : paddedScan (aligned A 0 1) 1 1
      (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] := by
    have hh := congrArg (fun W : List Nat => W.drop 2) hDExact
    simpa only [hDForm,padded_scan_cons,hZWord,hV0Thirteen,List.cons_append,
      List.drop_succ_cons,List.drop_zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,hAPad] using hh
  have hDWhole : D=7::8::A :=
    hDWord.trans (congrArg (fun W : List Nat => 7::W) hA0Eight)
  have hZWhole : Z=14::13::V :=
    hZWord.trans (congrArg (fun W : List Nat => 14::W) hV0Thirteen)
  have hFWhole : F=10::9::K :=
    hFWord.trans (congrArg (fun W : List Nat => 10::W) hK0Nine)
  exact ⟨A,V,K,hDWhole,hZWhole,hFWhole,hK,hKReverse,
    hAFrame,hAExact,hVFrame,hVExact⟩

#print axioms phase4_phase6_phase8_u9_seven_complete_cut
end B581U9SevenCompleteCut
end UniformCapLeftTailDynamics
