import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The original U9 C=0,4,9,D arm keeps its SAME phase4 D->Z and
phase6 Z->F maps. Both reflected ports and both literal suffixes stay
independent. This is a complete first-cell restriction, not an exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSixZeroNineFourResidual

structure ZeroNineFourResidualData (D Z F : List Nat) : Prop where
  original_source_state : Terminal16State D 6
  original_source_map : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 1
  original_source_image : exitCarry (aligned D 0 1).reverse 1=0
  original_source_exact : paddedScan (aligned D 0 1) 0 1 9 4=Z++[10]
  original_middle_state : Terminal16State (Z++[10,13]) 9
  original_middle_map : AlignedPaddedState Z F 1 1 0 9 2 1
  original_middle_exact : paddedScan (aligned Z 1 1) 1 0
    (8+exitCarry (aligned Z 1 1).reverse 0) 2=F
  original_target_heads : F.headD 0=10 ∨ F.headD 0=15
  coupled : ∃ (H W L : List Nat) (x z f s r k : Nat),
    D=x::H ∧ Z=z::W ∧ F=f::L ∧ L≠[] ∧
    ((f=10 ∧ z=10 ∧ x=10 ∧ s=1 ∧ r=0 ∧ k=0) ∨
      (f=10 ∧ z=14 ∧ x=12 ∧ s=1 ∧ r=1 ∧ k=1) ∨
      (f=15 ∧ z=12 ∧ x=11 ∧ s=1 ∧ r=1 ∧ k=0)) ∧
    Terminal16State H (x-6) ∧
    AlignedPaddedState H (W++[10]) 1 1 1 (z-9) 4 s ∧
    paddedScan (aligned H 1 1) 0 1
      (z-9+exitCarry (aligned H 1 1).reverse 1) 4=W++[10] ∧
    Terminal16State (W++[10,13]) (z-9) ∧
    AlignedPaddedState W L 1 1 0 (f-9) 2 r ∧
    paddedScan (aligned W 1 1) k 0
      (f-9-k+exitCarry (aligned W 1 1).reverse 0) 2=L

theorem phase6_zero_nine_ten_fifteen_first_cut
    (Z L : List Nat) (d : Nat) (hd : d=1 ∨ d=6) (hLNe : L≠[])
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hZData : AlignedPaddedState Z ((9+d)::L) 1 1 0 9 2 1)
    (hZMap : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=(9+d)::L) :
    ∃ z W s k, Z=z::W ∧
      ((d=1 ∧ z=10 ∧ s=0 ∧ k=0) ∨
        (d=1 ∧ z=14 ∧ s=1 ∧ k=1) ∨
        (d=6 ∧ z=12 ∧ s=1 ∧ k=0) ∨
        (d=6 ∧ z=17 ∧ s=0 ∧ k=1)) ∧
      Terminal16State (W++[10,13]) (z-9) ∧
      AlignedPaddedState W L 1 1 0 d 2 s ∧
      paddedScan (aligned W 1 1) k 0
        (d-k+exitCarry (aligned W 1 1).reverse 0) 2=L := by
  obtain ⟨z,W,s,k,hZWord,hz,hs,hk,hCell,hWData⟩ :=
    aligned_padded_normal_step Z L 1 1 0 9 2 1 d hZData hLNe
      (by rcases hd with h|h <;> omega)
      (by rcases hd with h|h <;> omega)
  have hCases :
      (d=1 ∧ z=10 ∧ s=0 ∧ k=0) ∨
      (d=1 ∧ z=14 ∧ s=1 ∧ k=1) ∨
      (d=6 ∧ z=12 ∧ s=1 ∧ k=0) ∨
      (d=6 ∧ z=17 ∧ s=0 ∧ k=1) := by
    rcases hd with h|h <;> omega
  have hLower : 9≤z := by rcases hCases with h|h|h|h <;> omega
  have hUpper : z≤18 := by rcases hCases with h|h|h|h <;> omega
  have hDiv : (z+1)/10=1 := by rcases hCases with h|h|h|h <;> omega
  have hWState : Terminal16State (W++[10,13]) (z-9) :=
    terminal16_normal_step (W++[10,13]) 9 z
      (by simpa only [hZWord,List.cons_append] using hZState)
      hLower (by omega)
  let g := (z+1)%10+(z+s)%10
  have hGDef : g=(z+1)%10+(z+s)%10 := rfl
  have hForm : aligned Z 1 1=g::aligned W 1 1 := by
    simp only [hZWord,aligned_cons,hWData.source_reverse,hDiv,g]
  let u := exitCarry (aligned W 1 1).reverse 0
  have hu : u≤1 := exit_bound (aligned W 1 1).reverse 0 (by decide)
    (fun a ha => hWData.image_bounded a (List.mem_reverse.mp ha))
  have hForward : (g+1)/10=k := by
    rcases hCases with h|h|h|h <;> omega
  have hPad : (g+u)%10=d-k+u := by
    rcases hCases with h|h|h|h <;> omega
  have hWMap : paddedScan (aligned W 1 1) k 0
      (d-k+exitCarry (aligned W 1 1).reverse 0) 2=L := by
    have hh := congrArg List.tail hZMap
    simpa only [hForm,padded_scan_cons,List.tail_cons,hForward,hPad,u] using hh
  exact ⟨z,W,s,k,hZWord,hCases,hWState,hWData,hWMap⟩

theorem phase4_terminal_six_image_zero_middle_cut
    (D W : List Nat) (z : Nat)
    (hz : z=10 ∨ z=12 ∨ z=14 ∨ z=17)
    (hDState : Terminal16State D 6)
    (hDData : AlignedPaddedState D (z::(W++[10])) 0 1 1 9 4 1)
    (hDImage : exitCarry (aligned D 0 1).reverse 1=0)
    (hDMap : paddedScan (aligned D 0 1) 0 1 9 4=z::(W++[10])) :
    ∃ x H s, D=x::H ∧
      ((z=10 ∧ x=10 ∧ s=1) ∨
        (z=12 ∧ x=11 ∧ s=1) ∨
        (z=14 ∧ x=12 ∧ s=1) ∨
        (z=17 ∧ x=14 ∧ s=0)) ∧
      Terminal16State H (x-6) ∧
      AlignedPaddedState H (W++[10]) 1 1 1 (z-9) 4 s ∧
      paddedScan (aligned H 1 1) 0 1
        (z-9+exitCarry (aligned H 1 1).reverse 1) 4=W++[10] := by
  have hzBounds : 10≤z ∧ z≤17 := by rcases hz with h|h|h|h <;> omega
  have hSum : 9+(z-9)=z := by omega
  have hTargetNe : W++[10]≠[] := by
    intro hn
    have hNil := (List.append_eq_nil_iff.mp hn).2
    cases hNil
  obtain ⟨x,H,s,k,hDWord,hx,hs,hk,hCell,hHData⟩ :=
    aligned_padded_normal_step D (W++[10]) 0 1 1 9 4 1 (z-9)
      (by simpa only [hSum] using hDData) hTargetNe (by omega) (by omega)
  have hxBounds : 10≤x ∧ x≤18 := by omega
  have hDiv : x/10=1 := by omega
  let g := x%10+(x+s)%10
  have hGDef : g=x%10+(x+s)%10 := rfl
  have hForm : aligned D 0 1=g::aligned H 1 1 := by
    simp only [hDWord,aligned_cons,Nat.add_zero,hHData.source_reverse,hDiv,g]
  let u := exitCarry (aligned H 1 1).reverse 1
  have hu : u≤1 := exit_bound (aligned H 1 1).reverse 1 (by decide)
    (fun a ha => hHData.image_bounded a (List.mem_reverse.mp ha))
  have hImageCell : (g+u)/10=0 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hDImage
  have hValues :
      (z=10 ∧ x=10 ∧ s=1 ∧ k=0) ∨
      (z=12 ∧ x=11 ∧ s=1 ∧ k=0) ∨
      (z=14 ∧ x=12 ∧ s=1 ∧ k=0) ∨
      (z=17 ∧ x=14 ∧ s=0 ∧ k=0) := by
    rcases hz with h|h|h|h <;> omega
  have hCases :
      (z=10 ∧ x=10 ∧ s=1) ∨
      (z=12 ∧ x=11 ∧ s=1) ∨
      (z=14 ∧ x=12 ∧ s=1) ∨
      (z=17 ∧ x=14 ∧ s=0) := by
    rcases hValues with h|h|h|h <;> omega
  have hxUpper : x≤15 := by rcases hValues with h|h|h|h <;> omega
  have hHState : Terminal16State H (x-6) :=
    terminal16_normal_step H 6 x
      (by simpa only [hDWord] using hDState) (by omega) (by omega)
  have hGValue : g=z-9 := by rcases hValues with h|h|h|h <;> omega
  have hForward : g/10=0 := by omega
  have hPad : (g+u)%10=z-9+u := by omega
  have hHMap : paddedScan (aligned H 1 1) 0 1
      (z-9+exitCarry (aligned H 1 1).reverse 1) 4=W++[10] := by
    have hh := congrArg List.tail hDMap
    simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.add_zero,
      hForward,hPad,u] using hh
  exact ⟨x,H,s,hDWord,hCases,hHState,hHData,hHMap⟩

theorem phase4_terminal_eight_source_target_zero_impossible
    (H W : List Nat)
    (hHState : Terminal16State H 8)
    (hHData : AlignedPaddedState H (W++[10]) 1 1 1 8 4 0)
    (hHMap : paddedScan (aligned H 1 1) 0 1
      (8+exitCarry (aligned H 1 1).reverse 1) 4=W++[10])
    (hWReverse : exitCarry W.reverse 1=0) : False := by
  cases H with
  | nil =>
    have hBad : (1 : Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hHData.source_reverse
    omega
  | cons a A =>
    cases W with
    | nil =>
      have hBad : (1 : Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hWReverse
      omega
    | cons w B =>
      have hA : bounded A := fun x hx => hHData.source_bounded x
        (List.mem_cons_of_mem a hx)
      let s := exitCarry A.reverse 1
      have hs : s≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hSource : (a+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s]
          using hHData.source_reverse
      have hLower : 8≤a+1 := by
        have hh := (terminal16_head_bounds (a::A) 8 hHState).1
        simpa only [List.cons_append,List.headD_cons] using hh
      let g := (a+1)%10+(a+s)%10
      let G := aligned A ((a+1)/10) 1
      have hGDef : g=(a+1)%10+(a+s)%10 := rfl
      have hForm : aligned (a::A) 1 1=g::G := by
        simp only [aligned_cons,g,G,s]
      have hG : bounded G := fun x hx => hHData.image_bounded x
        (by rw [hForm]; exact List.mem_cons_of_mem g hx)
      let u := exitCarry G.reverse 1
      have hu : u≤1 := exit_bound G.reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
      have hImageReverse :
          exitCarry (aligned (a::A) 1 1).reverse 1=(g+u)/10 := by
        simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      have hHead : g%10+(8+(g+u)/10)=w := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hHMap
        rw [hImageReverse,hForm,padded_scan_cons] at hh
        simpa only [Nat.add_zero,List.cons_append,List.headD_cons] using hh
      have hTarget : (w+exitCarry B.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hWReverse
      omega

theorem phase4_phase6_zero_nine_four_complete_cut
    (D Z F : List Nat)
    (hDState : Terminal16State D 6)
    (hDData : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 1)
    (hDImage : exitCarry (aligned D 0 1).reverse 1=0)
    (hDMap : paddedScan (aligned D 0 1) 0 1 9 4=Z++[10])
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hZData : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZMap : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFHeads : F.headD 0=10 ∨ F.headD 0=15) :
    ZeroNineFourResidualData D Z F := by
  refine {
    original_source_state := hDState
    original_source_map := hDData
    original_source_image := hDImage
    original_source_exact := hDMap
    original_middle_state := hZState
    original_middle_map := hZData
    original_middle_exact := hZMap
    original_target_heads := hFHeads
    coupled := ?_ }
  cases F with
  | nil =>
    change (0 : Nat)=10 ∨ (0 : Nat)=15 at hFHeads
    rcases hFHeads with h|h <;> omega
  | cons f L =>
    have hf : f=10 ∨ f=15 := by
      simpa only [List.headD_cons] using hFHeads
    have hLNe : L≠[] := by
      intro hLNil
      have hLength := congrArg List.length hZMap
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hLength
      simp only [hLNil,List.length_cons,List.length_nil] at hLength
      have hZNil : Z=[] := List.length_eq_zero.mp (by omega)
      have hHead : (11 : Nat)=f := by
        have hh := congrArg (fun A : List Nat => A.headD 0) hZMap
        rw [hZNil] at hh
        change (11 : Nat)=f at hh
        exact hh
      rcases hf with h|h <;> omega
    let d := f-9
    have hd : d=1 ∨ d=6 := by
      change f-9=1 ∨ f-9=6
      rcases hf with h|h <;> omega
    have hSum : 9+d=f := by
      change 9+(f-9)=f
      rcases hf with h|h <;> omega
    obtain ⟨z,W,r,k,hZWord,hZCases,hWState,hWData,hWMap⟩ :=
      phase6_zero_nine_ten_fifteen_first_cut Z L d hd hLNe hZState
        (by simpa only [hSum] using hZData)
        (by simpa only [hSum] using hZMap)
    have hz : z=10 ∨ z=12 ∨ z=14 ∨ z=17 := by
      rcases hZCases with h|h|h|h <;> omega
    obtain ⟨x,H,s,hDWord,hDCases,hHState,hHData,hHMap⟩ :=
      phase4_terminal_six_image_zero_middle_cut D W z hz hDState
        (by simpa only [hZWord,List.cons_append] using hDData)
        hDImage
        (by simpa only [hZWord,List.cons_append] using hDMap)
    have hZNotSeventeen : z≠17 := by
      intro hSeventeen
      have hX : x=14 ∧ s=0 := by
        rcases hDCases with h|h|h|h <;> omega
      have hR : r=0 := by rcases hZCases with h|h|h|h <;> omega
      have hHStateEight : Terminal16State H 8 := by
        simpa only [hX.1,Nat.reduceSub] using hHState
      have hHDataEight : AlignedPaddedState H (W++[10]) 1 1 1 8 4 0 := by
        simpa only [hSeventeen,hX.2,Nat.reduceSub] using hHData
      have hHMapEight : paddedScan (aligned H 1 1) 0 1
          (8+exitCarry (aligned H 1 1).reverse 1) 4=W++[10] := by
        simpa only [hSeventeen,Nat.reduceSub] using hHMap
      have hWZero : exitCarry W.reverse 1=0 :=
        hWData.source_reverse.trans hR
      exact phase4_terminal_eight_source_target_zero_impossible H W
        hHStateEight hHDataEight hHMapEight hWZero
    refine ⟨H,W,L,x,z,f,s,r,k,hDWord,hZWord,rfl,hLNe,?_,
      hHState,hHData,hHMap,hWState,hWData,hWMap⟩
    rcases hZCases with hZ|hZ|hZ|hZ <;>
      rcases hDCases with hD|hD|hD|hD <;> omega

#print axioms phase6_zero_nine_ten_fifteen_first_cut
#print axioms phase4_terminal_six_image_zero_middle_cut
#print axioms phase4_terminal_eight_source_target_zero_impossible
#print axioms phase4_phase6_zero_nine_four_complete_cut
end B581PhaseFourSixZeroNineFourResidual
end UniformCapLeftTailDynamics
