import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete phase6 residuals for the Q5 prefix [7,12,7].
The source suffix [10,13], target suffix [4], original forward inlet,
source reverse inlet1 and image reflected inlet0 remain literal.
The imported deficit-step supplier is pending, not an accepted foundation.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixSevenTwelveSeven

private theorem first_one_nonempty
    (X Z : List Nat) (l i p : Nat) (hBalance : i+p=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l 1) i 0
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X l 1).reverse 0) 2=
      1::Z) : X≠[] := by
  intro hEmpty
  have hImage : N152CarrySeparation.NeutralRunInverse.aligned X l 1=[] :=
    (congrArg (fun W : List Nat =>
      N152CarrySeparation.NeutralRunInverse.aligned W l 1) hEmpty).trans rfl
  have hHead := congrArg (fun W : List Nat => W.headD 0) hMap
  rw [hImage] at hHead
  change (2+i)+p=1 at hHead
  omega

private theorem first_one_cell_data
    (X Z : List Nat) (l r i p : Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l 1))
    (hBalance : i+p=1) (hReverse : exitCarry X.reverse 1=r)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l 1) i 0
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X l 1).reverse 0) 2=
      1::Z) :
    ∃ x T a M s v, X=x::T ∧ x≤18 ∧ bounded T ∧
      s=exitCarry T.reverse 1 ∧ s≤1 ∧
      a=(x+l)%10+(x+s)%10 ∧
      N152CarrySeparation.NeutralRunInverse.aligned X l 1=a::M ∧
      a≤18 ∧ bounded M ∧
      M=N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) 1 ∧
      v=exitCarry M.reverse 0 ∧ v≤1 ∧ (x+s)/10=r ∧
      (a+i)%10+(p+(a+v)/10)=1 ∧
      paddedScan M ((a+i)/10) 0 ((a+v)%10) 2=Z := by
  have hNonempty := first_one_nonempty X Z l i p hBalance hMap
  obtain ⟨x,T,a,M,s,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm⟩ :=
    aligned_first_cell X
      (N152CarrySeparation.NeutralRunInverse.aligned X l 1) l
      hX hImage rfl hNonempty
  let v := exitCarry M.reverse 0
  have hv : v≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=r := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
      using hReverse
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X l 1).reverse 0=
        (a+v)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,v]
  have hHead : (a+i)%10+(p+(a+v)/10)=1 := by
    have h := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hImageReverse,hForm,padded_scan_cons,List.headD_cons] using h
  have hTail : paddedScan M ((a+i)/10) 0 ((a+v)%10) 2=Z := by
    have h := congrArg List.tail hMap
    simpa only [hForm,padded_scan_cons,List.tail_cons,v] using h
  exact ⟨x,T,a,M,s,v,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm,
    rfl,hv,hSource,hHead,hTail⟩

private theorem low_one_reverse_zero_outer_zero_one_impossible
    (X Z : List Nat)
    (hData : AlignedPaddedState X (1::Z) 1 1 0 1 2 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
      1::Z) : False := by
  obtain ⟨x,T,a,M,s,v,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm,
    hvDef,hv,hSource,hHead,hTail⟩ :=
    first_one_cell_data X Z 1 0 0 1 hData.source_bounded
      hData.image_bounded (by decide) hData.source_reverse hMap
  omega

private theorem state_three_low_zero_image_one_two_six_impossible
    (X R : List Nat) (c : Nat) (hc : c=2 ∨ c=6)
    (hState : Terminal16State (X++[10,13]) 3)
    (hData : AlignedPaddedState X (c::(R++[4])) 0 1 0 0 2 1)
    (hImageOne : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0=1) :
    False := by
  have hR : R++[4]≠[] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hcLower : 1≤c := by omega
  have hcUpper : c≤8 := by omega
  obtain ⟨x,T,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
    aligned_padded_normal_step X (R++[4]) 0 1 0 0 2 1 c
      hData hR hcLower hcUpper
  have hHead := (terminal16_head_bounds (X++[10,13]) 3 hState).2
  have hxUpper : x≤13 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hHead
  have hLow : x/10=1 := by omega
  have hCell : x%10+(x+s)%10=c := by omega
  let M := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hM : bounded M := hNext.image_bounded
  let v := exitCarry M.reverse 0
  have hv : v≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hForm : N152CarrySeparation.NeutralRunInverse.aligned X 0 1=c::M := by
    simpa only [hWord,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hNext.source_reverse,Nat.add_zero,hLow,hCell,M]
  have hReverse : (c+v)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,v] using hImageOne
  omega

private theorem state_one_low_zero_first_one_impossible
    (X R : List Nat) (c : Nat) (hc : c=2 ∨ c=6)
    (hState : Terminal16State (X++[10,13]) 1)
    (hData : AlignedPaddedState X (1::c::(R++[4])) 0 1 0 1 2 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
      1::c::(R++[4])) : False := by
  obtain ⟨x,T,a,M,s,v,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm,
    hvDef,hv,hSource,hHead,hTail⟩ :=
    first_one_cell_data X (c::(R++[4])) 0 0 1 0 hData.source_bounded
      hData.image_bounded (by decide) hData.source_reverse hMap
  have hCases : (x=0 ∧ s=0) ∨ (x=4 ∧ s=1 ∧ a=9 ∧ v=1) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS,hA,hV⟩
  · have hTailReverse : exitCarry T.reverse 1=0 := hsDef.symm.trans hS
    have hDeficit : Terminal16State (0::(T++[10,13])) 1 := by
      simpa only [hWord,hX,List.cons_append] using hState
    exact terminal16_deficit_reverse_zero_impossible (T++[10,13]) 1
      (by decide) hDeficit
      ((terminal_ten_thirteen_reverse_one T).trans hTailReverse)
  · have hTailReverse : exitCarry T.reverse 1=1 := hsDef.symm.trans hS
    have hNormal : Terminal16State (4::(T++[10,13])) 1 := by
      simpa only [hWord,hX,List.cons_append] using hState
    have hTailState : Terminal16State (T++[10,13]) 3 :=
      terminal16_normal_step (T++[10,13]) 1 4 hNormal (by decide) (by decide)
    have hMShape : M=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hTailImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
      simpa only [hMShape] using hM
    have hTailImageOne : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=1 := by
      simpa only [hMShape] using hvDef.symm.trans hV
    have hTailM : paddedScan M 1 0 0 2=c::(R++[4]) := by
      simpa only [hA,hV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0 0 2=
        c::(R++[4]) := by
      simpa only [hMShape] using hTailM
    have hNext : AlignedPaddedState T (c::(R++[4])) 0 1 0 0 2 1 :=
      { source_bounded := hT
        image_bounded := hTailImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hTailReverse
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTailMap⟩ }
    exact state_three_low_zero_image_one_two_six_impossible
      T R c hc hTailState hNext hTailImageOne

private theorem state_zero_low_one_first_one_step
    (X Z : List Nat)
    (hState : Terminal16State (X++[10,13]) 0)
    (hData : AlignedPaddedState X (1::Z) 1 1 0 1 2 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
      1::Z) :
    ∃ T, X=9::T ∧ Terminal16State (T++[10,13]) 9 ∧
      AlignedPaddedState T Z 1 1 0 0 2 1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=Z := by
  obtain ⟨x,T,a,M,s,v,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm,
    hvDef,hv,hSource,hHead,hTail⟩ :=
    first_one_cell_data X Z 1 1 0 1 hData.source_bounded
      hData.image_bounded (by decide) hData.source_reverse hMap
  have hBound := (terminal16_head_bounds (X++[10,13]) 0 hState).2
  have hxUpper : x≤10 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hBound
  have hValues : x=9 ∧ s=1 ∧ a=0 := by omega
  obtain ⟨hX,hS,hA⟩ := hValues
  have hTailReverse : exitCarry T.reverse 1=1 := hsDef.symm.trans hS
  have hNormal : Terminal16State (9::(T++[10,13])) 0 := by
    simpa only [hWord,hX,List.cons_append] using hState
  have hTailState : Terminal16State (T++[10,13]) 9 :=
    terminal16_normal_step (T++[10,13]) 0 9 hNormal (by decide) (by decide)
  have hMShape : M=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
  have hTailImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
    simpa only [hMShape] using hM
  have hMod : v%10=v := by omega
  have hTailM : paddedScan M 0 0 v 2=Z := by
    simpa only [hA,Nat.zero_add,Nat.reduceDiv,hMod] using hTail
  have hTailMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=Z := by
    simpa only [hvDef,hMShape] using hTailM
  have hNext : AlignedPaddedState T Z 1 1 0 0 2 1 :=
    { source_bounded := hT
      image_bounded := hTailImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hTailReverse
      source_reverse_bit := by decide
      scan := ⟨0,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0,
        by decide,by omega,hTailMap⟩ }
  exact ⟨T,by simpa only [hX] using hWord,hTailState,hNext,hTailMap⟩

private theorem state_five_low_one_first_one_step
    (X Z : List Nat)
    (hState : Terminal16State (X++[10,13]) 5)
    (hData : AlignedPaddedState X (1::Z) 1 1 0 1 2 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
      1::Z) :
    ∃ T, X=9::T ∧ Terminal16State (T++[10,13]) 4 ∧
      AlignedPaddedState T Z 1 1 0 0 2 0 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 1 0 0 2=Z := by
  obtain ⟨x,T,a,M,s,v,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm,
    hvDef,hv,hSource,hHead,hTail⟩ :=
    first_one_cell_data X Z 1 0 1 0 hData.source_bounded
      hData.image_bounded (by decide) hData.source_reverse hMap
  have hBound := (terminal16_head_bounds (X++[10,13]) 5 hState).1
  have hxLower : 5≤x+1 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hBound
  have hCases : (x=4 ∧ s=0) ∨ (x=9 ∧ s=0 ∧ a=9 ∧ v=1) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS,hA,hV⟩
  · have hTailReverse : exitCarry T.reverse 1=0 := hsDef.symm.trans hS
    have hDeficit : Terminal16State (4::(T++[10,13])) 5 := by
      simpa only [hWord,hX,List.cons_append] using hState
    exact False.elim
      (terminal16_deficit_reverse_zero_impossible (T++[10,13]) 5
        (by decide) hDeficit
        ((terminal_ten_thirteen_reverse_one T).trans hTailReverse))
  · have hTailReverse : exitCarry T.reverse 1=0 := hsDef.symm.trans hS
    have hNormal : Terminal16State (9::(T++[10,13])) 5 := by
      simpa only [hWord,hX,List.cons_append] using hState
    have hTailState : Terminal16State (T++[10,13]) 4 :=
      terminal16_normal_step (T++[10,13]) 5 9 hNormal (by decide) (by decide)
    have hMShape : M=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hTailImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
      simpa only [hMShape] using hM
    have hTailImageOne : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=1 := by
      simpa only [hMShape] using hvDef.symm.trans hV
    have hTailM : paddedScan M 1 0 0 2=Z := by
      simpa only [hA,hV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 1 0 0 2=Z := by
      simpa only [hMShape] using hTailM
    have hNext : AlignedPaddedState T Z 1 1 0 0 2 0 :=
      { source_bounded := hT
        image_bounded := hTailImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hTailReverse
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTailMap⟩ }
    exact ⟨T,by simpa only [hX] using hWord,hTailState,hNext,
      hTailImageOne,hTailMap⟩

private theorem padded_scan_tail_three
    (M Z : List Nat) (a b d i p y1 y2 y3 : Nat)
    (hMap : paddedScan (a::b::d::M) i 0 p 2=y1::y2::y3::Z) :
    paddedScan M ((d+(b+(a+i)/10)/10)/10) 0
      ((d+exitCarry M.reverse 0)%10) 2=Z := by
  have h := congrArg (fun W : List Nat => W.drop 3) hMap
  simpa only [padded_scan_cons,List.drop_succ_cons,List.drop_zero] using h

private theorem zero_prefix_impossible
    (F R : List Nat) (c : Nat)
    (hState : Terminal16State (F++[10,13]) 10)
    (hData : AlignedPaddedState F (8::8::1::c::(R++[4])) 0 1 0 1 2 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (0::F) 0 1) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (0::F) 0 1).reverse 0) 2=
      7::8::8::1::c::(R++[4])) : False := by
  obtain ⟨y,G,s,k,hWord,hy,hs,hk,hEq,hNext⟩ :=
    aligned_padded_normal_step F (8::1::c::(R++[4])) 0 1 0 1 2 1 7
      hData (by intro h; cases h) (by decide) (by decide)
  have hCases : (y=13 ∧ s=1) ∨ (y=18 ∧ s=0) := by omega
  rcases hCases with ⟨hY,hS⟩ | ⟨hY,hS⟩
  · have hStateG : Terminal16State (G++[10,13]) 3 := by
      apply terminal16_normal_step (G++[10,13]) 10 13
      · simpa only [hWord,hY,List.cons_append] using hState
      · decide
      · decide
    have hDataG : AlignedPaddedState G (8::1::c::(R++[4])) 1 1 0 7 2 1 := by
      simpa only [hS] using hNext
    obtain ⟨z,H,u,k2,hWord2,hz,hu,hk2,hEq2,hNext2⟩ :=
      aligned_padded_normal_step G (1::c::(R++[4])) 1 1 0 7 2 1 1
        hDataG (by intro h; cases h) (by decide) (by decide)
    have hBound := (terminal16_head_bounds (G++[10,13]) 3 hStateG).2
    have hzUpper : z≤13 := by
      simpa only [hWord2,List.cons_append,List.headD_cons] using hBound
    have hValues : z=10 ∧ u=0 := by omega
    obtain ⟨hZ,hU⟩ := hValues
    have hReverseH : exitCarry H.reverse 1=0 := by
      simpa only [hU] using hNext2.source_reverse
    have hDataH : AlignedPaddedState H (1::c::(R++[4])) 1 1 0 1 2 0 := by
      simpa only [hU] using hNext2
    let M := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
    have hM : bounded M := hDataH.image_bounded
    have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
      (fun a ha => hM a (List.mem_reverse.mp ha))
    have hImageForm :
        N152CarrySeparation.NeutralRunInverse.aligned (0::F) 0 1=1::7::1::M := by
      simp only [hWord,hY,hWord2,hZ,
        N152CarrySeparation.NeutralRunInverse.aligned_cons,
        List.reverse_cons,exit_append,exitCarry,hReverseH,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    have hTail := padded_scan_tail_three M (1::c::(R++[4])) 1 7 1 1
      (5+exitCarry (1::7::1::M).reverse 0) 7 8 8
      (by simpa only [hImageForm] using hMap)
    have hMod : (1+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by omega
    have hResidual : paddedScan M 0 0 (1+exitCarry M.reverse 0) 2=
        1::c::(R++[4]) := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
    exact low_one_reverse_zero_outer_zero_one_impossible
      H (c::(R++[4])) hDataH hResidual
  · have hStateG : Terminal16State (G++[10,13]) 8 := by
      apply terminal16_normal_step (G++[10,13]) 10 18
      · simpa only [hWord,hY,List.cons_append] using hState
      · decide
      · decide
    have hDataG : AlignedPaddedState G (8::1::c::(R++[4])) 1 1 0 7 2 0 := by
      simpa only [hS] using hNext
    obtain ⟨z,H,u,k2,hWord2,hz,hu,hk2,hEq2,hNext2⟩ :=
      aligned_padded_normal_step G (1::c::(R++[4])) 1 1 0 7 2 0 1
        hDataG (by intro h; cases h) (by decide) (by decide)
    have hBound := (terminal16_head_bounds (G++[10,13]) 8 hStateG).1
    have hzLower : 8≤z+1 := by
      simpa only [hWord2,List.cons_append,List.headD_cons] using hBound
    omega

def PhaseSixSevenTwelveSevenResidual (E R : List Nat) (c : Nat) : Prop :=
  (∃ K, E=[5,3,10,9]++K ∧
    Terminal16State (K++[10,13]) 9 ∧
    AlignedPaddedState K (c::(R++[4])) 1 1 0 0 2 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0) 2=
      c::(R++[4])) ∨
  (∃ K, E=[5,3,15,9]++K ∧
    Terminal16State (K++[10,13]) 4 ∧
    AlignedPaddedState K (c::(R++[4])) 1 1 0 0 2 0 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 1 0 0 2=
      c::(R++[4]))

theorem phase6_seven_twelve_seven_tail
    (E R : List Nat) (c : Nat) (hc : c=2 ∨ c=6)
    (hE : bounded E)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hState : Terminal16State (E++[10,13]) 1)
    (hReverse : exitCarry E.reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0) 2=
      7::8::8::1::c::(R++[4])) :
    PhaseSixSevenTwelveSevenResidual E R c := by
  have hData : AlignedPaddedState E (7::8::8::1::c::(R++[4])) 0 1 0 6 2 0 :=
    { source_bounded := hE
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,F,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
    aligned_padded_normal_step E (8::8::1::c::(R++[4])) 0 1 0 6 2 0 1
      hData (by intro h; cases h) (by decide) (by decide)
  have hCases : (x=0 ∧ s=1) ∨ (x=5 ∧ s=0) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hDeficit : Terminal16State (0::(F++[10,13])) 1 := by
      simpa only [hWord,hX,List.cons_append] using hState
    have hStateF : Terminal16State (F++[10,13]) 10 :=
      terminal16_deficit_step (F++[10,13]) 1 (by decide) hDeficit
    have hDataF : AlignedPaddedState F (8::8::1::c::(R++[4])) 0 1 0 1 2 1 := by
      simpa only [hS] using hNext
    exact False.elim (zero_prefix_impossible F R c hStateF hDataF
      (by simpa only [hWord,hX] using hMap))
  · have hStateF : Terminal16State (F++[10,13]) 4 := by
      apply terminal16_normal_step (F++[10,13]) 1 5
      · simpa only [hWord,hX,List.cons_append] using hState
      · decide
      · decide
    have hDataF : AlignedPaddedState F (8::8::1::c::(R++[4])) 0 1 0 1 2 0 := by
      simpa only [hS] using hNext
    obtain ⟨y,G,t,k2,hWord2,hy,ht,hk2,hEq2,hNext2⟩ :=
      aligned_padded_normal_step F (8::1::c::(R++[4])) 0 1 0 1 2 0 7
        hDataF (by intro h; cases h) (by decide) (by decide)
    have hCases2 : (y=3 ∧ t=1) ∨ (y=8 ∧ t=0) := by omega
    rcases hCases2 with ⟨hY,hT⟩ | ⟨hY,hT⟩
    · have hDeficit : Terminal16State (3::(G++[10,13])) 4 := by
        simpa only [hWord2,hY,List.cons_append] using hStateF
      have hStateG : Terminal16State (G++[10,13]) 10 :=
        terminal16_deficit_step (G++[10,13]) 4 (by decide) hDeficit
      have hDataG : AlignedPaddedState G (8::1::c::(R++[4])) 0 1 0 7 2 1 := by
        simpa only [hT] using hNext2
      obtain ⟨z,H,u,k3,hWord3,hz,hu,hk3,hEq3,hNext3⟩ :=
        aligned_padded_normal_step G (1::c::(R++[4])) 0 1 0 7 2 1 1
          hDataG (by intro h; cases h) (by decide) (by decide)
      have hCases3 : (z=10 ∧ u=1) ∨ (z=15 ∧ u=0) := by omega
      rcases hCases3 with ⟨hZ,hU⟩ | ⟨hZ,hU⟩
      · have hStateH : Terminal16State (H++[10,13]) 0 := by
          apply terminal16_normal_step (H++[10,13]) 10 10
          · simpa only [hWord3,hZ,List.cons_append] using hStateG
          · decide
          · decide
        have hDataH : AlignedPaddedState H (1::c::(R++[4])) 1 1 0 1 2 1 := by
          simpa only [hU] using hNext3
        have hReverseH : exitCarry H.reverse 1=1 := hDataH.source_reverse
        let M := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
        have hM : bounded M := hDataH.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned E 0 1=10::7::1::M := by
          simp only [hWord,hX,hWord2,hY,hWord3,hZ,
            N152CarrySeparation.NeutralRunInverse.aligned_cons,
            List.reverse_cons,exit_append,exitCarry,hReverseH,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := padded_scan_tail_three M (1::c::(R++[4])) 10 7 1 1
          (5+exitCarry (10::7::1::M).reverse 0) 7 8 8
          (by simpa only [hImageForm] using hMap)
        have hMod : (1+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 0 0 (1+exitCarry M.reverse 0) 2=
            1::c::(R++[4]) := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        obtain ⟨K,hH,hStateK,hDataK,hMapK⟩ :=
          state_zero_low_one_first_one_step H (c::(R++[4]))
            hStateH hDataH hResidual
        have hEWord : E=[5,3,10,9]++K := by
          simp only [hWord,hX,hWord2,hY,hWord3,hZ,hH,
            List.cons_append,List.nil_append]
        exact Or.inl ⟨K,hEWord,hStateK,hDataK,hMapK⟩
      · have hStateH : Terminal16State (H++[10,13]) 5 := by
          apply terminal16_normal_step (H++[10,13]) 10 15
          · simpa only [hWord3,hZ,List.cons_append] using hStateG
          · decide
          · decide
        have hDataH : AlignedPaddedState H (1::c::(R++[4])) 1 1 0 1 2 0 := by
          simpa only [hU] using hNext3
        have hReverseH : exitCarry H.reverse 1=0 := hDataH.source_reverse
        let M := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
        have hM : bounded M := hDataH.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned E 0 1=10::7::10::M := by
          simp only [hWord,hX,hWord2,hY,hWord3,hZ,
            N152CarrySeparation.NeutralRunInverse.aligned_cons,
            List.reverse_cons,exit_append,exitCarry,hReverseH,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := padded_scan_tail_three M (1::c::(R++[4])) 10 7 10 1
          (5+exitCarry (10::7::10::M).reverse 0) 7 8 8
          (by simpa only [hImageForm] using hMap)
        have hMod : (10+exitCarry M.reverse 0)%10=exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 1 0 (exitCarry M.reverse 0) 2=
            1::c::(R++[4]) := by
          simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        obtain ⟨K,hH,hStateK,hDataK,hImageK,hMapK⟩ :=
          state_five_low_one_first_one_step H (c::(R++[4]))
            hStateH hDataH hResidual
        have hEWord : E=[5,3,15,9]++K := by
          simp only [hWord,hX,hWord2,hY,hWord3,hZ,hH,
            List.cons_append,List.nil_append]
        exact Or.inr ⟨K,hEWord,hStateK,hDataK,hImageK,hMapK⟩
    · have hStateG : Terminal16State (G++[10,13]) 4 := by
        apply terminal16_normal_step (G++[10,13]) 4 8
        · simpa only [hWord2,hY,List.cons_append] using hStateF
        · decide
        · decide
      have hDataG : AlignedPaddedState G (8::1::c::(R++[4])) 0 1 0 7 2 0 := by
        simpa only [hT] using hNext2
      obtain ⟨z,H,u,k3,hWord3,hz,hu,hk3,hEq3,hNext3⟩ :=
        aligned_padded_normal_step G (1::c::(R++[4])) 0 1 0 7 2 0 1
          hDataG (by intro h; cases h) (by decide) (by decide)
      have hBound := (terminal16_head_bounds (G++[10,13]) 4 hStateG).1
      have hzLower : 4≤z+1 := by
        simpa only [hWord3,List.cons_append,List.headD_cons] using hBound
      have hValues : z=5 ∧ u=0 := by omega
      obtain ⟨hZ,hU⟩ := hValues
      have hStateH : Terminal16State (H++[10,13]) 1 := by
        apply terminal16_normal_step (H++[10,13]) 4 5
        · simpa only [hWord3,hZ,List.cons_append] using hStateG
        · decide
        · decide
      have hDataH : AlignedPaddedState H (1::c::(R++[4])) 0 1 0 1 2 0 := by
        simpa only [hU] using hNext3
      have hReverseH : exitCarry H.reverse 1=0 := hDataH.source_reverse
      let M := N152CarrySeparation.NeutralRunInverse.aligned H 0 1
      have hM : bounded M := hDataH.image_bounded
      have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
        (fun a ha => hM a (List.mem_reverse.mp ha))
      have hImageForm :
          N152CarrySeparation.NeutralRunInverse.aligned E 0 1=10::16::10::M := by
        simp only [hWord,hX,hWord2,hY,hWord3,hZ,
          N152CarrySeparation.NeutralRunInverse.aligned_cons,
          List.reverse_cons,exit_append,exitCarry,hReverseH,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
      have hTail := padded_scan_tail_three M (1::c::(R++[4])) 10 16 10 1
        (5+exitCarry (10::16::10::M).reverse 0) 7 8 8
        (by simpa only [hImageForm] using hMap)
      have hMod : (10+exitCarry M.reverse 0)%10=exitCarry M.reverse 0 := by omega
      have hResidual : paddedScan M 1 0 (exitCarry M.reverse 0) 2=
          1::c::(R++[4]) := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
      exact False.elim
        (state_one_low_zero_first_one_impossible H R c hc hStateH hDataH hResidual)

def PhaseSixSevenTwelveSevenCase
    (E R prefix : List Nat) (b l r i p : Nat) : Prop :=
  ∃ T, E=prefix++T ∧ Terminal16State (T++[10,13]) b ∧
    AlignedPaddedState T (R++[4]) l 1 0 (p+i) 2 r ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T l 1) i 0
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T l 1).reverse 0) 2=R++[4]

def PhaseSixSevenTwelveSevenCases (E R : List Nat) (c : Nat) : Prop :=
  (c=2 ∧
    (PhaseSixSevenTwelveSevenCase E R [5,3,10,9,10] 1 1 1 0 2 ∨
     PhaseSixSevenTwelveSevenCase E R [5,3,10,9,15] 6 1 0 1 1 ∨
     PhaseSixSevenTwelveSevenCase E R [5,3,15,9,5] 1 0 0 1 1)) ∨
  (c=6 ∧
    (PhaseSixSevenTwelveSevenCase E R [5,3,10,9,12] 3 1 1 0 6 ∨
     PhaseSixSevenTwelveSevenCase E R [5,3,10,9,17] 8 1 0 1 5 ∨
     PhaseSixSevenTwelveSevenCase E R [5,3,15,9,7] 3 0 0 1 5))

theorem phase6_seven_twelve_seven_six_cases
    (E R : List Nat) (c : Nat) (hc : c=2 ∨ c=6)
    (hData : PhaseSixSevenTwelveSevenResidual E R c) :
    PhaseSixSevenTwelveSevenCases E R c := by
  have hR : R++[4]≠[] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  unfold PhaseSixSevenTwelveSevenCases
  rcases hc with hC | hC
  · refine Or.inl ⟨hC,?_⟩
    have hFixed : PhaseSixSevenTwelveSevenResidual E R 2 := by
      simpa only [hC] using hData
    rcases hFixed with hTen | hFifteen
    · obtain ⟨K,hEWord,hStateK,hDataK,hMapK⟩ := hTen
      obtain ⟨x,T,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
        aligned_padded_normal_step K (R++[4]) 1 1 0 0 2 1 2
          hDataK hR (by decide) (by decide)
      have hCases : (x=10 ∧ s=1) ∨ (x=15 ∧ s=0) := by omega
      rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
      · have hReverseT : exitCarry T.reverse 1=1 := by
          simpa only [hS] using hNext.source_reverse
        have hDataT : AlignedPaddedState T (R++[4]) 1 1 0 2 2 1 := by
          simpa only [hS] using hNext
        let M := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
        have hM : bounded M := hDataT.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned K 1 1=2::M := by
          simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
            hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := congrArg List.tail hMapK
        have hMod : (2+exitCarry M.reverse 0)%10=2+exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 0 0 (2+exitCarry M.reverse 0) 2=R++[4] := by
          simpa only [hImageForm,padded_scan_cons,List.tail_cons,
            Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        have hStateT : Terminal16State (T++[10,13]) 1 := by
          apply terminal16_normal_step (T++[10,13]) 9 10
          · simpa only [hWord,hX,List.cons_append] using hStateK
          · decide
          · decide
        have hEFinal : E=[5,3,10,9,10]++T := by
          simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
        exact Or.inl ⟨T,hEFinal,hStateT,hDataT,hResidual⟩
      · have hReverseT : exitCarry T.reverse 1=0 := by
          simpa only [hS] using hNext.source_reverse
        have hDataT : AlignedPaddedState T (R++[4]) 1 1 0 2 2 0 := by
          simpa only [hS] using hNext
        let M := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
        have hM : bounded M := hDataT.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned K 1 1=11::M := by
          simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
            hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := congrArg List.tail hMapK
        have hMod : (11+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 1 0 (1+exitCarry M.reverse 0) 2=R++[4] := by
          simpa only [hImageForm,padded_scan_cons,List.tail_cons,
            Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        have hStateT : Terminal16State (T++[10,13]) 6 := by
          apply terminal16_normal_step (T++[10,13]) 9 15
          · simpa only [hWord,hX,List.cons_append] using hStateK
          · decide
          · decide
        have hEFinal : E=[5,3,10,9,15]++T := by
          simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
        exact Or.inr (Or.inl ⟨T,hEFinal,hStateT,hDataT,hResidual⟩)
    · obtain ⟨K,hEWord,hStateK,hDataK,hImageK,hMapK⟩ := hFifteen
      obtain ⟨x,T,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
        aligned_padded_normal_step K (R++[4]) 1 1 0 0 2 0 2
          hDataK hR (by decide) (by decide)
      have hBound := (terminal16_head_bounds (K++[10,13]) 4 hStateK).1
      have hxLower : 4≤x+1 := by
        simpa only [hWord,List.cons_append,List.headD_cons] using hBound
      have hValues : x=5 ∧ s=0 := by omega
      obtain ⟨hX,hS⟩ := hValues
      have hReverseT : exitCarry T.reverse 1=0 := by
        simpa only [hS] using hNext.source_reverse
      have hDataT : AlignedPaddedState T (R++[4]) 0 1 0 2 2 0 := by
        simpa only [hS] using hNext
      let M := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
      have hM : bounded M := hDataT.image_bounded
      have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
        (fun a ha => hM a (List.mem_reverse.mp ha))
      have hImageForm :
          N152CarrySeparation.NeutralRunInverse.aligned K 1 1=11::M := by
        simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
          hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
      have hTail := congrArg List.tail hMapK
      have hMod : (11+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by omega
      have hResidual : paddedScan M 1 0 (1+exitCarry M.reverse 0) 2=R++[4] := by
        simpa only [hImageForm,padded_scan_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
      have hStateT : Terminal16State (T++[10,13]) 1 := by
        apply terminal16_normal_step (T++[10,13]) 4 5
        · simpa only [hWord,hX,List.cons_append] using hStateK
        · decide
        · decide
      have hEFinal : E=[5,3,15,9,5]++T := by
        simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
      exact Or.inr (Or.inr ⟨T,hEFinal,hStateT,hDataT,hResidual⟩)
  · refine Or.inr ⟨hC,?_⟩
    have hFixed : PhaseSixSevenTwelveSevenResidual E R 6 := by
      simpa only [hC] using hData
    rcases hFixed with hTen | hFifteen
    · obtain ⟨K,hEWord,hStateK,hDataK,hMapK⟩ := hTen
      obtain ⟨x,T,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
        aligned_padded_normal_step K (R++[4]) 1 1 0 0 2 1 6
          hDataK hR (by decide) (by decide)
      have hCases : (x=12 ∧ s=1) ∨ (x=17 ∧ s=0) := by omega
      rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
      · have hReverseT : exitCarry T.reverse 1=1 := by
          simpa only [hS] using hNext.source_reverse
        have hDataT : AlignedPaddedState T (R++[4]) 1 1 0 6 2 1 := by
          simpa only [hS] using hNext
        let M := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
        have hM : bounded M := hDataT.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned K 1 1=6::M := by
          simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
            hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := congrArg List.tail hMapK
        have hMod : (6+exitCarry M.reverse 0)%10=6+exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 0 0 (6+exitCarry M.reverse 0) 2=R++[4] := by
          simpa only [hImageForm,padded_scan_cons,List.tail_cons,
            Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        have hStateT : Terminal16State (T++[10,13]) 3 := by
          apply terminal16_normal_step (T++[10,13]) 9 12
          · simpa only [hWord,hX,List.cons_append] using hStateK
          · decide
          · decide
        have hEFinal : E=[5,3,10,9,12]++T := by
          simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
        exact Or.inl ⟨T,hEFinal,hStateT,hDataT,hResidual⟩
      · have hReverseT : exitCarry T.reverse 1=0 := by
          simpa only [hS] using hNext.source_reverse
        have hDataT : AlignedPaddedState T (R++[4]) 1 1 0 6 2 0 := by
          simpa only [hS] using hNext
        let M := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
        have hM : bounded M := hDataT.image_bounded
        have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
          (fun a ha => hM a (List.mem_reverse.mp ha))
        have hImageForm :
            N152CarrySeparation.NeutralRunInverse.aligned K 1 1=15::M := by
          simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
            hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
        have hTail := congrArg List.tail hMapK
        have hMod : (15+exitCarry M.reverse 0)%10=5+exitCarry M.reverse 0 := by omega
        have hResidual : paddedScan M 1 0 (5+exitCarry M.reverse 0) 2=R++[4] := by
          simpa only [hImageForm,padded_scan_cons,List.tail_cons,
            Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
        have hStateT : Terminal16State (T++[10,13]) 8 := by
          apply terminal16_normal_step (T++[10,13]) 9 17
          · simpa only [hWord,hX,List.cons_append] using hStateK
          · decide
          · decide
        have hEFinal : E=[5,3,10,9,17]++T := by
          simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
        exact Or.inr (Or.inl ⟨T,hEFinal,hStateT,hDataT,hResidual⟩)
    · obtain ⟨K,hEWord,hStateK,hDataK,hImageK,hMapK⟩ := hFifteen
      obtain ⟨x,T,s,k,hWord,hx,hs,hk,hEq,hNext⟩ :=
        aligned_padded_normal_step K (R++[4]) 1 1 0 0 2 0 6
          hDataK hR (by decide) (by decide)
      have hBound := (terminal16_head_bounds (K++[10,13]) 4 hStateK).1
      have hxLower : 4≤x+1 := by
        simpa only [hWord,List.cons_append,List.headD_cons] using hBound
      have hValues : x=7 ∧ s=0 := by omega
      obtain ⟨hX,hS⟩ := hValues
      have hReverseT : exitCarry T.reverse 1=0 := by
        simpa only [hS] using hNext.source_reverse
      have hDataT : AlignedPaddedState T (R++[4]) 0 1 0 6 2 0 := by
        simpa only [hS] using hNext
      let M := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
      have hM : bounded M := hDataT.image_bounded
      have hv : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
        (fun a ha => hM a (List.mem_reverse.mp ha))
      have hImageForm :
          N152CarrySeparation.NeutralRunInverse.aligned K 1 1=15::M := by
        simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
          hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
      have hTail := congrArg List.tail hMapK
      have hMod : (15+exitCarry M.reverse 0)%10=5+exitCarry M.reverse 0 := by omega
      have hResidual : paddedScan M 1 0 (5+exitCarry M.reverse 0) 2=R++[4] := by
        simpa only [hImageForm,padded_scan_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
      have hStateT : Terminal16State (T++[10,13]) 3 := by
        apply terminal16_normal_step (T++[10,13]) 4 7
        · simpa only [hWord,hX,List.cons_append] using hStateK
        · decide
        · decide
      have hEFinal : E=[5,3,15,9,7]++T := by
        simpa only [hWord,hX,List.cons_append,List.nil_append] using hEWord
      exact Or.inr (Or.inr ⟨T,hEFinal,hStateT,hDataT,hResidual⟩)

theorem phase6_seven_twelve_seven_prefix_cut
    (E R : List Nat) (c : Nat)
    (hE : bounded E)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1))
    (hState : Terminal16State (([7,12,7]++E)++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1).reverse 0) 2=
      [8,11,10,7,8,8,1,c]++(R++[4])) :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) ∧
    exitCarry E.reverse 1=0 ∧ Terminal16State (E++[10,13]) 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 0 1) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0) 2=
      7::8::8::1::c::(R++[4]) := by
  let s := exitCarry E.reverse 1
  have hsDef : s=exitCarry E.reverse 1 := rfl
  have hs : s≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  let M := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
  have hSourceDiv : (7+s)/10=0 := by omega
  have hSourceMod : (7+s)%10=7+s := by omega
  have hThirdCell : 8+(7+s)=15+s := by omega
  have hForm :
      N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1=
      16::4::(15+s)::M := by
    dsimp only [M]
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.reverse_cons,exit_append,exitCarry,←hsDef,hSourceDiv,hSourceMod,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hThirdCell]
  have hM : bounded M := by
    intro z hz
    apply hImage z
    rw [hForm]
    exact List.mem_cons_of_mem 16
      (List.mem_cons_of_mem 4 (List.mem_cons_of_mem (15+s) hz))
  let v := exitCarry M.reverse 0
  have hvDef : v=exitCarry M.reverse 0 := rfl
  have hv : v≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hImageDiv : (15+s+v)/10=1 := by omega
  have hImageMod : (15+s)%10=5+s := by omega
  have hThirdOutput : (5+s)+5=10 := by
    have h := congrArg (fun W : List Nat => (W.drop 2).headD 0) hMap
    simpa only [hForm,List.cons_append,List.nil_append,padded_scan_cons,
      List.drop_succ_cons,List.drop_zero,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,←hvDef,hImageDiv,hImageMod,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h
  have hSZero : s=0 := by omega
  have hReverse : exitCarry E.reverse 1=0 := hsDef.symm.trans hSZero
  have hFormZero :
      N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1=
      16::4::15::M := by
    simpa only [hSZero,Nat.add_zero] using hForm
  have hTail := padded_scan_tail_three M (7::8::8::1::c::(R++[4])) 16 4 15 0
    (1+exitCarry (16::4::15::M).reverse 0) 8 11 10
    (by simpa only [hFormZero,List.cons_append,List.nil_append] using hMap)
  have hMod : (15+exitCarry M.reverse 0)%10=5+exitCarry M.reverse 0 := by omega
  have hResidual : paddedScan M 1 0 (5+exitCarry M.reverse 0) 2=
      7::8::8::1::c::(R++[4]) := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using hTail
  have hStateSix : Terminal16State ((12::7::E)++[10,13]) 6 := by
    apply terminal16_normal_step ((12::7::E)++[10,13]) 1 7
    · simpa only [List.cons_append,List.nil_append] using hState
    · decide
    · decide
  have hStateSixAgain : Terminal16State ((7::E)++[10,13]) 6 := by
    apply terminal16_normal_step ((7::E)++[10,13]) 6 12
    · simpa only [List.cons_append] using hStateSix
    · decide
    · decide
  have hStateOne : Terminal16State (E++[10,13]) 1 := by
    apply terminal16_normal_step (E++[10,13]) 6 7
    · simpa only [List.cons_append] using hStateSixAgain
    · decide
    · decide
  exact ⟨hM,hReverse,hStateOne,hResidual⟩

theorem phase6_seven_twelve_seven_from_complete_prefix
    (E R : List Nat) (c : Nat) (hc : c=2 ∨ c=6)
    (hE : bounded E)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1))
    (hState : Terminal16State (([7,12,7]++E)++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1).reverse 0) 2=
      [8,11,10,7,8,8,1,c]++(R++[4])) :
    PhaseSixSevenTwelveSevenResidual E R c ∧
      PhaseSixSevenTwelveSevenCases E R c := by
  obtain ⟨hTailImage,hTailReverse,hTailState,hTailMap⟩ :=
    phase6_seven_twelve_seven_prefix_cut E R c hE hImage hState hMap
  have hResidual := phase6_seven_twelve_seven_tail E R c hc
    hE hTailImage hTailState hTailReverse hTailMap
  exact ⟨hResidual,phase6_seven_twelve_seven_six_cases E R c hc hResidual⟩

#print axioms first_one_nonempty
#print axioms first_one_cell_data
#print axioms low_one_reverse_zero_outer_zero_one_impossible
#print axioms state_three_low_zero_image_one_two_six_impossible
#print axioms state_one_low_zero_first_one_impossible
#print axioms state_zero_low_one_first_one_step
#print axioms state_five_low_one_first_one_step
#print axioms padded_scan_tail_three
#print axioms zero_prefix_impossible
#print axioms phase6_seven_twelve_seven_tail
#print axioms phase6_seven_twelve_seven_six_cases
#print axioms phase6_seven_twelve_seven_prefix_cut
#print axioms phase6_seven_twelve_seven_from_complete_prefix
end B581PhaseSixSevenTwelveSeven
end UniformCapLeftTailDynamics
