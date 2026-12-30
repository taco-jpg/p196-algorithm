import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The raw26 thirteen/five branch forces next source10.
Its excess10 marker is retained literally; no natural state is assigned
to the signed-minus-one remainder. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537Q9FourCellScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawTwentySixLowTen

def ForcedTen (X R : List Nat) : Prop :=
  ∃ A, X=10::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=0 ∧ Terminal16State (10::(A++[16,16])) 0 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      7::12::R

theorem phase10_raw_twenty_six_low_branch_ten
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      3::7::12::R) :
    ForcedTen X R := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hx10 : x≤10 := by
      have hBound := (terminal16_head_bounds ((x::A)++[16,16]) 0 hTerminal).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+0)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+0)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(2+(g+u)/10)=3 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hCases : (x=9 ∧ s=1 ∧ u=1) ∨ (x=10 ∧ s=0) := by
      dsimp [g] at hHead
      omega
    have hPeel :
        ((g+1)%10+(2+exitCarry (g::G).reverse 1))::
          paddedScan G ((g+1)/10) 1 ((g+u)%10) 4=3::7::12::R := by
      simpa only [hAlign,padded_scan_cons,u] using hMap
    rcases hCases with ⟨hx9,hsOne,huOne⟩ | ⟨hxTen,hsZero⟩
    · have hAr : exitCarry A.reverse 1=1 := hsOne
      have hg9 : g=9 := by dsimp [g]; rw [hx9,hsOne]; rfl
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
        dsimp [G]
        rw [hx9]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
        simpa only [hGWord] using hG
      have hAImageReverse : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=1 := by
        simpa only [u,hGWord] using huOne
      have hNine : Terminal16State (9::(A++[16,16])) 0 := by
        simpa only [hx9,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[16,16]) 9 :=
        terminal16_normal_step (A++[16,16]) 0 9 hNine (by decide) (by decide)
      have hAMap : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1 0 4=7::12::R := by
        simpa only [hg9,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hGWord]
          using (List.cons.inj hPeel).2
      cases A with
      | nil =>
        have hHead := congrArg (fun xs : List Nat => xs.headD 0) hAMap
        simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
          at hHead
      | cons a T =>
        have hT : bounded T := fun b hb => hA b (List.mem_cons_of_mem a hb)
        let t := exitCarry T.reverse 1
        have ht : t≤1 := exit_bound T.reverse 1 (by decide)
          (fun b hb => hT b (List.mem_reverse.mp hb))
        have hSource2 : (a+t)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,t] using hAr
        let k := (a+0)%10+(a+t)%10
        let K := N152CarrySeparation.NeutralRunInverse.aligned T ((a+0)/10) 1
        have hAlign2 :
            N152CarrySeparation.NeutralRunInverse.aligned (a::T) 0 1=k::K := by
          simp only [aligned_cons,k,K,t]
        have hk : k≤18 := hAImage k
          (by rw [hAlign2]; exact List.mem_cons_self)
        have hK : bounded K := fun b hb => hAImage b
          (by rw [hAlign2]; exact List.mem_cons_of_mem k hb)
        let v := exitCarry K.reverse 1
        have hv : v≤1 := exit_bound K.reverse 1 (by decide)
          (fun b hb => hK b (List.mem_reverse.mp hb))
        have hImagePort : (k+v)/10=1 := by
          simpa only [hAlign2,List.reverse_cons,exit_append,exitCarry,v]
            using hAImageReverse
        have hHead2 : (k+1)%10=7 := by
          have hEq := congrArg (fun xs : List Nat => xs.headD 0) hAMap
          simpa only [hAlign2,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
        have hk16 : k=16 := by omega
        have ha18 : a=18 := by dsimp [k] at hk16; omega
        have htZero : t=0 := by dsimp [k] at hk16; omega
        have hKWord : K=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
          dsimp [K]
          rw [ha18]
          rfl
        have hTImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
          simpa only [hKWord] using hK
        have hTr : exitCarry T.reverse 1=0 := htZero
        have hEighteen : Terminal16State (18::(T++[16,16])) 9 := by
          simpa only [ha18,List.cons_append] using hATerminal
        have hTTerminal : Terminal16State (T++[16,16]) 9 :=
          terminal16_normal_step (T++[16,16]) 9 18 hEighteen (by decide) (by decide)
        have hPad : (16+v)%10=6+v := by omega
        have hPeel2 :
            ((k+1)%10)::paddedScan K ((k+1)/10) 1 ((k+v)%10) 4=7::12::R := by
          simpa only [hAlign2,padded_scan_cons,Nat.add_zero,v] using hAMap
        have hCutK : paddedScan K 1 1 (6+v) 4=12::R := by
          simpa only [hk16,Nat.reduceAdd,Nat.reduceDiv,hPad]
            using (List.cons.inj hPeel2).2
        have hCut : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 1 1
            (6+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=12::R := by
          simpa only [v,hKWord] using hCutK
        have hState : AlignedPaddedState T (12::R) 1 1 1 7 4 0 :=
          { source_bounded := hT
            image_bounded := hTImage
            low_bit := by decide
            high_bit := by decide
            reflected_bit := by decide
            source_reverse := hTr
            source_reverse_bit := by decide
            scan := ⟨1,6+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1,
              by decide,by omega,hCut⟩ }
        obtain ⟨z,J,zr,ki,hShape,_,hzr,hki,hCell,_⟩ :=
          aligned_padded_normal_step T R 1 1 1 7 4 0 5
            hState hR (by decide) (by decide)
        have hLower : 9≤z+1 := by
          have hBound := (terminal16_head_bounds (T++[16,16]) 9 hTTerminal).1
          simpa only [hShape,List.cons_append,List.headD_cons] using hBound
        exact False.elim (large_terminal_zero_source_impossible
          z zr 5 ki hLower hzr hki (by decide)
          (by simpa only [Nat.add_zero,Nat.reduceMul] using hCell))
    · have hAr : exitCarry A.reverse 1=0 := hsZero
      have hgZero : g=0 := by dsimp [g]; rw [hxTen,hsZero]; rfl
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
        dsimp [G]
        rw [hxTen]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
        simpa only [hGWord] using hG
      have hMarked : Terminal16State (10::(A++[16,16])) 0 := by
        simpa only [hxTen,List.cons_append] using hTerminal
      have hSmallMod : u%10=u := by omega
      have hCutG : paddedScan G 0 1 u 4=7::12::R := by
        simpa only [hgZero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,hSmallMod]
          using (List.cons.inj hPeel).2
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
          7::12::R := by
        simpa only [u,hGWord] using hCutG
      exact ⟨A,by rw [hxTen],hA,hAImage,hAr,hMarked,hCut⟩

#print axioms phase10_raw_twenty_six_low_branch_ten
end B537Q9RawTwentySixLowTen
end UniformCapLeftTailDynamics
