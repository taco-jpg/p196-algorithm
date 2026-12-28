import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightSixteenEightSources

/-! The same source16/output8 residuals meet the late phase40/42 head set.
All original phase36/38 maps and the exact next low inlets remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightSixteenSevenFollowingSources

theorem padded_small_head_upper
    (J C : List Nat) (i p : Nat) (hCne : C≠[]) (hi : i≤1) (hp : p≤1)
    (hCut : paddedScan J i 1 p 4=C++[10]) :
    paddedScan J i 1 p 4=C++[10] ∧ C.headD 0≤10 := by
  refine ⟨hCut,?_⟩
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c C =>
    cases J with
    | nil =>
      have hHead : (4+i)+p=c := by
        simpa only [paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons] using
            congrArg (fun W : List Nat => W.headD 0) hCut
      simp only [List.headD_cons]
      omega
    | cons j J =>
      have hHead : (j+i)%10+p=c := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using
          congrArg (fun W : List Nat => W.headD 0) hCut
      have hDigit : (j+i)%10<10 := Nat.mod_lt _ (by decide)
      simp only [List.headD_cons]
      omega

theorem phase36_phase38_sixteen_seven_following_sources
    (C Y A Z V : List Nat)
    (hC : bounded C) (hY : bounded Y) (hA : bounded A) (hZ : bounded Z)
    (hCne : C≠[]) (hAne : A≠[]) (hCupper : C.headD 0≤10)
    (hCr : exitCarry C.reverse 1=1) (hAr : exitCarry A.reverse 0=0)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hVheads : V.headD 0=2 ∨ V.headD 0=7)
    (h36 : A++[4]=phase36Scan Y 1 ((16+exitCarry Y.reverse 0)%10))
    (h38 : V=phase38Scan Z 0 ((2+exitCarry Z.reverse 0)%10)) :
    A++[4]=phase36Scan Y 1 ((16+exitCarry Y.reverse 0)%10) ∧
    V=phase38Scan Z 0 ((2+exitCarry Z.reverse 0)%10) ∧
      ∃ B D U W,
        C=9::B ∧ A=6::D ∧ Y=9::U ∧ Z=14::W ∧
        bounded B ∧ bounded D ∧ bounded U ∧ bounded W ∧
        exitCarry B.reverse 1=1 ∧ exitCarry D.reverse 0=1 ∧
        exitCarry U.reverse 0=0 ∧
        U=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
        W=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 ∧
        D++[4]=phase36Scan U 1 9 ∧
        V=7::phase38Scan W 1 ((14+exitCarry W.reverse 0)%10) := by
  refine ⟨h36,h38,?_⟩
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c B =>
    have hc : c≤10 := by simpa only [List.headD_cons] using hCupper
    have hB : bounded B := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hrB : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hCsource : (c+exitCarry B.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    let y := c%10+(c+exitCarry B.reverse 1)%10
    let U := N152CarrySeparation.NeutralRunInverse.aligned B (c/10) 1
    have hYshape : Y=y::U := by
      simpa only [aligned_cons,Nat.add_zero,y,U] using hYword
    have hy : y≤18 := hY y (by rw [hYshape]; exact List.mem_cons_self)
    have hU : bounded U := fun x hx => hY x
      (by rw [hYshape]; exact List.mem_cons_of_mem y hx)
    have hrU : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hqU : (y+exitCarry U.reverse 0)/10≤1 := by omega
    have hPadU : (16+(y+exitCarry U.reverse 0)/10)%10=
        6+(y+exitCarry U.reverse 0)/10 := by omega
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons a D =>
      have ha : a≤18 := hA a List.mem_cons_self
      have hD : bounded D := fun x hx => hA x (List.mem_cons_of_mem a hx)
      have hrD : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      have hAsource : (a+exitCarry D.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
      have ha9 : a≤9 := by omega
      have h36head : a=(y+1)%10+(16+(y+exitCarry U.reverse 0)/10)%10 := by
        simpa only [hYshape,phase36_scan_cons,List.cons_append,List.headD_cons,
          List.reverse_cons,exit_append,exitCarry] using
            congrArg (fun L : List Nat => L.headD 0) h36
      rw [hPadU] at h36head
      have ha6 : 6≤a := by omega
      let z := (a+1)%10+(a+exitCarry D.reverse 0)%10
      let W := N152CarrySeparation.NeutralRunInverse.aligned D ((a+1)/10) 0
      have hZshape : Z=z::W := by
        simpa only [aligned_cons,z,W] using hZword
      have hz : z≤18 := hZ z (by rw [hZshape]; exact List.mem_cons_self)
      have hW : bounded W := fun x hx => hZ x
        (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
      have hrW : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
      have hqW : (z+exitCarry W.reverse 0)/10≤1 := by omega
      have hPadW : (2+(z+exitCarry W.reverse 0)/10)%10=
          2+(z+exitCarry W.reverse 0)/10 := by omega
      have h38head : V.headD 0=z%10+(2+(z+exitCarry W.reverse 0)/10)%10 := by
        simpa only [hZshape,phase38_scan_cons,List.headD_cons,Nat.add_zero,
          List.reverse_cons,exit_append,exitCarry] using
            congrArg (fun L : List Nat => L.headD 0) h38
      rw [hPadW] at h38head
      have ha8 : a≤8 := by
        by_cases hn : a=9
        · have hr0 : exitCarry D.reverse 0=0 := by omega
          have hz9 : z=9 := by
            simp only [z,hn,hr0,Nat.reduceAdd,Nat.reduceMod]
          rw [hz9] at h38head
          simp only [Nat.reduceMod] at h38head
          rcases hVheads with h2 | h7 <;> omega
        · omega
      have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hmr : (a+exitCarry D.reverse 0)%10=a+exitCarry D.reverse 0 :=
        Nat.mod_eq_of_lt (by omega)
      have hzLinear : z=2*a+1+exitCarry D.reverse 0 := by
        simp only [z,hm1,hmr]
        omega
      have hz13 : 13≤z := by omega
      have hq1 : (z+exitCarry W.reverse 0)/10=1 := by omega
      have hzm : z%10=z-10 := by omega
      rw [hq1,hzm] at h38head
      have hz14 : z=14 := by
        rcases hVheads with h2 | h7 <;> omega
      have haSix : a=6 := by omega
      have hDr : exitCarry D.reverse 0=1 := by omega
      have hy9 : y=9 := by omega
      have hUr : exitCarry U.reverse 0=0 := by omega
      have hc9 : c=9 := by
        have hChoices : c=9 ∨ c=10 := by omega
        rcases hChoices with h9 | h10
        · exact h9
        · have hySmall : y≤1 := by
            dsimp only [y]
            rw [h10]
            omega
          omega
      have hBr : exitCarry B.reverse 1=1 := by omega
      have hUword : U=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
        simp only [U,hc9,Nat.reduceDiv]
      have hWword : W=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 := by
        simp only [W,haSix,Nat.reduceAdd,Nat.reduceDiv]
      have hY9 : Y=9::U := by simpa only [hy9] using hYshape
      have hZ14 : Z=14::W := by simpa only [hz14] using hZshape
      have h36cut : D++[4]=phase36Scan U 1 9 := by
        simpa only [haSix,hY9,phase36_scan_cons,List.cons_append,List.tail_cons,
          hUr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using congrArg List.tail h36
      have hZr : exitCarry Z.reverse 0=1 := by
        rw [hZ14,List.reverse_cons,exit_append]
        change (14+exitCarry W.reverse 0)/10=1
        omega
      have h38pad : V=phase38Scan Z 0 3 := by
        simpa only [hZr,Nat.reduceAdd,Nat.reduceMod] using h38
      have h38cut : V=7::phase38Scan W 1 ((14+exitCarry W.reverse 0)%10) := by
        simpa only [hZ14,phase38_scan_cons,Nat.add_zero,Nat.reduceMod,
          Nat.reduceAdd,Nat.reduceDiv] using h38pad
      exact ⟨B,D,U,W,by simpa only [hc9],by simpa only [haSix],
        hY9,hZ14,hB,hD,hU,hW,hBr,hDr,hUr,hUword,hWword,h36cut,h38cut⟩

#print axioms padded_small_head_upper
#print axioms phase36_phase38_sixteen_seven_following_sources

end PhaseThirtySixThirtyEightSixteenSevenFollowingSources
end UniformCapLeftTailDynamics
