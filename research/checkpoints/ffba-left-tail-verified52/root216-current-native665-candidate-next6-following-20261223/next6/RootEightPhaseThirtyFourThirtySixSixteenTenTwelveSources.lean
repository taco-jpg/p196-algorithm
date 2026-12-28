import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightSixteenEightSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixSourceSixteen

/-! Necessary continuation of the actual next6/source16 branch.
The complete phase34/36 maps and whole source16 trace are retained.
SOURCE_ONLY_UNCOMPILED: author/API and native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightSixteenEightSources
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixSourceSixteen
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixSixteenTenTwelveSources

theorem phase34_phase36_sixteen_ten_sources
    (X B H D : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hBne : B≠[]) (hBr : exitCarry B.reverse 1=0)
    (hHword : H=aligned B 1 1)
    (h34 : phase34AfterCell 18 X=(16::B)++[10])
    (h36 : (10::12::D)++[4]=
      phase36Scan H 1 ((13+exitCarry H.reverse 0)%10)) :
    ∃ C Y, B=7::C ∧ H=15::Y ∧ bounded C ∧ bounded Y ∧
      C≠[] ∧ exitCarry C.reverse 1=0 ∧ Y=aligned C 0 1 ∧
      phase34AfterCell 18 X=(16::7::C)++[10] ∧
      (12::D)++[4]=phase36Scan Y 1 ((15+exitCarry Y.reverse 0)%10) := by
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSource : (b+exitCarry C.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hb9 : b≤9 := by omega
    have hb6 : 6≤b := (phase34_sixteen_following_lower X C b hX h34).2
    let v := (b+1)%10+(b+exitCarry C.reverse 1)%10
    let Y := aligned C ((b+1)/10) 1
    have hHshape : H=v::Y := by
      simpa only [aligned_cons,v,Y] using hHword
    have hv18 : v≤18 := hH v (by rw [hHshape]; exact List.mem_cons_self)
    have hY : bounded Y := fun x hx => hH x
      (by rw [hHshape]; exact List.mem_cons_of_mem v hx)
    have hs : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hq : (v+exitCarry Y.reverse 0)/10≤1 := by omega
    have hpad : (13+(v+exitCarry Y.reverse 0)/10)%10=
        3+(v+exitCarry Y.reverse 0)/10 := by omega
    have hHead : (v+1)%10+(13+(v+exitCarry Y.reverse 0)/10)%10=10 := by
      simpa only [List.cons_append,hHshape,phase36_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry] using
          (congrArg (fun L : List Nat => L.headD 0) h36).symm
    rw [hpad] at hHead
    have hb8 : b≤8 := by
      by_cases hn : b=9
      · have hr0 : exitCarry C.reverse 1=0 := by omega
        have hv9 : v=9 := by
          simp only [v,hn,hr0,Nat.reduceAdd,Nat.reduceMod]
        rw [hv9] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
        have hq9 : (9+exitCarry Y.reverse 0)/10≤1 := by omega
        omega
      · omega
    have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
    have hmr : (b+exitCarry C.reverse 1)%10=b+exitCarry C.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hv : v=2*b+1+exitCarry C.reverse 1 := by
      simp only [v,hm,hmr]
      omega
    have hqCases : (v+exitCarry Y.reverse 0)/10=0 ∨
        (v+exitCarry Y.reverse 0)/10=1 := by omega
    have hFixed : b=7 ∧ exitCarry C.reverse 1=0 ∧ v=15 := by
      rcases hqCases with h0 | h1
      · have hv6 : v=6 := by omega
        omega
      · have hv15 : v=15 := by omega
        exact ⟨by omega,by omega,hv15⟩
    obtain ⟨hb7,hCr,hv15⟩ := hFixed
    have hCne : C≠[] := by
      intro hn
      have hbad : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hCr
      omega
    have hYword : Y=aligned C 0 1 := by
      simp only [Y,hb7,Nat.reduceAdd,Nat.reduceDiv]
    have hH15 : H=15::Y := by simpa only [hv15] using hHshape
    have h34new : phase34AfterCell 18 X=(16::7::C)++[10] := by
      simpa only [hb7] using h34
    have h36tail : (12::D)++[4]=
        phase36Scan Y 1 ((15+exitCarry Y.reverse 0)%10) := by
      simpa only [hH15,phase36_scan_cons,List.cons_append,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv] using congrArg List.tail h36
    exact ⟨C,Y,by simpa only [hb7],hH15,hC,hY,hCne,hCr,hYword,h34new,h36tail⟩

theorem phase36_zero_aligned_twelve_sources
    (C Y D : List Nat) (hC : bounded C) (hY : bounded Y)
    (hCne : C≠[]) (hCr : exitCarry C.reverse 1=0)
    (hYword : Y=aligned C 0 1)
    (h36 : (12::D)++[4]=phase36Scan Y 1 ((15+exitCarry Y.reverse 0)%10)) :
    ∃ c w E Z, C=c::E ∧ Y=w::Z ∧ bounded E ∧ bounded Z ∧
      Z=aligned E 0 1 ∧
      ((c=3 ∧ w=6 ∧ exitCarry E.reverse 1=0) ∨
       (c=7 ∧ w=15 ∧ exitCarry E.reverse 1=1)) ∧
      D++[4]=phase36Scan Z ((w+1)/10) ((w+exitCarry Z.reverse 0)%10) := by
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c E =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hE : bounded E := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hSource : (c+exitCarry E.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hc9 : c≤9 := by omega
    let w := c%10+(c+exitCarry E.reverse 1)%10
    let Z := aligned E (c/10) 1
    have hYshape : Y=w::Z := by
      simpa only [aligned_cons,Nat.add_zero,w,Z] using hYword
    have hw : w≤18 := hY w (by rw [hYshape]; exact List.mem_cons_self)
    have hZ : bounded Z := fun x hx => hY x
      (by rw [hYshape]; exact List.mem_cons_of_mem w hx)
    have hs : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
    have hm : c%10=c := Nat.mod_eq_of_lt (by omega)
    have hmr : (c+exitCarry E.reverse 1)%10=c+exitCarry E.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hLinear : w=2*c+exitCarry E.reverse 1 := by
      simp only [w,hm,hmr]
      omega
    have hq : (w+exitCarry Z.reverse 0)/10≤1 := by omega
    have hpad : (15+(w+exitCarry Z.reverse 0)/10)%10=
        5+(w+exitCarry Z.reverse 0)/10 := by omega
    have hHead : (w+1)%10+(15+(w+exitCarry Z.reverse 0)/10)%10=12 := by
      simpa only [List.cons_append,hYshape,phase36_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry] using
          (congrArg (fun L : List Nat => L.headD 0) h36).symm
    rw [hpad] at hHead
    have hqCases : (w+exitCarry Z.reverse 0)/10=0 ∨
        (w+exitCarry Z.reverse 0)/10=1 := by omega
    have hRows : (c=3 ∧ w=6 ∧ exitCarry E.reverse 1=0) ∨
        (c=7 ∧ w=15 ∧ exitCarry E.reverse 1=1) := by
      rcases hqCases with h0 | h1
      · have hw6 : w=6 := by omega
        left; exact ⟨by omega,hw6,by omega⟩
      · have hw15 : w=15 := by omega
        right; exact ⟨by omega,hw15,by omega⟩
    have hZword : Z=aligned E 0 1 := by
      have hcq : c/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [Z,hcq]
    have hTail : D++[4]=
        phase36Scan Z ((w+1)/10) ((w+exitCarry Z.reverse 0)%10) := by
      simpa only [hYshape,phase36_scan_cons,List.cons_append,List.tail_cons]
        using congrArg List.tail h36
    exact ⟨c,w,E,Z,rfl,hYshape,hE,hZ,hZword,hRows,hTail⟩

#print axioms phase34_phase36_sixteen_ten_sources
#print axioms phase36_zero_aligned_twelve_sources

end PhaseThirtyFourThirtySixSixteenTenTwelveSources
end UniformCapLeftTailDynamics
