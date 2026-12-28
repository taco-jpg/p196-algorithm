import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
import Lean.PrivateName

/-! A full phase34/36/38 contradiction for the actual K10 output8
and phase35 source11 alternative. All three terminal-bearing maps
keep the same bounded source words. Source-only; native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "eleven_eight34_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))
macro "eleven_eight_aligned_linear" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.aligned_terminal_linear))

namespace PhaseThirtyFourThirtyEightElevenEightObstruction

theorem phase34_eighteen_normal_following_upper
    (H C : List Nat) (a b : Nat) (hH : bounded H)
    (ha9 : 9≤a) (ha18 : a≤18)
    (hmap : phase34AfterCell 18 H=(a::b::C)++[10]) :
    phase34AfterCell 18 H=(a::b::C)++[10] ∧ b≤a+1 := by
  refine ⟨hmap,?_⟩
  cases H with
  | nil =>
    have hbad : ([] : List Nat)=(b::C)++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.tail_cons] using congrArg List.tail hmap
    have hlen := congrArg List.length hbad
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  | cons g A =>
    have hg : g≤18 := hH g List.mem_cons_self
    have hA : bounded A := fun x hx => hH x (List.mem_cons_of_mem g hx)
    have hs : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hq : (g+exitCarry A.reverse 1)/10≤1 := by omega
    have hpad : (18+(g+exitCarry A.reverse 1)/10)%10=
        8+(g+exitCarry A.reverse 1)/10 := by omega
    have hScan : phase34AfterCell 18 (g::A)=
        paddedScan (g::A) 1 1 (8+(g+exitCarry A.reverse 1)/10) 4 := by
      simp only [phase34AfterCell,paddedScan,Nat.reduceDiv,
        List.reverse_cons,exit_append,exitCarry,hpad]
    have hFull : paddedScan (g::A) 1 1
        (8+(g+exitCarry A.reverse 1)/10) 4=a::((b::C)++[10]) := by
      simpa only [List.cons_append] using hScan.symm.trans hmap
    have hCells := List.cons.inj
      ((padded_scan_cons g A 1 1
        (8+(g+exitCarry A.reverse 1)/10) 4).symm.trans hFull)
    have hNext := eleven_eight34_normal_cell g 1 (exitCarry A.reverse 1)
      (8+(g+exitCarry A.reverse 1)/10) 9 a hg (by decide) hs
      (by omega) hCells.1 ha9 (by omega)
    cases A with
    | nil =>
      have hLast := congrArg (fun X : List Nat => X.headD 0) hCells.2
      simp only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons] at hLast
      simp only [List.reverse_nil,exitCarry] at hNext
      omega
    | cons x A =>
      have hHead : (x+(g+1)/10)%10+
          (g+exitCarry (x::A).reverse 1)%10=b := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hCells.2
      have hDigit : (x+(g+1)/10)%10<10 := Nat.mod_lt _ (by decide)
      omega

theorem phase34_eleven_phase36_following_upper
    (X B H D : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hBne : B≠[]) (hDne : D≠[])
    (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (h34 : phase34AfterCell 18 X=(11::B)++[10])
    (h36 : D++[4]=phase36Scan H 0 ((4+exitCarry H.reverse 0)%10)) :
    phase34AfterCell 18 X=(11::B)++[10] ∧
      D++[4]=phase36Scan H 0 ((4+exitCarry H.reverse 0)%10) ∧
      D.headD 0≤10 := by
  refine ⟨h34,h36,?_⟩
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hb12 : b≤12 := by
      have hu := (phase34_eighteen_normal_following_upper X C 11 b hX
        (by decide) (by decide) h34).2
      simpa only [Nat.reduceAdd] using hu
    have hSource : (b+exitCarry C.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    let v := (b+1)%10+(b+exitCarry C.reverse 1)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned C ((b+1)/10) 1
    have hHshape : H=v::Y := by
      simpa only [aligned_cons,v,Y] using hHword
    have hLinear := eleven_eight_aligned_linear b (exitCarry C.reverse 1)
      hb hr hSource
    have hv : v≤6 := by
      rcases hLinear with h9 | hHigh
      · have hz : v=0 := by simpa only [v,Nat.add_comm] using h9.2.2
        omega
      · have he : v=2*b+exitCarry C.reverse 1-19 := by
          simpa only [v,Nat.add_comm] using hHigh.2
        have hb10 := hHigh.1
        omega
    have hY : bounded Y := fun x hx => hH x
      (by rw [hHshape]; exact List.mem_cons_of_mem v hx)
    have hrY : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hHrev : exitCarry H.reverse 0=0 := by
      have hz : (v+exitCarry Y.reverse 0)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hz
    have hMap : D++[4]=phase36Scan H 0 4 := by
      simpa only [hHrev,Nat.reduceAdd,Nat.reduceMod] using h36
    have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d E =>
      have hcell : d=v+4 := by
        simpa only [List.cons_append,hHshape,phase36_scan_cons,
          List.headD_cons,Nat.add_zero,hvm] using
          congrArg (fun Z : List Nat => Z.headD 0) hMap
      simp only [List.headD_cons]
      omega

theorem phase38_eight_high_source_lower
    (D R V : List Nat) (hD : bounded D) (hR : bounded R)
    (hDr : exitCarry D.reverse 0=1)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (hmap : phase38Scan R 1 ((15+exitCarry R.reverse 0)%10)=8::V) :
    11≤D.headD 0 := by
  cases D with
  | nil =>
    have hbad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hDr
    exact False.elim ((by decide : (0:Nat)≠1) hbad)
  | cons d A =>
    have hd : d≤18 := hD d List.mem_cons_self
    have hA : bounded A := fun x hx => hD x (List.mem_cons_of_mem d hx)
    have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hSource : (d+exitCarry A.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
    by_cases hd11 : 11≤d
    · simpa only [List.headD_cons] using hd11
    · have hcases : d=9 ∨ d=10 := by omega
      let v := d%10+(d+exitCarry A.reverse 0)%10
      let Y := N152CarrySeparation.NeutralRunInverse.aligned A (d/10) 0
      have hRshape : R=v::Y := by
        simpa only [aligned_cons,Nat.add_zero,v,Y] using hRword
      have hY : bounded Y := fun x hx => hR x
        (by rw [hRshape]; exact List.mem_cons_of_mem v hx)
      have hq : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      have hHead : (v+1)%10+(15+(v+exitCarry Y.reverse 0)/10)%10=8 := by
        simpa only [hRshape,phase38_scan_cons,List.headD_cons,
          List.reverse_cons,exit_append,exitCarry] using
          congrArg (fun Z : List Nat => Z.headD 0) hmap
      rcases hcases with hd9 | hd10
      · have hr1 : exitCarry A.reverse 0=1 := by omega
        have hv9 : v=9 := by
          simp only [v,hd9,hr1,Nat.reduceAdd,Nat.reduceMod]
        have hq9 : (9+exitCarry Y.reverse 0)/10≤1 := by omega
        have hpad : (15+(9+exitCarry Y.reverse 0)/10)%10=
            5+(9+exitCarry Y.reverse 0)/10 := by omega
        rw [hv9] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod,hpad] at hHead
        omega
      · have hm : (10+exitCarry A.reverse 0)%10=exitCarry A.reverse 0 := by omega
        have hv : v=exitCarry A.reverse 0 := by
          simp only [v,hd10,Nat.reduceMod,hm,Nat.zero_add]
        have hv1 : v≤1 := by omega
        have hzero : (v+exitCarry Y.reverse 0)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        have hmod : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
        rw [hzero,hmod] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
        omega

theorem phase34_phase36_phase38_eleven_eight_impossible
    (X B H D R V : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hD : bounded D) (hR : bounded R) (hBne : B≠[]) (hDne : D≠[])
    (hBr : exitCarry B.reverse 1=1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hDr : exitCarry D.reverse 0=1)
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned D 0 0)
    (h34 : phase34AfterCell 18 X=(11::B)++[10])
    (h36 : D++[4]=phase36Scan H 0 ((4+exitCarry H.reverse 0)%10))
    (h38 : phase38Scan R 1 ((15+exitCarry R.reverse 0)%10)=8::V) :
    False := by
  have hUpper := (phase34_eleven_phase36_following_upper
    X B H D hX hB hH hBne hDne hBr hHword h34 h36).2.2
  have hLower := phase38_eight_high_source_lower D R V hD hR hDr hRword h38
  omega

#print axioms phase34_eighteen_normal_following_upper
#print axioms phase34_eleven_phase36_following_upper
#print axioms phase38_eight_high_source_lower
#print axioms phase34_phase36_phase38_eleven_eight_impossible

end PhaseThirtyFourThirtyEightElevenEightObstruction
end UniformCapLeftTailDynamics
