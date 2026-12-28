import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightElevenEightObstruction
import Lean.PrivateName

/-! The equality case of the phase34/36 following-head bound.
The same phase34 outputs11,12 force the next head at most9,
whereas the same aligned phase36 outputs10,12 force it at least12.
Every residual keeps its original terminal10 or terminal4 pad.
SOURCE_ONLY: independent source review and native compilation pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyFourThirtyEightElevenEightObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "eleven_twelve_existing_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))

namespace PhaseThirtyFourThirtySixElevenTenTwelveExclusion

theorem phase34_eleven_twelve_following_upper
    (X C : List Nat) (hX : bounded X)
    (hmap : phase34AfterCell 18 X=(11::12::C)++[10]) :
    phase34AfterCell 18 X=(11::12::C)++[10] ∧ C.headD 0≤9 := by
  refine ⟨hmap,?_⟩
  cases X with
  | nil =>
    have hlen := congrArg List.length hmap
    simp only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons g A =>
    have hg : g≤18 := hX g List.mem_cons_self
    have hA : bounded A := fun x hx => hX x (List.mem_cons_of_mem g hx)
    have hs : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hi : (g+1)/10≤1 := by omega
    have hq : (g+exitCarry A.reverse 1)/10≤1 := by omega
    have hpad : (18+(g+exitCarry A.reverse 1)/10)%10=
        8+(g+exitCarry A.reverse 1)/10 := by omega
    have hScan : phase34AfterCell 18 (g::A)=
        paddedScan (g::A) 1 1 (8+(g+exitCarry A.reverse 1)/10) 4 := by
      simp only [phase34AfterCell,paddedScan,Nat.reduceDiv,
        List.reverse_cons,exit_append,exitCarry,hpad]
    have hFull : paddedScan (g::A) 1 1
        (8+(g+exitCarry A.reverse 1)/10) 4=11::12::(C++[10]) := by
      simpa only [List.cons_append] using hScan.symm.trans hmap
    have hCells := List.cons.inj
      ((padded_scan_cons g A 1 1
        (8+(g+exitCarry A.reverse 1)/10) 4).symm.trans hFull)
    have hNext := eleven_eight34_normal_cell g 1 (exitCarry A.reverse 1)
      (8+(g+exitCarry A.reverse 1)/10) 9 11 hg (by decide) hs
      (by omega) hCells.1 (by decide) (by decide)
    cases A with
    | nil =>
      have hlen := congrArg List.length hCells.2
      simp only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons a B =>
      have ha : a≤18 := hA a List.mem_cons_self
      have hB : bounded B := fun x hx => hA x (List.mem_cons_of_mem a hx)
      have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
      have hSecond := List.cons.inj
        ((padded_scan_cons a B ((g+1)/10) 1
          ((g+exitCarry (a::B).reverse 1)%10) 4).symm.trans hCells.2)
      have hState : (g+exitCarry (a::B).reverse 1)%10+(g+1)/10=
          2+(a+exitCarry B.reverse 1)/10 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,Nat.reduceSub]
          using hNext
      have hFixed := eleven_twelve_existing_excess_cell a ((g+1)/10)
        (exitCarry B.reverse 1) ((g+exitCarry (a::B).reverse 1)%10) 2
        ha hi hr hState (by simpa only [Nat.reduceAdd] using hSecond.1)
      have hTail : paddedScan B 0 1 0 4=C++[10] := by
        simpa only [hFixed.1,hFixed.2.1,hFixed.2.2,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hSecond.2
      have hTop : (paddedScan B 0 1 0 4).headD 0≤9 := by
        cases B with
        | nil => decide
        | cons b E =>
          have hm : b%10<10 := Nat.mod_lt _ (by decide)
          simp only [padded_scan_cons,List.headD_cons,Nat.add_zero]
          omega
      rw [hTail] at hTop
      cases C with
      | nil => decide
      | cons c E =>
        simpa only [List.cons_append,List.headD_cons] using hTop

private theorem aligned_reverse_one_twelve_lower
    (c r w s : Nat) (hc : c≤18) (hr : r≤1) (hs : s≤1)
    (hout : (c+r)/10=1)
    (hword : w=(c+1)%10+(c+r)%10)
    (hhead : w%10+6+(w+s)/10=12) : 12≤c := by
  by_cases hLower : 12≤c
  · exact hLower
  · have hc11 : c≤11 := by omega
    have hLinear := eleven_eight_aligned_linear c r hc hr hout
    have hw4 : w≤4 := by
      rcases hLinear with ⟨hc9,hr1,he⟩ | ⟨hc10,he⟩ <;> omega
    have hm : w%10=w := Nat.mod_eq_of_lt (by omega)
    have hq : (w+s)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq] at hhead
    omega

theorem phase34_phase36_eleven_ten_twelve_impossible
    (X B H D : List Nat)
    (hX : bounded X) (hB : bounded B) (hH : bounded H)
    (hBne : B≠[]) (hBr : exitCarry B.reverse 1=1)
    (hHword : H=aligned B 1 1)
    (h34 : phase34AfterCell 18 X=(11::B)++[10])
    (h36 : (10::12::D)++[4]=
      phase36Scan H 0 ((4+exitCarry H.reverse 0)%10)) : False := by
  cases B with
  | nil => exact hBne rfl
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
    let Y := aligned C ((b+1)/10) 1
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
    have hs : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    have hHrev : exitCarry H.reverse 0=0 := by
      have hz : (v+exitCarry Y.reverse 0)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hz
    have hMap : (10::12::D)++[4]=phase36Scan H 0 4 := by
      simpa only [hHrev,Nat.reduceAdd,Nat.reduceMod] using h36
    have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
    have hv6 : v=6 := by
      have hc := congrArg (fun Z : List Nat => Z.headD 0) hMap
      simp only [List.cons_append,hHshape,phase36_scan_cons,
        List.headD_cons,Nat.add_zero,hvm] at hc
      omega
    have hFixed : b=12 ∧ exitCarry C.reverse 1=1 := by
      rcases hLinear with h9 | hHigh
      · have hz : v=0 := by simpa only [v,Nat.add_comm] using h9.2.2
        omega
      · have he : v=2*b+exitCarry C.reverse 1-19 := by
          simpa only [v,Nat.add_comm] using hHigh.2
        have hb10 := hHigh.1
        constructor <;> omega
    have hYword : Y=aligned C 1 1 := by
      simp only [Y,hFixed.1,Nat.reduceAdd,Nat.reduceDiv]
    have hpad : (6+exitCarry Y.reverse 0)%10=6+exitCarry Y.reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    have hTail : (12::D)++[4]=phase36Scan Y 0 (6+exitCarry Y.reverse 0) := by
      have ht := congrArg List.tail hMap
      simpa only [List.cons_append,hHshape,phase36_scan_cons,List.tail_cons,
        Nat.add_zero,hv6,Nat.reduceDiv,hpad] using ht
    have h34new : phase34AfterCell 18 X=(11::12::C)++[10] := by
      simpa only [hFixed.1] using h34
    have hUpper := (phase34_eleven_twelve_following_upper X C hX h34new).2
    cases C with
    | nil =>
      have hYnil : Y=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hYword
      have hh := congrArg (fun Z : List Nat => Z.headD 0) hTail
      simp only [List.cons_append,hYnil,phase36Scan,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] at hh
      omega
    | cons c E =>
      have hc : c≤18 := hC c List.mem_cons_self
      have hE : bounded E := fun x hx => hC x (List.mem_cons_of_mem c hx)
      have hrE : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
      let w := (c+1)%10+(c+exitCarry E.reverse 1)%10
      let Z := aligned E ((c+1)/10) 1
      have hYshape : Y=w::Z := by
        simpa only [aligned_cons,w,Z] using hYword
      have hZ : bounded Z := fun x hx => hY x
        (by rw [hYshape]; exact List.mem_cons_of_mem w hx)
      have hsZ : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
        (fun x hx => hZ x (List.mem_reverse.mp hx))
      have hCr : (c+exitCarry E.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hFixed.2
      have hHead : w%10+6+(w+exitCarry Z.reverse 0)/10=12 := by
        have hh := congrArg (fun V : List Nat => V.headD 0) hTail
        simpa only [List.cons_append,hYshape,phase36_scan_cons,List.headD_cons,
          Nat.add_zero,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
          using hh.symm
      have hLower := aligned_reverse_one_twelve_lower
        c (exitCarry E.reverse 1) w (exitCarry Z.reverse 0) hc hrE hsZ hCr rfl hHead
      simp only [List.headD_cons] at hUpper
      omega

#print axioms phase34_eleven_twelve_following_upper
#print axioms phase34_phase36_eleven_ten_twelve_impossible

end PhaseThirtyFourThirtySixElevenTenTwelveExclusion
end UniformCapLeftTailDynamics
