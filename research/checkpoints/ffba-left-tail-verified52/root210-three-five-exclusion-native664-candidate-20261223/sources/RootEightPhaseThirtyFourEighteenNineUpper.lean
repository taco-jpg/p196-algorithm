import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! A complete phase34 terminal10 map after output9 has next coefficient at most10.
The true next forward inlet is (g+1)/10, including the source9 boundary.
The original word equality and every empty-source/final-pad case are retained.
Source-only until independent review and native compilation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "eighteen_nine_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))

namespace PhaseThirtyFourEighteenNineUpper

theorem phase34_eighteen_nine_following_upper
    (H C : List Nat) (b : Nat) (hH : bounded H)
    (hmap : phase34AfterCell 18 H=(9::b::C)++[10]) :
    phase34AfterCell 18 H=(9::b::C)++[10] ∧ b≤10 := by
  refine ⟨hmap,?_⟩
  cases H with
  | nil =>
    have hbad : (14:Nat)=9 := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons,Nat.reduceDiv,Nat.reduceAdd,
        Nat.reduceMod] using
        congrArg (fun X : List Nat => X.headD 0) hmap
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
        (8+(g+exitCarry A.reverse 1)/10) 4=9::((b::C)++[10]) := by
      simpa only [List.cons_append] using hScan.symm.trans hmap
    have hCells := List.cons.inj
      ((padded_scan_cons g A 1 1
        (8+(g+exitCarry A.reverse 1)/10) 4).symm.trans hFull)
    have hState := eighteen_nine_normal_cell g 1 (exitCarry A.reverse 1)
      (8+(g+exitCarry A.reverse 1)/10) 9 9 hg (by decide) hs
      (by omega) hCells.1 (by decide) (by decide)
    have hNext : (g+exitCarry A.reverse 1)%10+(g+1)/10=
        exitCarry A.reverse 1 := by
      simpa only [Nat.reduceSub,Nat.zero_add] using hState
    have hSmall : (g+exitCarry A.reverse 1)%10+(g+1)/10≤1 := by omega
    cases A with
    | nil =>
      have hLast := congrArg (fun X : List Nat => X.headD 0) hCells.2
      simp only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons] at hLast
      simp only [List.reverse_nil,exitCarry] at hSmall
      omega
    | cons a A =>
      have hHead : (a+(g+1)/10)%10+
          (g+exitCarry (a::A).reverse 1)%10=b := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hCells.2
      have hDigit : (a+(g+1)/10)%10<10 := Nat.mod_lt _ (by decide)
      omega

#print axioms phase34_eighteen_nine_following_upper

end PhaseThirtyFourEighteenNineUpper
end UniformCapLeftTailDynamics
