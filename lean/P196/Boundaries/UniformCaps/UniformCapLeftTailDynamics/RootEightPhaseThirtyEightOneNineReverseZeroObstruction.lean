import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction

/-! A complete low1/pad9 phase38 image cannot have reverse outlet0 at
inlet1 when its same bounded source has reverse outlet0 at inlet0.
Each nonterminal step reuses the existing deficit-one theorem.
The terminal16 specialization retains the exact same words and ports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentySevenTenFiveDeficit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyEightOneNineReverseZeroObstruction

theorem phase38_one_nine_reverse_zero_impossible (A : List Nat) :
    bounded A → exitCarry A.reverse 0=0 →
    exitCarry (phase38Scan A 1 9).reverse 1=0 → False := by
  induction A with
  | nil =>
    intro hA hIn hOut
    have hbad : (1:Nat)=0 := by
      simpa only [phase38Scan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.reverse_cons,
        List.cons_append,Nat.reduceAdd,Nat.reduceDiv] using hOut
    exact (by decide : (1:Nat)≠0) hbad
  | cons a A ih =>
    intro hSource hIn hOut
    have hA : bounded A := fun x hx => hSource x (List.mem_cons_of_mem a hx)
    let Z := phase38Scan A ((a+1)/10) ((a+exitCarry A.reverse 0)%10)
    have hword : phase38Scan (a::A) 1 9=((a+1)%10+9)::Z :=
      phase38_scan_cons a A 1 9
    have hOutput : ((a+1)%10+9+exitCarry Z.reverse 1)/10=0 := by
      simpa only [hword,List.reverse_cons,exit_append,exitCarry] using hOut
    have hNine : (a+1)%10+9=9 := by omega
    have hTailReverse : exitCarry Z.reverse 1=0 := by omega
    have hZne : Z≠[] := by
      intro hz
      have hlen := congrArg List.length hz
      simp only [Z,phase38_scan_length,List.length_nil] at hlen
      omega
    have hstate : 9+1=10+exitCarry (a::A).reverse 0 := by
      simpa only [hIn,Nat.reduceAdd]
    have hmap : phase38Scan (a::A) 1 9=(10-1)::Z := by
      simpa only [hNine,Nat.reduceSub] using hword
    obtain ⟨B,hShape,hB,hi,hp,hBr,hCut⟩ :=
      scan_deficit_one_step (a::A) Z 1 9 10 hSource (by decide)
        hZne (by decide) hstate hmap
    have hAB : A=B := (List.cons.inj hShape).2
    have hSourceTail : exitCarry A.reverse 0=0 := by
      simpa only [←hAB] using hBr
    have hScanTail : Z=phase38Scan A 1 9 := by
      simpa only [←hAB] using hCut
    have hImageTail : exitCarry (phase38Scan A 1 9).reverse 1=0 := by
      simpa only [hScanTail] using hTailReverse
    exact ih hA hSourceTail hImageTail

theorem phase38_one_nine_terminal_sixteen_reverse_zero_impossible
    (A R : List Nat) (hA : bounded A)
    (hAr : exitCarry A.reverse 0=0) (hRr : exitCarry R.reverse 1=0)
    (hmap : R++[16]=phase38Scan A 1 9) : False := by
  have hPadReverse : exitCarry (R++[16]).reverse 1=0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
      using hRr
  have hImage : exitCarry (phase38Scan A 1 9).reverse 1=0 := by
    simpa only [hmap] using hPadReverse
  exact phase38_one_nine_reverse_zero_impossible A hA hAr hImage

#print axioms phase38_one_nine_reverse_zero_impossible
#print axioms phase38_one_nine_terminal_sixteen_reverse_zero_impossible
end PhaseThirtyEightOneNineReverseZeroObstruction
end UniformCapLeftTailDynamics
