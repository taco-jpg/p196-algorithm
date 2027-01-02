import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! A one-below-base output forces source9 and the complete residual
low1/pad9 scan. The phase20 specialization keeps the same predecessor
and terminal16. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseTwentySevenTenTwoCellBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySevenTenFiveDeficit

macro "deficit_scan_nonterminal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_nonterminal_step))

private theorem deficit_one_cell
    (a i r p b : Nat) (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hb : 0<b) (hstate : p+i=b+(a+r)/10)
    (hhead : b-1=(a+i)%10+p) :
    a=9 ∧ i=1 ∧ r=0 ∧ p=b-1 := by
  have hp : p≤b-1 := by omega
  have hiOne : i=1 := by omega
  have hquot : (a+r)/10=0 := by omega
  have hpExact : p=b-1 := by omega
  have hmod : (a+i)%10=0 := by omega
  have haNine : a=9 := by omega
  have hrZero : r=0 := by omega
  exact ⟨haNine,hiOne,hrZero,hpExact⟩

theorem scan_deficit_one_step
    (F Z : List Nat) (i p b : Nat)
    (hF : bounded F) (hi : i≤1) (hZ : Z≠[]) (hb : 0<b)
    (hstate : p+i=b+exitCarry F.reverse 0)
    (hmap : phase38Scan F i p=(b-1)::Z) :
    ∃ A, F=9::A ∧ bounded A ∧ i=1 ∧ p=b-1 ∧
      exitCarry A.reverse 0=0 ∧ Z=phase38Scan A 1 9 := by
  obtain ⟨a,A,hFshape,ha,hA,hnext,hr,hhead,hcut⟩ :=
    deficit_scan_nonterminal_step F Z i p (b-1) hF hi hZ hmap
  have hs : p+i=b+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hFshape,List.reverse_cons,exit_append,exitCarry] using hstate
  have hcell := deficit_one_cell a i (exitCarry A.reverse 0) p b
    ha hi hr hb hs hhead
  rcases hcell with ⟨haNine,hiOne,hrZero,hpExact⟩
  have htail : Z=phase38Scan A 1 9 := by
    simpa only [haNine,hiOne,hrZero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hcut
  have hF9 : F=9::A := by simpa only [haNine] using hFshape
  exact ⟨A,hF9,hA,hiOne,hpExact,hrZero,htail⟩

theorem phase20_seven_ten_seven_ten_five_complete_cut
    (W B : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::7::10::5::B)++[16]) :
    phase20Prefix W=(7::10::7::10::5::B)++[16] ∧
      ∃ F A i p, bounded F ∧ bounded A ∧ F=9::A ∧ i=1 ∧ p=5 ∧
        exitCarry A.reverse 0=0 ∧
        p+i=6+exitCarry F.reverse 0 ∧
        (5::B)++[16]=phase38Scan F i p ∧
        B++[16]=phase38Scan A 1 9 := by
  obtain ⟨_,F,i,p,hF,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W (5::B) 7 10 hW
      (by decide) (by decide) (by decide) (by decide) h20
  have hstate : p+i=6+exitCarry F.reverse 0 := by
    simpa only [Nat.reduceSub,Nat.reduceAdd] using hs
  have hscan : phase38Scan F i p=(6-1)::(B++[16]) := by
    simpa only [List.cons_append,Nat.reduceSub] using hm.symm
  have hZ : B++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨A,hFshape,hA,hiOne,hpFive,hAr,hcut⟩ :=
    scan_deficit_one_step F (B++[16]) i p 6 hF hi hZ (by decide) hstate hscan
  have hp : p=5 := by simpa only [Nat.reduceSub] using hpFive
  exact ⟨h20,F,A,i,p,hF,hA,hFshape,hiOne,hp,hAr,hstate,hm,hcut⟩

theorem phase20_seven_ten_seven_ten_five_following_lower
    (W B : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::7::10::5::B)++[16]) :
    9≤(B++[16]).headD 0 := by
  obtain ⟨_,F,A,i,p,_,_,_,_,_,_,_,_,hcut⟩ :=
    phase20_seven_ten_seven_ten_five_complete_cut W B hW h20
  have hLower := o17_scan_head_lower A 1 9
  simpa only [←hcut] using hLower

#print axioms scan_deficit_one_step
#print axioms phase20_seven_ten_seven_ten_five_complete_cut
#print axioms phase20_seven_ten_seven_ten_five_following_lower
end PhaseTwentySevenTenFiveDeficit
end UniformCapLeftTailDynamics
