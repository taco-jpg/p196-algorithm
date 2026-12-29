import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenNextTenFifteenSources
import Lean.PrivateName

/-! The shared seventh/eighth pairs retain the SAME whole terminal4 map.
The existing seventh coefficient supplier and excess/deficit scalar
contracts fix both source cells, their true inlet and reflected port.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourSevenNextTenFifteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "seven_pairs_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))
macro "seven_pairs_deficit_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
    `UniformCapLeftTailDynamics.PhaseTwentySevenTenFiveDeficit.deficit_one_cell))

namespace PhaseTwentyFourSevenPairsSources

private theorem padded_nonterminal_cut
    (F Z : List Nat) (i j p t y : Nat)
    (hF : bounded F) (hi : i≤1) (hZ : Z≠[])
    (hmap : y::Z=paddedScan F i j p t) :
    ∃ a A, F=a::A ∧ bounded A ∧ a≤18 ∧ (a+i)/10≤1 ∧
      y=(a+i)%10+p ∧
      Z=paddedScan A ((a+i)/10) j ((a+exitCarry A.reverse j)%10) t := by
  cases F with
  | nil =>
    have hnil : Z=[] := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons]
        using congrArg List.tail hmap
    exact False.elim (hZ hnil)
  | cons a A =>
    have ha : a≤18 := hF a List.mem_cons_self
    have hA : bounded A := fun x hx => hF x (List.mem_cons_of_mem a hx)
    have hiNext : (a+i)/10≤1 := by omega
    have hc := hmap
    rw [padded_scan_cons] at hc
    exact ⟨a,A,rfl,hA,ha,hiNext,(List.cons.inj hc).1,(List.cons.inj hc).2⟩

theorem phase24_ten_thirteen_complete_sources
    (F Z : List Nat) (i : Nat) (hF : bounded F) (hi : i≤1)
    (hscan : (10::13::Z)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2) :
    (10::13::Z)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2 ∧
      ∃ A, bounded A ∧ F=3::9::A ∧ exitCarry A.reverse 0=1 ∧
        Z++[4]=paddedScan A 0 0 0 2 := by
  obtain ⟨_,f,H,hFshape,hH,hf,hcut,hRows⟩ :=
    phase24_seventh_image_sources F (13::Z) i 10 hF hi (Or.inl rfl) hscan
  have hfRows : f=3 ∨ f=12 := by
    rcases hRows with h10|h15
    · exact h10.2.1
    · exact False.elim ((by decide : (10:Nat)≠15) h15.1)
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hState : (f+exitCarry H.reverse 0)%10+(f+i)/10=
      3+exitCarry H.reverse 0 := by
    rcases hfRows with hf3|hf12 <;> omega
  have hiNext : (f+i)/10≤1 := by omega
  have hZne : Z++[4]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hcutCons : 13::(Z++[4])=
      paddedScan H ((f+i)/10) 0 ((f+exitCarry H.reverse 0)%10) 2 := by
    simpa only [List.cons_append] using hcut
  obtain ⟨a,A,hHshape,hA,ha,_,hhead,hafter⟩ :=
    padded_nonterminal_cut H (Z++[4]) ((f+i)/10) 0
      ((f+exitCarry H.reverse 0)%10) 2 13 hH hiNext hZne hcutCons
  have hAr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hs : (f+exitCarry H.reverse 0)%10+(f+i)/10=
      3+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hState
  have hc := seven_pairs_excess_cell a ((f+i)/10) (exitCarry A.reverse 0)
    ((f+exitCarry H.reverse 0)%10) 3 ha hiNext hAr hs
    (by simpa only [Nat.reduceAdd] using hhead.symm)
  have hf3 : f=3 := by
    rcases hfRows with hf3|hf12
    · exact hf3
    · have hbad : (1:Nat)=0 := by
        have hdiv : (f+i)/10=1 := by omega
        exact hdiv.symm.trans hc.2.1
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
  have hFword : F=3::9::A := by
    simpa only [hf3,hHshape,hc.1] using hFshape
  have hFinal : Z++[4]=paddedScan A 0 0 0 2 := by
    simpa only [hc.1,hc.2.1,hc.2.2,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hafter
  exact ⟨hscan,A,hA,hFword,hc.2.2,hFinal⟩

theorem phase24_fifteen_seven_complete_sources
    (F Z : List Nat) (i : Nat) (hF : bounded F) (hi : i≤1)
    (hscan : (15::7::Z)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2) :
    (15::7::Z)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2 ∧
      ∃ A, bounded A ∧ F=17::9::A ∧ exitCarry A.reverse 0=0 ∧
        Z++[4]=paddedScan A 1 0 9 2 := by
  obtain ⟨_,f,H,hFshape,hH,hf,hcut,hRows⟩ :=
    phase24_seventh_image_sources F (7::Z) i 15 hF hi (Or.inr rfl) hscan
  have hfRows : f=8 ∨ f=17 := by
    rcases hRows with h10|h15
    · exact False.elim ((by decide : (15:Nat)≠10) h10.1)
    · exact h15.2.1
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hState : (f+exitCarry H.reverse 0)%10+(f+i)/10=
      8+exitCarry H.reverse 0 := by
    rcases hfRows with hf8|hf17 <;> omega
  have hiNext : (f+i)/10≤1 := by omega
  have hZne : Z++[4]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hcutCons : 7::(Z++[4])=
      paddedScan H ((f+i)/10) 0 ((f+exitCarry H.reverse 0)%10) 2 := by
    simpa only [List.cons_append] using hcut
  obtain ⟨a,A,hHshape,hA,ha,_,hhead,hafter⟩ :=
    padded_nonterminal_cut H (Z++[4]) ((f+i)/10) 0
      ((f+exitCarry H.reverse 0)%10) 2 7 hH hiNext hZne hcutCons
  have hAr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hs : (f+exitCarry H.reverse 0)%10+(f+i)/10=
      8+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hState
  have hc := seven_pairs_deficit_cell a ((f+i)/10) (exitCarry A.reverse 0)
    ((f+exitCarry H.reverse 0)%10) 8 ha hiNext hAr (by decide) hs
    (by simpa only [Nat.reduceSub] using hhead)
  have hf17 : f=17 := by
    rcases hfRows with hf8|hf17
    · have hbad : (0:Nat)=1 := by
        have hdiv : (f+i)/10=0 := by omega
        exact hdiv.symm.trans hc.2.1
      exact False.elim ((by decide : (0:Nat)≠1) hbad)
    · exact hf17
  have hFword : F=17::9::A := by
    simpa only [hf17,hHshape,hc.1] using hFshape
  have hFinal : Z++[4]=paddedScan A 1 0 9 2 := by
    simpa only [hc.1,hc.2.1,hc.2.2.1,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hafter
  exact ⟨hscan,A,hA,hFword,hc.2.2.1,hFinal⟩

#print axioms padded_nonterminal_cut
#print axioms phase24_ten_thirteen_complete_sources
#print axioms phase24_fifteen_seven_complete_sources
end PhaseTwentyFourSevenPairsSources
end UniformCapLeftTailDynamics
