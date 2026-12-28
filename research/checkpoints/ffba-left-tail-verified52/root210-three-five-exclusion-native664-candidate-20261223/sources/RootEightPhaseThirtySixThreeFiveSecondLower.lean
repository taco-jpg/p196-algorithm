import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeSevenSources

/-! Same-word phase36 output3,5 forces its aligned predecessor to start9
and then a coefficient at least12. The full terminal4 equation remains.
SOURCE_ONLY: independent review and native compilation are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFourThirtySixThreeSevenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThreeFiveSecondLower

private theorem aligned_high_five_second_lower
    (b r v s : Nat) (hb : b≤18) (hr : r≤1) (hv : v≤18) (hs : s≤1)
    (hSource : (b+r)/10=1)
    (hAligned : v=(b+1)%10+(b+r)%10)
    (hCell : v%10+(v+s)/10=5) : 12≤b := by
  have hChoices : v=5 ∨ v=14 := by omega
  rcases hChoices with h5 | h14 <;> omega

theorem phase36_three_five_aligned_second_lower
    (A G D : List Nat) (hA : bounded A) (hAne : A≠[])
    (hG : bounded G) (hAf : exitCarry A 1=1)
    (hAr : exitCarry A.reverse 1=1) (hGword : G=aligned A 1 1)
    (hcut : (3::5::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    G=aligned A 1 1 ∧
    (3::5::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) ∧
    ∃ b C, A=9::b::C ∧ bounded C ∧ 12≤b ∧ b≤18 := by
  obtain ⟨a,B,g,H,hAshape,hGshape,hB,hBne,hH,hHne,hHword,hBf,hRows,hcutH⟩ :=
    phase36_aligned_three_seven_sources A G (5::D) 3
      hA hAne hG hAf hAr hGword (Or.inl rfl) hcut
  have hFirst : a=9 ∧ exitCarry B.reverse 1=1 ∧ g=0 := by
    rcases hRows with h3 | h7 | h7
    · exact ⟨h3.2.1,h3.2.2.1,h3.2.2.2⟩
    · exact False.elim ((by decide : ¬(3:Nat)=7) h7.1)
    · exact False.elim ((by decide : ¬(3:Nat)=7) h7.1)
  have hHr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hHcut : (5::D)++[4]=phase36Scan H 0 (exitCarry H.reverse 0) := by
    simpa only [hFirst.2.2,Nat.reduceDiv,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : exitCarry H.reverse 0<10)] using hcutH
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hC : bounded C := fun x hx =>
    hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have hrC : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let v := (b+1)%10+(b+exitCarry C.reverse 1)%10
  let J := aligned C ((b+1)/10) 1
  have hHshape : H=v::J := by
    simpa only [hBshape,aligned_cons,v,J] using hHword
  have hv : v≤18 := hH v (by rw [hHshape]; exact List.mem_cons_self)
  have hJ : bounded J := fun x hx =>
    hH x (by rw [hHshape]; exact List.mem_cons_of_mem v hx)
  have hrJ : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hSource : (b+exitCarry C.reverse 1)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hFirst.2.1
  have hCell : v%10+(v+exitCarry J.reverse 0)/10=5 := by
    simpa only [List.cons_append,hHshape,phase36_scan_cons,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry]
      using (congrArg (fun L : List Nat => L.headD 0) hHcut).symm
  have hbLower := aligned_high_five_second_lower b (exitCarry C.reverse 1)
    v (exitCarry J.reverse 0) hb hrC hv hrJ hSource rfl hCell
  have hAfull : A=9::b::C := by
    simpa only [hFirst.1,hBshape] using hAshape
  exact ⟨hGword,hcut,b,C,hAfull,hC,hbLower,hb⟩

#print axioms phase36_three_five_aligned_second_lower

end PhaseThirtySixThreeFiveSecondLower
end UniformCapLeftTailDynamics
