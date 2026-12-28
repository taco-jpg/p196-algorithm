import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenFourteenSevenUpper

/-! SAME earlier-source11 selection for the c7 branch.
Both complete maps and correlated suffix exits are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
open PhaseThirtyTwoSeventeenFourteenSevenUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyTwoThirtyFourSevenSixSevenElevenSources

theorem seven_residual_source_eleven
    (B F E : List Nat) (hB : bounded B) (hF : bounded F) (hE : bounded E)
    (hEne : E≠[]) (hBr : exitCarry B.reverse 1=1)
    (hEr : exitCarry E.reverse 1=1) (hUpper : B.headD 0≤11)
    (hFword : F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hMap : paddedScan F 1 1 ((16+exitCarry F.reverse 1)%10) 4=E++[10]) :
    paddedScan F 1 1 ((16+exitCarry F.reverse 1)%10) 4=E++[10] ∧
    ∃ (C G H : List Nat) (e : Nat),
      B=11::C ∧ F=(2+exitCarry C.reverse 1)::G ∧ E=e::H ∧
      bounded C ∧ bounded G ∧ bounded H ∧ G=N152CarrySeparation.NeutralRunInverse.aligned C 1 1 ∧
      ((e=9 ∧ exitCarry C.reverse 1=0 ∧ exitCarry H.reverse 1=1) ∨
       (e=10 ∧ exitCarry C.reverse 1=1)) ∧
      paddedScan G 0 1 ((2+exitCarry C.reverse 1+exitCarry G.reverse 1)%10) 4=
        H++[10] := by
  refine ⟨hMap,?_⟩
  obtain ⟨e,H,rfl⟩ := List.exists_cons_of_ne_nil hEne
  have hH : bounded H := fun x hx => hE x (List.mem_cons_of_mem e hx)
  have hHr : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hEr' : (e+exitCarry H.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
  have he9 : 9≤e := by omega
  cases B with
  | nil =>
    have hFempty : F=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hFword
    have hLen := congrArg List.length hMap
    simp only [hFempty,padded_scan_length,List.length_nil,List.length_cons,
      List.length_append] at hLen
    omega
  | cons b C =>
    have hb11 : b≤11 := by simpa only [List.headD_cons] using hUpper
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hBr' : (b+exitCarry C.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    let f := b%10+(b+exitCarry C.reverse 1)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned C (b/10) 1
    have hFshape : F=f::G := by
      simpa only [aligned_cons,Nat.add_zero,f,G] using hFword
    have hG : bounded G := fun x hx => hF x
      (by rw [hFshape]; exact List.mem_cons_of_mem f hx)
    have hs : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hfEq : f=b%10+(b+exitCarry C.reverse 1)%10 := rfl
    have hHead : e=(f+1)%10+((16+(f+exitCarry G.reverse 1)/10)%10) := by
      simpa only [hFshape,padded_scan_cons,List.cons_append,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry] using
          (congrArg (fun X : List Nat => X.headD 0) hMap).symm
    have hb : b=11 := by omega
    have hf : f=2+exitCarry C.reverse 1 := by omega
    have he : e=9+exitCarry C.reverse 1 := by omega
    have hGword : G=N152CarrySeparation.NeutralRunInverse.aligned C 1 1 := by
      simp only [G,hb,Nat.reduceDiv]
    have hfq : (f+1)/10=0 := by omega
    have hTail : paddedScan G 0 1 ((f+exitCarry G.reverse 1)%10) 4=H++[10] := by
      simpa only [hFshape,padded_scan_cons,List.cons_append,List.tail_cons,hfq]
        using congrArg List.tail hMap
    have hBits : exitCarry C.reverse 1=0 ∨ exitCarry C.reverse 1=1 := by omega
    have hRows : (e=9 ∧ exitCarry C.reverse 1=0 ∧ exitCarry H.reverse 1=1) ∨
        (e=10 ∧ exitCarry C.reverse 1=1) := by
      rcases hBits with h0 | h1
      · exact Or.inl ⟨by omega,h0,by omega⟩
      · exact Or.inr ⟨by omega,h1⟩
    refine ⟨C,G,H,e,?_,?_,rfl,hC,hG,hH,hGword,hRows,?_⟩
    · simpa only [hb]
    · simpa only [hf] using hFshape
    · simpa only [hf] using hTail

#print axioms seven_residual_source_eleven

end PhaseThirtyTwoThirtyFourSevenSixSevenElevenSources
end UniformCapLeftTailDynamics
