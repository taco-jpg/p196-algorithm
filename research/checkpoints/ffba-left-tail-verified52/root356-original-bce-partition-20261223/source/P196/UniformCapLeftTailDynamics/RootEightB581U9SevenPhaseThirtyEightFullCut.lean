import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Five exact cells of the complete phase38 scan.
Y is the arbitrary complete source suffix, including whatever border the
caller actually supplies. No identification with Q38 or its drop5 is made.
The full-source bound excludes g=19. Source and image ports are not identified.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtyEightFullCut

theorem phase38_u9_seven_five_cell_complete_cut
    (Y V : List Nat) (sigma tau rho zeta : Nat)
    (hSigma : sigma≤1) (hTau : tau≤1)
    (hRho : rho≤1) (hZeta : zeta≤1)
    (hSource : bounded
      ([12,12,16,16+sigma,12*(1-sigma)+4*tau+2*rho+zeta]++Y))
    (hV : bounded V)
    (hMap : phase38Scan
      ([12,12,16,16+sigma,12*(1-sigma)+4*tau+2*rho+zeta]++Y) 1
      (7+exitCarry
        ([12,12,16,16+sigma,12*(1-sigma)+4*tau+2*rho+zeta]++Y).reverse 0)=V) :
    let g := 12*(1-sigma)+4*tau+2*rho+zeta
    let nu := exitCarry Y.reverse 0
    let p := 2*(1-sigma)+4*tau+2*rho+zeta+nu
    let d := 10-2*sigma+4*tau+2*rho+zeta
    ∃ T, V=[11,6,10,14+sigma,d]++T ∧
      T=V.drop 5 ∧ V.take 5=[11,6,10,14+sigma,d] ∧
      bounded Y ∧ bounded T ∧ T.length=Y.length+1 ∧ T≠[] ∧
      nu≤1 ∧ g≤18 ∧
      (g+1)/10=1-sigma ∧ (g+nu)/10=1-sigma ∧
      (g+nu)%10=p ∧ (g+1)%10+7=d ∧
      p+(1-sigma)=3*(1-sigma)+4*tau+2*rho+zeta+nu ∧
      phase38Scan Y (1-sigma) p=T := by
  let g := 12*(1-sigma)+4*tau+2*rho+zeta
  let nu := exitCarry Y.reverse 0
  let p := 2*(1-sigma)+4*tau+2*rho+zeta+nu
  let d := 10-2*sigma+4*tau+2*rho+zeta
  have hSource0 : bounded ([12,12,16,16+sigma,g]++Y) := hSource
  have hY : bounded Y := fun a ha =>
    hSource0 a (List.mem_append.mpr (Or.inr ha))
  have hg : g≤18 := hSource0 g
    (List.mem_append.mpr (Or.inl
      (List.mem_cons_of_mem 12 (List.mem_cons_of_mem 12
        (List.mem_cons_of_mem 16 (List.mem_cons_of_mem (16+sigma)
          List.mem_cons_self))))))
  have hNu : nu≤1 := exit_bound Y.reverse 0 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hGDef : g=12*(1-sigma)+4*tau+2*rho+zeta := rfl
  have hPDef : p=2*(1-sigma)+4*tau+2*rho+zeta+nu := rfl
  have hDDef : d=10-2*sigma+4*tau+2*rho+zeta := rfl
  have hComplement : sigma+(1-sigma)=1 := by omega
  have hForward : (g+1)/10=1-sigma := by omega
  have hReflected : (g+nu)/10=1-sigma := by omega
  have hPad : (g+nu)%10=p := by omega
  have hHead : (g+1)%10+7=d := by omega
  have hBalance :
      p+(1-sigma)=3*(1-sigma)+4*tau+2*rho+zeta+nu := by omega
  have hFourthForward : (16+sigma+1)/10=1 := by omega
  have hFourthPad : (16+sigma+(1-sigma))%10=7 := by omega
  have hFourthHead : (16+sigma+1)%10+7=14+sigma := by omega

  have hReverseG : exitCarry (g::Y).reverse 0=1-sigma := by
    simpa only [List.reverse_cons, exit_append, exitCarry, nu] using hReflected
  have hReverseFourth :
      exitCarry ((16+sigma)::g::Y).reverse 0=1 := by
    rw [List.reverse_cons, exit_append]
    change (16+sigma+exitCarry (g::Y).reverse 0)/10=1
    rw [hReverseG]
    omega
  have hReverseThird :
      exitCarry (16::(16+sigma)::g::Y).reverse 0=1 := by
    rw [List.reverse_cons, exit_append]
    change (16+exitCarry ((16+sigma)::g::Y).reverse 0)/10=1
    simp only [hReverseFourth, Nat.reduceAdd, Nat.reduceDiv]
  have hReverseSecond :
      exitCarry (12::16::(16+sigma)::g::Y).reverse 0=1 := by
    rw [List.reverse_cons, exit_append]
    change (12+exitCarry (16::(16+sigma)::g::Y).reverse 0)/10=1
    simp only [hReverseThird, Nat.reduceAdd, Nat.reduceDiv]
  have hReverseFirst :
      exitCarry (12::12::16::(16+sigma)::g::Y).reverse 0=1 := by
    rw [List.reverse_cons, exit_append]
    change (12+exitCarry (12::16::(16+sigma)::g::Y).reverse 0)/10=1
    simp only [hReverseSecond, Nat.reduceAdd, Nat.reduceDiv]

  have hCut1 :
      phase38Scan (12::12::16::(16+sigma)::g::Y) 1 8=
        11::phase38Scan (12::16::(16+sigma)::g::Y) 1 3 := by
    simpa only [hReverseSecond, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (phase38_scan_cons 12 (12::16::(16+sigma)::g::Y) 1 8)
  have hCut2 :
      phase38Scan (12::16::(16+sigma)::g::Y) 1 3=
        6::phase38Scan (16::(16+sigma)::g::Y) 1 3 := by
    simpa only [hReverseThird, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (phase38_scan_cons 12 (16::(16+sigma)::g::Y) 1 3)
  have hCut3 :
      phase38Scan (16::(16+sigma)::g::Y) 1 3=
        10::phase38Scan ((16+sigma)::g::Y) 1 7 := by
    simpa only [hReverseFourth, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (phase38_scan_cons 16 ((16+sigma)::g::Y) 1 3)
  have hCut4 :
      phase38Scan ((16+sigma)::g::Y) 1 7=
        (14+sigma)::phase38Scan (g::Y) 1 7 := by
    simpa only [hReverseG, hFourthHead, hFourthForward, hFourthPad] using
      (phase38_scan_cons (16+sigma) (g::Y) 1 7)
  have hPadActual : (g+exitCarry Y.reverse 0)%10=p := hPad
  have hCut5 :
      phase38Scan (g::Y) 1 7=d::phase38Scan Y (1-sigma) p := by
    simpa only [hHead, hForward, hPadActual] using
      (phase38_scan_cons g Y 1 7)

  let T := phase38Scan Y (1-sigma) p
  have hMap0 :
      phase38Scan ([12,12,16,16+sigma,g]++Y) 1
        (7+exitCarry ([12,12,16,16+sigma,g]++Y).reverse 0)=V := hMap
  have hExpanded :
      phase38Scan ([12,12,16,16+sigma,g]++Y) 1
        (7+exitCarry ([12,12,16,16+sigma,g]++Y).reverse 0)=
        [11,6,10,14+sigma,d]++T := by
    change phase38Scan (12::12::16::(16+sigma)::g::Y) 1
      (7+exitCarry (12::12::16::(16+sigma)::g::Y).reverse 0)=
      [11,6,10,14+sigma,d]++T
    rw [hReverseFirst]
    change phase38Scan (12::12::16::(16+sigma)::g::Y) 1 8=
      [11,6,10,14+sigma,d]++T
    simp only [hCut1, hCut2, hCut3, hCut4, hCut5,
      List.cons_append, List.nil_append, T]
  have hWord : V=[11,6,10,14+sigma,d]++T := hMap0.symm.trans hExpanded
  have hDrop : T=V.drop 5 := (congrArg (fun A : List Nat => A.drop 5) hWord).symm
  have hTake : V.take 5=[11,6,10,14+sigma,d] :=
    congrArg (fun A : List Nat => A.take 5) hWord
  have hT : bounded T := fun a ha => hV a
    (by rw [hWord]; exact List.mem_append.mpr (Or.inr ha))
  have hLength : T.length=Y.length+1 := by
    change (paddedScan Y (1-sigma) 0 p 8).length=Y.length+1
    exact padded_scan_length Y (1-sigma) 0 p 8
  have hTNe : T≠[] := by
    intro hz
    have hl := hLength
    rw [hz] at hl
    simp only [List.length_nil] at hl
    omega
  exact ⟨T, hWord, hDrop, hTake, hY, hT, hLength, hTNe, hNu, hg,
    hForward, hReflected, hPad, hHead, hBalance, rfl⟩

#print axioms phase38_u9_seven_five_cell_complete_cut
end B581U9SevenPhaseThirtyEightFullCut
end UniformCapLeftTailDynamics
