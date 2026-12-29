import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The source9 branch peels a second SAME source9. Its five residual
words retain the complete phase20/22/24 state family. This is a raw
word-state closure, not a claim that the shorter words inherit a
ReturningLeftCap parent. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoNineNineResidualSources

private theorem nine_low_following_scalar
    (e q j n : Nat) (he : e≤11) (hq : q≤1) (hn : n≤1)
    (hEq : (e+q)/10=1) (hJ : j=e%10+(e+q)%10)
    (hJq : (j+n)/10=1) :
    e=9 ∧ q=1 ∧ j=9 ∧ n=1 := by
  have he9 : 9≤e := by omega
  by_cases heEq : e=9
  · have hq1 : q=1 := by omega
    have hj9 : j=9 := by
      simpa only [heEq,hq1,Nat.reduceAdd,Nat.reduceMod] using hJ
    exact ⟨heEq,hq1,hj9,by omega⟩
  · have he10 : 10≤e := by omega
    have hm0 : e%10=e-10 := by omega
    have hm1 : (e+q)%10=e+q-10 := by omega
    rw [hm0,hm1] at hJ
    omega

theorem phase20_phase22_phase24_nine_nine_residual_sources
    (E J D G Z : List Nat)
    (hE : bounded E) (hJ : bounded J) (hD : bounded D)
    (hG : bounded G) (hZ : bounded Z)
    (hEr : exitCarry E.reverse 1=1) (hState : Terminal16State E 1)
    (hJword : J=aligned E 0 1) (hJr : exitCarry J.reverse 1=1)
    (hDmap : D=paddedScan J 0 1 0 4) (hDr : exitCarry D.reverse 1=0)
    (hGword : G=aligned D 1 1) (hGr : exitCarry G.reverse 0=0)
    (hZmap : Z++[4]=paddedScan G 1 0 9 2)
    (hZr : exitCarry Z.reverse 0=1) :
    exitCarry E.reverse 1=1 ∧ Terminal16State E 1 ∧
    J=aligned E 0 1 ∧ exitCarry J.reverse 1=1 ∧
    D=paddedScan J 0 1 0 4 ∧ exitCarry D.reverse 1=0 ∧
    G=aligned D 1 1 ∧ exitCarry G.reverse 0=0 ∧
    Z++[4]=paddedScan G 1 0 9 2 ∧ exitCarry Z.reverse 0=1 ∧
    ∃ C N K O V, bounded C ∧ bounded N ∧ bounded K ∧
      bounded O ∧ bounded V ∧
      E=9::C ∧ exitCarry C.reverse 1=1 ∧ Terminal16State C 8 ∧
      J=9::N ∧ N=aligned C 0 1 ∧ exitCarry N.reverse 1=1 ∧
      D=9::K ∧ exitCarry K.reverse 1=0 ∧ K=paddedScan N 0 1 0 4 ∧
      G=9::O ∧ O=aligned K 1 1 ∧ exitCarry O.reverse 0=0 ∧
      Z=9::V ∧ exitCarry V.reverse 0=1 ∧
      V++[4]=paddedScan O 1 0 9 2 := by
  have hBound := terminal16_head_bounds E 1 hState
  cases E with
  | nil =>
    have hbad : (16:Nat)≤11 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using hBound.2
    exact False.elim ((by decide : ¬(16:Nat)≤11) hbad)
  | cons e C =>
    have hC : bounded C := fun x hx => hE x (List.mem_cons_of_mem e hx)
    have he : e≤11 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound.2
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hEq : (e+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hEr
    let j := e%10+(e+q)%10
    let N := aligned C (e/10) 1
    have hJshape : J=j::N := by
      simpa only [aligned_cons,Nat.add_zero,j,q,N] using hJword
    have hN : bounded N := by
      intro x hx
      apply hJ x
      rw [hJshape]
      exact List.mem_cons_of_mem j hx
    let n := exitCarry N.reverse 1
    have hn : n≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hJq : (j+n)/10=1 := by
      simpa only [hJshape,List.reverse_cons,exit_append,exitCarry,n] using hJr
    obtain ⟨he9,hq1,hj9,hn1⟩ :=
      nine_low_following_scalar e q j n he hq hn hEq rfl hJq
    have hE9 : e::C=9::C := by simpa only [he9]
    have hCr : exitCarry C.reverse 1=1 := hq1
    have hCstate : Terminal16State C 8 := by
      have hState9 : Terminal16State (9::C) 1 := by
        simpa only [he9] using hState
      exact terminal16_normal_step C 1 9 hState9 (by decide) (by decide)
    have hJ9 : J=9::N := by simpa only [hj9] using hJshape
    have hNword : N=aligned C 0 1 := by
      simp only [N,he9,Nat.reduceDiv]
    have hNr : exitCarry N.reverse 1=1 := hn1
    let K := paddedScan N 0 1 0 4
    have hD9 : D=9::K := by
      simpa only [hJ9,padded_scan_cons,Nat.add_zero,hNr,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,K] using hDmap
    have hK : bounded K := by
      intro x hx
      apply hD x
      rw [hD9]
      exact List.mem_cons_of_mem 9 hx
    have hk : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hKr : exitCarry K.reverse 1=0 := by
      have hquot : (9+exitCarry K.reverse 1)/10=0 := by
        simpa only [hD9,List.reverse_cons,exit_append,exitCarry] using hDr
      omega
    let O := aligned K 1 1
    have hG9 : G=9::O := by
      simpa only [hD9,aligned_cons,hKr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.zero_add,O] using hGword
    have hO : bounded O := by
      intro x hx
      apply hG x
      rw [hG9]
      exact List.mem_cons_of_mem 9 hx
    have ho : exitCarry O.reverse 0≤1 := exit_bound O.reverse 0 (by decide)
      (fun x hx => hO x (List.mem_reverse.mp hx))
    have hOr : exitCarry O.reverse 0=0 := by
      have hquot : (9+exitCarry O.reverse 0)/10=0 := by
        simpa only [hG9,List.reverse_cons,exit_append,exitCarry] using hGr
      omega
    have hZcells : Z++[4]=9::paddedScan O 1 0 9 2 := by
      simpa only [hG9,padded_scan_cons,hOr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.zero_add] using hZmap
    cases Z with
    | nil =>
      have hbad : (4:Nat)=9 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hZcells
      exact False.elim ((by decide : (4:Nat)≠9) hbad)
    | cons z V =>
      have hV : bounded V := fun x hx => hZ x (List.mem_cons_of_mem z hx)
      have hParts : z=9 ∧ V++[4]=paddedScan O 1 0 9 2 :=
        List.cons.inj (by simpa only [List.cons_append] using hZcells)
      have hv : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have hVr : exitCarry V.reverse 0=1 := by
        have hquot : (9+exitCarry V.reverse 0)/10=1 := by
          simpa only [hParts.1,List.reverse_cons,exit_append,exitCarry] using hZr
        omega
      exact ⟨hEr,hState,hJword,hJr,hDmap,hDr,hGword,hGr,hZmap,hZr,
        C,N,K,O,V,hC,hN,hK,hO,hV,hE9,hCr,hCstate,hJ9,hNword,hNr,
        hD9,hKr,rfl,hG9,rfl,hOr,by simpa only [hParts.1],hVr,hParts.2⟩

#print axioms nine_low_following_scalar
#print axioms phase20_phase22_phase24_nine_nine_residual_sources
end PhaseTwentyTwoNineNineResidualSources
end UniformCapLeftTailDynamics
