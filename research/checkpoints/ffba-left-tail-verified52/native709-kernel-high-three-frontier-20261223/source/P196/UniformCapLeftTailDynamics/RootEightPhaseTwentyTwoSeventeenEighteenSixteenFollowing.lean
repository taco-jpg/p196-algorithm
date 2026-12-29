import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenLateHeadSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightOneNineReverseZeroObstruction

/-! The SAME source following16 is forced to begin9. The alternative7
uses the existing deficit cut and the accepted one/nine reverse-zero
obstruction. The complete source state and both scan words are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseTwentySevenTenFiveDeficit
open PhaseThirtyEightOneNineReverseZeroObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenEighteenSixteenFollowing

theorem terminal16_deficit_reverse_zero_impossible
    (U : List Nat) (b : Nat) (hb : 0<b)
    (hstate : Terminal16State ((b-1)::U) b)
    (hUr : exitCarry U.reverse 1=0) : False := by
  obtain ⟨F,i,p,hF,hi,hState,hMap⟩ := hstate
  have hNe : U++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hScan : phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hMap.symm
  obtain ⟨A,hFword,hA,hiOne,hp,hAr,hCut⟩ :=
    scan_deficit_one_step F (U++[16]) i p b hF hi hNe hb hState hScan
  exact phase38_one_nine_terminal_sixteen_reverse_zero_impossible A U hA hAr hUr hCut

private theorem sixteen_following_scalar
    (e q n d : Nat) (hlo : 7≤e) (hhi : e≤9)
    (hq : q≤1) (hn : n≤1) (hd : d≤1)
    (hSource : (e+q)/10=0)
    (hImage :
      (((e+1)%10+(e+q)%10+1)%10+
        (2+((e+1)%10+(e+q)%10+n)/10)+d)/10=0) :
    (e=7 ∧ q=0) ∨ (e=9 ∧ q=0) := by
  have heCases : e=7 ∨ e=8 ∨ e=9 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases heCases with rfl|rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hSource hImage <;>
    omega

theorem phase20_phase22_sixteen_following_nine_sources
    (E J D : List Nat) (hE : bounded E) (hJ : bounded J) (hD : bounded D)
    (hEr : exitCarry E.reverse 1=0) (hState : Terminal16State E 8)
    (hJword : J=aligned E 1 1)
    (hDmap : D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4)
    (hDr : exitCarry D.reverse 1=0) :
    exitCarry E.reverse 1=0 ∧ Terminal16State E 8 ∧
    J=aligned E 1 1 ∧
    D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4 ∧
    exitCarry D.reverse 1=0 ∧
    ∃ C N K r, bounded C ∧ bounded N ∧ bounded K ∧
      E=9::C ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 1 ∧
      J=9::N ∧ N=aligned C 1 1 ∧ r=exitCarry N.reverse 1 ∧ r≤1 ∧
      D=(2+r)::K ∧ K=paddedScan N 1 1 ((9+r)%10) 4 := by
  refine ⟨hEr,hState,hJword,hDmap,hDr,?_⟩
  cases E with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hEr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons e C =>
    have hC : bounded C := fun x hx => hE x (List.mem_cons_of_mem e hx)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hSource : (e+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hEr
    have hBounds := terminal16_head_bounds (e::C) 8 hState
    have hlo : 7≤e := by
      simp only [List.cons_append,List.headD_cons] at hBounds
      omega
    have hhi : e≤9 := by omega
    let j := (e+1)%10+(e+q)%10
    let N := aligned C ((e+1)/10) 1
    have hJshape : J=j::N := by
      simpa only [aligned_cons,j,N,q] using hJword
    have hN : bounded N := by
      intro x hx
      apply hJ x
      rw [hJshape]
      exact List.mem_cons_of_mem j hx
    let n := exitCarry N.reverse 1
    have hn : n≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    let t := (j+1)%10+(2+(j+n)/10)
    let K := paddedScan N ((j+1)/10) 1 ((j+n)%10) 4
    have hDshape : D=t::K := by
      simpa only [hJshape,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,t,K,n] using hDmap
    have hK : bounded K := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem t hx
    let d := exitCarry K.reverse 1
    have hd : d≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hImage : (t+d)/10=0 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,d] using hDr
    have hRows := sixteen_following_scalar e q n d hlo hhi hq hn hd hSource
      (by simpa only [t,j] using hImage)
    have he9 : e=9 := by
      rcases hRows with h7|h9
      · have hCzero : exitCarry C.reverse 1=0 := h7.2
        have hBadState : Terminal16State ((8-1)::C) 8 := by
          simpa only [h7.1,Nat.reduceSub] using hState
        exact False.elim
          (terminal16_deficit_reverse_zero_impossible C 8 (by decide) hBadState hCzero)
      · exact h9.1
    have hq0 : q=0 := by omega
    have hj9 : j=9 := by
      simp only [j,he9,hq0,Nat.reduceAdd,Nat.reduceMod]
    have hNword : N=aligned C 1 1 := by
      simp only [N,he9,Nat.reduceAdd,Nat.reduceDiv]
    have hJ9 : J=9::N := by simpa only [hj9] using hJshape
    have ht : t=2+n := by
      have hqn : (9+n)/10=n := by omega
      simp only [t,hj9,Nat.reduceAdd,Nat.reduceMod,hqn,Nat.zero_add]
    have hDnew : D=(2+n)::K := by simpa only [ht] using hDshape
    have hKcut : K=paddedScan N 1 1 ((9+n)%10) 4 := by
      simp only [K,hj9,Nat.reduceAdd,Nat.reduceDiv]
    have hCstate : Terminal16State C 1 := by
      have h9state : Terminal16State (9::C) 8 := by simpa only [he9] using hState
      have hh := terminal16_normal_step C 8 9 h9state (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    exact ⟨C,N,K,n,hC,hN,hK,by simpa only [he9],hq0,hCstate,
      hJ9,hNword,rfl,hn,hDnew,hKcut⟩

theorem phase20_phase22_sixteen_following_nine_complete_sources
    (E J D : List Nat) (hE : bounded E) (hJ : bounded J) (hD : bounded D)
    (hEr : exitCarry E.reverse 1=0) (hState : Terminal16State E 8)
    (hJword : J=aligned E 1 1)
    (hDmap : D=paddedScan J 1 1 ((12+exitCarry J.reverse 1)%10) 4)
    (hDr : exitCarry D.reverse 1=0) :
    D=paddedScan J 1 1 ((12+exitCarry J.reverse 1)%10) 4 ∧
    (exitCarry E.reverse 1=0 ∧ Terminal16State E 8 ∧
    J=aligned E 1 1 ∧
    D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4 ∧
    exitCarry D.reverse 1=0 ∧
    ∃ C N K r, bounded C ∧ bounded N ∧ bounded K ∧
      E=9::C ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 1 ∧
      J=9::N ∧ N=aligned C 1 1 ∧ r=exitCarry N.reverse 1 ∧ r≤1 ∧
      D=(2+r)::K ∧ K=paddedScan N 1 1 ((9+r)%10) 4) := by
  have hj : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hPad : (12+exitCarry J.reverse 1)%10=2+exitCarry J.reverse 1 := by omega
  have hNorm : D=paddedScan J 1 1 (2+exitCarry J.reverse 1) 4 := by
    simpa only [hPad] using hDmap
  exact ⟨hDmap,phase20_phase22_sixteen_following_nine_sources E J D
    hE hJ hD hEr hState hJword hNorm hDr⟩

#print axioms terminal16_deficit_reverse_zero_impossible
#print axioms sixteen_following_scalar
#print axioms phase20_phase22_sixteen_following_nine_sources
#print axioms phase20_phase22_sixteen_following_nine_complete_sources
end PhaseTwentyTwoSeventeenEighteenSixteenFollowing
end UniformCapLeftTailDynamics
