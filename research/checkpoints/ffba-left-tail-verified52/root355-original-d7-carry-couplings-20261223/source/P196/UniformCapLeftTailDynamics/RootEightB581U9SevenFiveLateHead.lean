import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows

/-! The actual phase45 third cell5 forces the actual phase49 second
cell into6--9. This retains the whole earlier trace and opening facts.
The proof uses their SAME words and the entire phase48 terminal4 map.
It does not use the pending general four-exclusion or a shifted map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenFiveLateHead

theorem seven_five_actual_late_head_bounds
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hFive : (Q 45).tail.tail.headD 0=5) :
    SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
      6≤(Q 49).tail.headD 0 ∧ (Q 49).tail.headD 0≤9 := by
  have hSaved := hEarlier
  have hFacts := (seven_seven_earlier_opening Q hEarlier).2
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  obtain ⟨w,P,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw : w=5 := by
    simpa only [h45,hWcons,List.tail_cons,List.headD_cons] using hFive
  have hWfive : W=5::P := by simpa only [hw] using hWcons
  have hP : bounded P := by
    intro x hx
    apply hW x
    rw [hWfive]
    exact List.mem_cons_of_mem 5 hx
  let q := exitCarry P.reverse 1
  have hq : q≤1 :=
    exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
  have hZhead : Z.headD 0=10+q := by
    have hActual := hFacts.2.2.2.1
    have hCell : Z.headD 0=(5+0)%10+(5+q)%10 := by
      simpa only [h47,h45,hWfive,List.tail_cons,aligned_cons,
        List.headD_cons,q] using hActual
    omega
  have hZne : Z≠[] := by
    intro he
    have hbad : 2≤0 := by simpa only [he,List.length_nil] using hZtwo
    omega
  obtain ⟨n,K,hZcons⟩ := List.exists_cons_of_ne_nil hZne
  have hn : n=10+q := by
    simpa only [hZcons,List.headD_cons] using hZhead
  have hK : bounded K := by
    intro x hx
    apply hZ x
    rw [hZcons]
    exact List.mem_cons_of_mem n hx
  let r := exitCarry K.reverse 1
  have hr : r≤1 :=
    exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hYaligned : Y=aligned (n::K) 1 1 := by
    simpa only [hZcons] using hYdef
  have hYhead : Y.headD 0=(n+1)%10+(n+r)%10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0)
      (hYaligned.trans (aligned_cons n K 1 1))
    simpa only [List.headD_cons,r] using hh
  have hYbounds : 1≤Y.headD 0 ∧ Y.headD 0≤4 := by
    constructor <;> omega
  have hYne : Y≠[] := by
    intro he
    have hbad : 2≤0 := by simpa only [he,List.length_nil] using hYtwo
    omega
  obtain ⟨y,D,hYcons⟩ := List.exists_cons_of_ne_nil hYne
  have hyBounds : 1≤y ∧ y≤4 := by
    simpa only [hYcons,List.headD_cons] using hYbounds
  have hD : bounded D := by
    intro x hx
    apply hY x
    rw [hYcons]
    exact List.mem_cons_of_mem y hx
  have hv : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
  have hYrev : exitCarry (y::D).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (y+exitCarry D.reverse 0)/10=0
    omega
  have hHne : H≠[] := by
    intro he
    have hbad : 2≤0 := by simpa only [he,List.length_nil] using hHtwo
    omega
  obtain ⟨h0,R,hHcons⟩ := List.exists_cons_of_ne_nil hHne
  have hMap : sevenPhase48Residual (y::D) 14=(h0::R)++[4] := by
    simpa only [hYcons,hHcons] using h48
  have hCell : (y+1)%10+4=h0 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hMap
    simpa only [sevenPhase48Residual,hYrev,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceMod]
      using hh
  have hBounds : 6≤h0 ∧ h0≤9 := by
    constructor <;> omega
  have hActual : 6≤(Q 49).tail.headD 0 ∧ (Q 49).tail.headD 0≤9 := by
    simpa only [h49,hHcons,List.tail_cons,List.headD_cons] using hBounds
  exact ⟨hSaved,hFacts,hActual⟩

#print axioms seven_five_actual_late_head_bounds
end B581U9SevenFiveLateHead
end UniformCapLeftTailDynamics
