import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete

/-!
The complementary original following-port-zero branch is kept on the
same Q47/Q49 history. Its exact Q49 prefix [7,8,12,15] forces the Q47
prefix [16,11,4,3], an actual terminal state one, and the full residual
map of the same remaining suffix. The competing source head nine is
excluded by the phase46-derived terminal state, not by an independent
choice of a carry. This is a necessary row, not a whole-cap exclusion.
SOURCE_ONLY_NATIVE_PENDING.
-/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseFortySixFiftyComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyEightTwelveZeroFollowingFourThree

private theorem zero_following_twelve_scalar
    (j s : Nat) (hj : j≤9) (hs : s≤1)
    (h : ((j+1)%10+j)%10+3+((j+1)%10+j+s)/10=12) :
    (j=4 ∨ j=9) ∧ s=0 ∧ (j+1)%10+j=9 := by
  have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨
      j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> first | decide | omega

private theorem zero_following_fifteen_scalar
    (j a r t : Nat) (hj : j=4 ∨ j=9)
    (hr : r≤1) (ht : t≤1)
    (hAr : (a+r)/10=0)
    (hIr : ((a+(j+1)/10)%10+(a+r)%10+t)/10=0)
    (hOut : ((a+(j+1)/10)%10+(a+r)%10)%10+9=15) :
    (j=4 ∧ a=3 ∧ r=0) ∨ (j=9 ∧ a=2 ∧ r=1) := by
  rcases hj with rfl | rfl
  · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hIr hOut
    omega
  · simp only [Nat.reduceAdd,Nat.reduceDiv] at hIr hOut
    omega

/-- This raw statement retains the exact terminal suffix W and the
complete target C++[4]. No nonempty condition on C or V is added. -/
theorem phase48_zero_following_twelve_fifteen_preimage
    (K D C W : List Nat)
    (hK : bounded K) (hD : bounded D) (hKne : K≠[])
    (hKr : exitCarry K.reverse 1=0)
    (hFollowing : exitCarry K.tail.reverse 1=0)
    (hDword : D=aligned K 1 1)
    (hState : Terminal16State (K++W) 2)
    (hMap : paddedScan D 0 0 (3+exitCarry D.reverse 0) 2=
      (12::15::C)++[4]) :
    ∃ V : List Nat, K=4::3::V ∧ bounded V ∧
      exitCarry V.reverse 1=0 ∧ Terminal16State (V++W) 1 ∧
      bounded (aligned V 0 1) ∧
      paddedScan (aligned V 0 1) 0 0
        (6+exitCarry (aligned V 0 1).reverse 0) 2=C++[4] := by
  obtain ⟨j,A,hKword⟩ := List.exists_cons_of_ne_nil hKne
  have hA : bounded A := by
    intro x hx
    apply hK x
    rw [hKword]
    exact List.mem_cons_of_mem j hx
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hKword,List.tail_cons] using hFollowing
  have hjq : j/10=0 := by
    simpa only [hKword,List.reverse_cons,exit_append,exitCarry,
      hAr,Nat.add_zero] using hKr
  have hj : j≤9 := by omega
  have hjm : j%10=j := Nat.mod_eq_of_lt (by omega)
  let g := (j+1)%10+j
  let I := aligned A ((j+1)/10) 1
  have hDcons : D=g::I := by
    simpa only [hKword,aligned_cons,hAr,Nat.add_zero,hjm,g,I] using hDword
  have hI : bounded I := by
    intro x hx
    apply hD x
    rw [hDcons]
    exact List.mem_cons_of_mem g hx
  let s := exitCarry I.reverse 0
  have hs : s≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hDr : exitCarry D.reverse 0=(g+s)/10 := by
    rw [hDcons]
    simp only [List.reverse_cons,exit_append,exitCarry,s]
  have hCut :
      (g%10+3+(g+s)/10)::paddedScan I (g/10) 0 ((g+s)%10) 2=
        (12::15::C)++[4] := by
    have hc := hMap
    rw [hDr,hDcons,padded_scan_cons] at hc
    simpa only [Nat.add_zero,Nat.add_assoc,s] using hc
  have hTwelve : g%10+3+(g+s)/10=12 := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hCut
  have hFirst := zero_following_twelve_scalar j s hj hs
    (by simpa only [g] using hTwelve)
  have hjs : j=4 ∨ j=9 := hFirst.1
  have hs0 : s=0 := hFirst.2.1
  have hg : g=9 := hFirst.2.2
  have hAfter : paddedScan I 0 0 9 2=(15::C)++[4] := by
    simpa only [hg,hs0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using congrArg List.tail hCut
  have hIne : I≠[] := by
    intro hn
    have hl := congrArg List.length hAfter
    simp only [padded_scan_length,hn,List.length_nil,List.length_append,
      List.length_cons] at hl
    omega
  have hAne : A≠[] := aligned_source_nonempty A I ((j+1)/10) rfl hIne
  obtain ⟨a,V,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hV : bounded V := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry V.reverse 1
  have hr : r≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hArq : (a+r)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,r] using hAr
  let u := (a+(j+1)/10)%10+(a+r)%10
  let J := aligned V ((a+(j+1)/10)/10) 1
  have hIword : I=u::J := by
    simp only [I,hAword,aligned_cons,u,J,r]
  have hJ : bounded J := by
    intro x hx
    apply hI x
    rw [hIword]
    exact List.mem_cons_of_mem u hx
  let t := exitCarry J.reverse 0
  have ht : t≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hIr : (u+t)/10=0 := by
    have hz : exitCarry I.reverse 0=0 := hs0
    simpa only [hIword,List.reverse_cons,exit_append,exitCarry,t] using hz
  have hOut : u%10+9=15 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hAfter
    simpa only [hIword,padded_scan_cons,Nat.add_zero,List.cons_append,
      List.headD_cons] using hh
  have hSecond := zero_following_fifteen_scalar j a r t hjs hr ht hArq
    (by simpa only [u] using hIr) (by simpa only [u] using hOut)
  have hGood : j=4 ∧ a=3 ∧ r=0 := by
    rcases hSecond with hGood | hBad
    · exact hGood
    · have hState0 : Terminal16State (9::2::(V++W)) 2 := by
        simpa only [hKword,hAword,hBad.1,hBad.2.1,List.cons_append] using hState
      have hState1 : Terminal16State (2::(V++W)) 7 :=
        terminal16_normal_step (2::(V++W)) 2 9 hState0 (by decide) (by decide)
      have hb := (terminal16_head_bounds (2::(V++W)) 7 hState1).1
      simp only [List.cons_append,List.headD_cons] at hb
      exact False.elim (by omega)
  have hKshape : K=4::3::V := by
    simpa only [hGood.1,hGood.2.1,hAword] using hKword
  have hVr : exitCarry V.reverse 1=0 := hGood.2.2
  have hState0 : Terminal16State (4::3::(V++W)) 2 := by
    simpa only [hKshape,List.cons_append] using hState
  have hState1 : Terminal16State (3::(V++W)) 2 :=
    terminal16_normal_step (3::(V++W)) 2 4 hState0 (by decide) (by decide)
  have hStateV : Terminal16State (V++W) 1 :=
    terminal16_normal_step (V++W) 2 3 hState1 (by decide) (by decide)
  have hIV : I=6::aligned V 0 1 := by
    simpa only [u,J,hGood.1,hGood.2.1,hGood.2.2,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hIword
  have hVI : bounded (aligned V 0 1) := by
    intro x hx
    apply hI x
    rw [hIV]
    exact List.mem_cons_of_mem 6 hx
  have hvb : exitCarry (aligned V 0 1).reverse 0≤1 :=
    exit_bound (aligned V 0 1).reverse 0 (by decide)
      (fun x hx => hVI x (List.mem_reverse.mp hx))
  have hp : (6+exitCarry (aligned V 0 1).reverse 0)%10=
      6+exitCarry (aligned V 0 1).reverse 0 := Nat.mod_eq_of_lt (by omega)
  have hResidual : paddedScan (aligned V 0 1) 0 0
      (6+exitCarry (aligned V 0 1).reverse 0) 2=C++[4] := by
    have hh := congrArg List.tail hAfter
    simpa only [hIV,padded_scan_cons,Nat.reduceAdd,Nat.reduceDiv,hp,
      List.cons_append,List.tail_cons] using hh
  exact ⟨V,hKshape,hV,hVr,hStateV,hVI,hResidual⟩

private theorem three_residual_cut (D : List Nat) (hD : bounded D) :
    sevenPhase48Residual (3::D) 14=
      8::paddedScan D 0 0 (3+exitCarry D.reverse 0) 2 := by
  have hDr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq : (3+exitCarry D.reverse 0)/10=0 := by omega
  have hm : (3+exitCarry D.reverse 0)%10=3+exitCarry D.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  unfold sevenPhase48Residual paddedScan
  rw [ffba_seven_eight_reverse_digits_cons 3 D 0]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hq,hm,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,
    List.zipWith_cons_cons]

private theorem six_balance (c : Nat) : 6+c+1=7+c := by omega

/-- The actual original-K7 exporter and complete phase46 history both
refer to the same Q. Their records are preserved in the conclusion. -/
theorem returning_phase49_twelve_fifteen_zero_following_source_four_three
    (Q : Nat → List Nat) (C : List Nat) (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h49word : Q 49=7::8::12::15::C)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=0) :
    SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q ∧
    ∃ V : List Nat, Q 47=16::11::4::3::V ∧ bounded V ∧
      exitCarry V.reverse 1=0 ∧ Terminal16State (V++[10,13]) 1 ∧
      bounded (aligned V 0 1) ∧
      paddedScan (aligned V 0 1) 0 0
        (6+exitCarry (aligned V 0 1).reverse 0) 2=C++[4] := by
  have hEight : (Q 49).tail.headD 0=8 := by
    simp only [h49word,List.tail_cons,List.headD_cons]
  have hKeep := returning_phase43_seven_eight_opening_five
    Q hReturn hsix hp hk7 hEight
  have hEven := hKeep.2.2.1
  have hOpening := hKeep.2.2.2
  have hEvenKeep := hEven
  have hOpeningKeep := hOpening
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,h45,h46word,h47word,h48word,h49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hq,hr,he,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hRows⟩ := hEven
  obtain ⟨h45Five,h43Heads,h44Nine,h44Reverse,h45Following,
    h46Eleven,h47Eleven,h47Reverse,h48Three,h48Reverse,h49Reverse⟩ := hOpening
  have hn : n=11 := by
    simpa only [h47word,List.tail_cons,List.headD_cons] using h47Eleven
  have hy : y=3 := by
    simpa only [h48word,List.tail_cons,List.headD_cons] using h48Three
  have hh : h=8 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hEight
  have hKr : exitCarry K.reverse 1=0 := by
    simpa only [h47word,List.tail_cons] using h47Reverse
  have hDropK : (Q 47).drop 3=K.tail := by
    rw [h47word] <;> cases K <;> rfl
  have hKFollowing : exitCarry K.tail.reverse 1=0 :=
    (congrArg (fun W : List Nat => exitCarry W.reverse 1) hDropK).symm.trans hFollowing
  have h49same : Q 49=7::8::R := by simpa only [hh] using h49
  have hRword : R=12::15::C :=
    (List.cons.inj (List.cons.inj (h49same.symm.trans h49word)).2).2
  have hMap0 : sevenPhase48Residual (3::D) 14=(8::12::15::C)++[4] := by
    simpa only [hy,hh,hRword] using hMap48
  have hMap : paddedScan D 0 0 (3+exitCarry D.reverse 0) 2=
      (12::15::C)++[4] := by
    have hc := hMap0
    rw [three_residual_cut D hD] at hc
    exact (List.cons.inj (by simpa only [List.cons_append] using hc)).2
  have hHistory : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q hReturn).2.2.2.2
  obtain ⟨hEdges,L,h45L,hL,hLNe,hLr,h45r,h46L,
    h46b,h47b,h48b,h49b,h50b,h46map,h47f,h47r,h48Aligned,h48map,
    h49f,h49r,h50Aligned,h50map⟩ := hHistory
  have hFull46 : paddedScan (Q 46) 1 1
      (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10] := h46map
  have hState47 : Terminal16State (Q 47++[10,13]) 7 := by
    have hs := padded_terminal16_state (Q 46) (Q 47++[10])
      1 1 (6+exitCarry (Q 46).reverse 1) 4 7 h46b
      (by decide) (by decide) (by decide)
      (six_balance (exitCarry (Q 46).reverse 1)) hFull46.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have h47same : Q 47=16::11::K := by simpa only [hn] using h47word
  have hState0 : Terminal16State (16::11::(K++[10,13])) 7 := by
    simpa only [h47same,List.cons_append] using hState47
  have hState1 : Terminal16State (11::(K++[10,13])) 9 :=
    terminal16_normal_step (11::(K++[10,13])) 7 16 hState0 (by decide) (by decide)
  have hStateK : Terminal16State (K++[10,13]) 2 :=
    terminal16_normal_step (K++[10,13]) 9 11 hState1 (by decide) (by decide)
  obtain ⟨V,hKshape,hV,hVr,hStateV,hVI,hResidual⟩ :=
    phase48_zero_following_twelve_fifteen_preimage K D C [10,13]
      hK hD hKne hKr hKFollowing hDword hStateK hMap
  have hQ47 : Q 47=16::11::4::3::V :=
    h47same.trans (congrArg (fun Z : List Nat => 16::11::Z) hKshape)
  exact ⟨hEvenKeep,hOpeningKeep,V,hQ47,hV,hVr,hStateV,hVI,hResidual⟩

#print axioms phase48_zero_following_twelve_fifteen_preimage
#print axioms returning_phase49_twelve_fifteen_zero_following_source_four_three
end PhaseFortyEightTwelveZeroFollowingFourThree
end UniformCapLeftTailDynamics
