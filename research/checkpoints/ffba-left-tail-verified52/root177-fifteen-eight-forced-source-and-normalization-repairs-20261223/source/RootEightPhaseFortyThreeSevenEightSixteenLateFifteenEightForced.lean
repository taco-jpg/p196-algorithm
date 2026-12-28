import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenEightHeads

/-! The surviving actual fifteen/eight carry arm fixes the next head rows.
All suffixes are selected from the same complete trace. Native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads

namespace PhaseFortyThreeSevenEightSixteenLateFifteenEightForced

private theorem phase40_second_column_scalar
    (c q x r z s a : Nat)
    (hc : c≤18) (hq : q≤1) (hr : r≤1) (hs : s≤1)
    (hx : x=(c+1)%10+(18+(c+q)/10)%10)
    (hxr : (x+r)/10=0)
    (hz : z=(x+1)%10+(x+r)%10)
    (ha : a=z%10+(3+(z+s)/10)%10) :
    (x=8 ∨ x=9) ∧ (z=9 ∨ z=17 ∨ z=18) ∧ 11≤a ∧ a≤13 := by
  have hx9 : x≤9 := by omega
  have hcSet : c=0 ∨ c=9 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  have hrSet : r=0 ∨ r=1 := by omega
  have hsSet : s=0 ∨ s=1 := by omega
  rcases hcSet with rfl | rfl <;>
    rcases hqSet with rfl | rfl <;> rcases hrSet with rfl | rfl <;>
    rcases hsSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
  all_goals rcases hx with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hz
  all_goals rcases hz with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ha
  all_goals rcases ha with rfl
  all_goals omega

/-- The same terminal10 and terminal4 maps force the actual R tail carry to1. -/
theorem phase40_eighteen_tail_carry_one
    (D W Z R : List Nat)
    (hD : bounded D) (hW : bounded W) (hZ : bounded Z) (hR : bounded R)
    (hWne : W≠[]) (hRne : R≠[])
    (h40 : elevenFollowingPhase40 8 (11::18::D)=(10::W)++[10])
    (hZword : Z=aligned W 1 1)
    (h42 : elevenFollowingPhase42 (2::Z)=(5::R)++[4])
    (hWtail : exitCarry W.tail.reverse 1=0) :
    (W.tail.headD 0=8 ∨ W.tail.headD 0=9) ∧
    (Z.tail.headD 0=9 ∨ Z.tail.headD 0=17 ∨ Z.tail.headD 0=18) ∧
    11≤R.tail.headD 0 ∧ R.tail.headD 0≤13 ∧
    exitCarry R.tail.reverse 0=1 := by
  have hW11 := phase40_eighteen_head_eleven D W hD hWne h40
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hw11 : w=11 := by
    simpa only [hWshape,List.headD_cons] using hW11
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWtail
  have hTne : T≠[] := by
    intro hnil
    have hh := hTr
    simp [hnil,exitCarry] at hh
  obtain ⟨x,X,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hWword : W=11::x::X := by
    simpa only [hw11,hTshape] using hWshape
  have hX : bounded X := fun y hy =>
    hW y (by rw [hWword]; exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem x hy))
  have hr : exitCarry X.reverse 1≤1 := exit_bound X.reverse 1 (by decide)
    (fun y hy => hX y (List.mem_reverse.mp hy))
  have hxr : (x+exitCarry X.reverse 1)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hx9 : x≤9 := by omega
  have hDne : D≠[] := by
    intro hnil
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h40
    have hx14 : x=14 := by
      simpa only [hnil,hWword,elevenFollowingPhase40,digits,exitCarry,
        List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
    omega
  obtain ⟨c,K,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hc : c≤18 := hD c (by rw [hDshape]; exact List.mem_cons_self)
  have hK : bounded K := fun y hy =>
    hD y (by rw [hDshape]; exact List.mem_cons_of_mem c hy)
  have hq : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hx : x=(c+1)%10+(18+(c+exitCarry K.reverse 1)/10)%10 := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h40
    simpa only [hDshape,hWword,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using hh.symm
  have hTrWord : exitCarry (x::X).reverse 1=0 := by
    simpa only [hTshape] using hTr
  let z := (x+1)%10+(x+exitCarry X.reverse 1)%10
  let L := aligned X ((x+1)/10) 1
  have hZshape : Z=3::z::L := by
    simpa only [hWword,aligned_cons,hTrWord,z,L,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hZword
  have hL : bounded L := fun y hy =>
    hZ y (by rw [hZshape]; exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem z hy))
  have hs : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun y hy => hL y (List.mem_reverse.mp hy))
  let a := ((5::R)++[4]).tail.tail.headD 0
  have ha : a=z%10+(3+(z+exitCarry L.reverse 0)/10)%10 := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h42
    simpa only [hZshape,elevenFollowingPhase42,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,a] using hh.symm
  have hScalar := phase40_second_column_scalar c (exitCarry K.reverse 1) x
    (exitCarry X.reverse 1) z (exitCarry L.reverse 0) a
    hc hq hr hs hx hxr rfl ha
  have hA11 : 11≤a := hScalar.2.2.1
  obtain ⟨r,T0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hT0ne : T0≠[] := by
    intro hnil
    have hh := hA11
    simp [a,hRshape,hnil] at hh
  obtain ⟨a0,M,hT0shape⟩ := List.exists_cons_of_ne_nil hT0ne
  have ha0low : 11≤a0 := by
    simpa only [a,hRshape,hT0shape,List.cons_append,List.tail_cons,List.headD_cons]
      using hA11
  have ha0upper : a0≤13 := by
    simpa only [a,hRshape,hT0shape,List.cons_append,List.tail_cons,List.headD_cons]
      using hScalar.2.2.2
  have hM : bounded M := fun y hy =>
    hR y (by rw [hRshape,hT0shape]; exact List.mem_cons_of_mem r (List.mem_cons_of_mem a0 hy))
  have hmr : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun y hy => hM y (List.mem_reverse.mp hy))
  have hport : (a0+exitCarry M.reverse 0)/10=1 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [hWword,List.tail_cons,List.headD_cons] using hScalar.1
  · simpa only [hZshape,List.tail_cons,List.headD_cons] using hScalar.2.1
  · simpa only [hRshape,hT0shape,List.tail_cons,List.headD_cons] using ha0low
  · simpa only [hRshape,hT0shape,List.tail_cons,List.headD_cons] using ha0upper
  · simpa only [hRshape,hT0shape,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
      using hport

abbrev SixteenFifteenEightSecondFacts (Q : Nat → List Nat) : Prop :=
  ((Q 41).tail.tail.tail.tail.tail.tail.headD 0=8 ∨
    (Q 41).tail.tail.tail.tail.tail.tail.headD 0=9) ∧
  ((Q 42).tail.tail.tail.tail.tail.tail.headD 0=9 ∨
    (Q 42).tail.tail.tail.tail.tail.tail.headD 0=17 ∨
    (Q 42).tail.tail.tail.tail.tail.tail.headD 0=18) ∧
  11≤(Q 43).tail.tail.tail.tail.tail.tail.headD 0 ∧
  (Q 43).tail.tail.tail.tail.tail.tail.headD 0≤13 ∧
  exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1

theorem sixteen_late_fifteen_eight_second_sources
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q ∧
      SixteenFifteenEightSecondFacts Q := by
  have hKeep := hTrace
  have hHeads := (sixteen_late_fifteen_eight_heads Q hTrace h15 h8).2
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
  obtain ⟨f0,G0,W0,Z0,R0,E0,V0,h40New,h41New,h42New,h43New,h44New,h45New,
    hG0,hW0,hZ0,hR0,hE0,hV0,hR0ne,hV0ne,hW0r,hR0f,hR0r,hV0f,hV0r,
    hF0,hRaw,hForced⟩ := hTrace.2
  obtain ⟨h40raw,hZraw,h42raw,hEraw,h44raw,hGne,hWne,hZne,hWtail,
    hRows,hWset,hZset,hRset,hForcedRaw⟩ := hRaw
  have hu15 : u=15 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h15
  have hf11 : f=11 := by
    rcases hUf with h10 | h15row
    · have hu10 : u=10 := h10.1
      omega
    · exact h15row.2.2
  have hFjoin : f0=f := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.tail.tail.headD 0)
      (h40New.symm.trans h40)
    simpa only [List.tail_cons,List.headD_cons] using hh
  have hf0 : f0=11 := hFjoin.trans hf11
  have hG18 : G0.headD 0=18 := by
    simpa only [h40New,List.tail_cons,List.headD_cons] using hHeads.2.1
  obtain ⟨g,D,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  have hg18 : g=18 := by
    simpa only [hGshape,List.headD_cons] using hG18
  have hGactual : G0=18::D := by simpa only [hg18] using hGshape
  have hD : bounded D := fun x hx =>
    hG0 x (by rw [hGactual]; exact List.mem_cons_of_mem 18 hx)
  have h40actual : elevenFollowingPhase40 8 (11::18::D)=(10::W0)++[10] := by
    simpa only [hf0,hGactual] using h40raw
  have hNew := phase40_eighteen_tail_carry_one D W0 Z0 R0
    hD hW0 hZ0 hR0 hWne hR0ne h40actual hZraw h42raw hWtail
  refine ⟨hKeep,hHeads,?_,?_,?_,?_,?_⟩
  · simpa only [h41New,List.tail_cons,List.headD_cons] using hNew.1
  · simpa only [h42New,List.tail_cons,List.headD_cons] using hNew.2.1
  · simpa only [h43New,List.tail_cons,List.headD_cons] using hNew.2.2.1
  · simpa only [h43New,List.tail_cons,List.headD_cons] using hNew.2.2.2.1
  · simpa only [h43New,List.tail_cons] using hNew.2.2.2.2

abbrev SixteenFifteenEightSelectedLate (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1 ∧
  (Q 44).tail.tail.tail.tail.tail.headD 0=11 ∧
  (Q 45).tail.tail.tail.tail.tail.headD 0=4 ∧
  exitCarry (Q 45).tail.tail.tail.tail.tail.tail.reverse 1=0 ∧
  (Q 46).tail.tail.tail.tail.headD 0=8 ∧
  (Q 47).tail.tail.tail.tail.headD 0=10 ∧
  (Q 48).tail.tail.tail.tail.headD 0=
    exitCarry (Q 47).tail.tail.tail.tail.tail.reverse 1 ∧
  (Q 49).tail.tail.tail.tail.headD 0=
    8+(Q 48).tail.tail.tail.tail.headD 0 ∧
  ((Q 48).tail.tail.tail.tail.headD 0=0 ∨
    (Q 48).tail.tail.tail.tail.headD 0=1) ∧
  ((Q 49).tail.tail.tail.tail.headD 0=8 ∨
    (Q 49).tail.tail.tail.tail.headD 0=9)

/-- The zero-tail-carry late family is excluded by the same two full earlier maps. -/
theorem sixteen_late_fifteen_eight_selected_late
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q ∧
      SixteenFifteenEightSecondFacts Q ∧ SixteenFifteenEightSelectedLate Q := by
  have hKeep := hTrace
  have hStrong := sixteen_late_fifteen_eight_second_sources Q hTrace h15 h8
  have hNext : SixteenFifteenEightSecondFacts Q := hStrong.2.2
  have hOne : exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1 :=
    hNext.2.2.2.2
  have hLate := (sixteen_late_fifteen_eight_late_rows Q hTrace h15 h8).2.2
  have hS9 : (Q 49).tail.tail.tail.tail.headD 0≤9 := by
    obtain ⟨V,C,J,E,S,h45,h46,h47,h48,h49,hVid,hCid,hJid,hEid,hSid,
      hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hVf,hVr,hJf,hJr,
      hSf,hSr,hS7,hS9,hRaw⟩ := hTrace.1.2
    simpa only [h49,List.tail_cons,List.headD_cons] using hS9
  rcases hLate with h0 | h1
  · have hZero := h0.1
    omega
  · rcases h1 with ⟨hr,he,hv,hvr,hc,hj,het,hs⟩
    have he01 : (Q 48).tail.tail.tail.tail.headD 0=0 ∨
        (Q 48).tail.tail.tail.tail.headD 0=1 := by omega
    have hs89 : (Q 49).tail.tail.tail.tail.headD 0=8 ∨
        (Q 49).tail.tail.tail.tail.headD 0=9 := by omega
    exact ⟨hKeep,hStrong.2.1,hNext,hr,he,hv,hvr,hc,hj,het,hs,he01,hs89⟩

end PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightForced.phase40_eighteen_tail_carry_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightForced.sixteen_late_fifteen_eight_second_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightForced.sixteen_late_fifteen_eight_selected_late
