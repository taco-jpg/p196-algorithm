import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion

/-! SAME original phase49/50 preimage of a phase51 tail beginning7,v
with v>=7. The original terminal state and literal suffix [4,10]
force phase49 prefix [7,8,12,15,z] with z<=9.
The complete original phase46--48 obstruction then excludes this
history when its SAME phase47 prefix is [16,11,8].
No K3 producer, independently selected predecessor or extra carry is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeThreeLater PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyFourteenThirteenPreimage
open PhaseFortyEightOriginalK7FifteenEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftySevenLargeOriginalK7Exclusion

private theorem first_seven_scalar (s r q g : Nat)
    (hs : s≤18) (hr : r≤1) (hq : q≤1)
    (hPort : (s+r)/10=1)
    (hg : g=(s+1)%10+(s+r)%10)
    (hCell : g%10+(5+(g+q)/10)=7) :
    (s=10 ∧ r=1 ∧ g=2) ∨ (s=15 ∧ r=0 ∧ g=11) := by
  have hsCases : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨
      s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hsCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hg
  all_goals
    subst g
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hCell
  all_goals (first | decide | omega)

private theorem state_one_phase50_large_second_impossible
    (T Y : List Nat) (v : Nat) (hv : 7≤v)
    (hT : bounded T) (hI : bounded (aligned T 1 0))
    (hReverse : exitCarry T.reverse 0=1)
    (hState : Terminal16State (T++[4,10]) 1)
    (hMap : paddedScan (aligned T 1 0) 0 0
      (2+exitCarry (aligned T 1 0).reverse 0) 8=(v::Y)++[16]) : False := by
  have hTne : T≠[] := by
    intro he
    have hz : (0:Nat)=1 := by
      simpa only [he,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨t,A,hWord⟩ := List.exists_cons_of_ne_nil hTne
  have hA : bounded A := fun x hx => hT x
    (by rw [hWord]; exact List.mem_cons_of_mem t hx)
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hHead := terminal16_head_bounds ((t::A)++[4,10]) 1
    (by simpa only [hWord] using hState)
  have ht : t≤11 := by
    simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hHead.2
  have hPort : (t+r)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  have htCases : t=9 ∨ t=10 ∨ t=11 := by omega
  let g := (t+1)%10+(t+r)%10
  let K := aligned A ((t+1)/10) 0
  have hg : g≤4 := by
    have hrCases : r=0 ∨ r=1 := by omega
    rcases htCases with rfl|rfl|rfl <;>
      rcases hrCases with hr0|hr1 <;>
      dsimp only [g] <;> omega
  have hImage : aligned T 1 0=g::K := by
    rw [hWord,aligned_cons] <;> rfl
  have hK : bounded K := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hKr : exitCarry K.reverse 0≤1 :=
    exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hRear : exitCarry (aligned T 1 0).reverse 0=0 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (g+exitCarry K.reverse 0)/10=0
    omega
  have hCut := hMap
  rw [hRear,hImage,padded_scan_cons] at hCut
  have hMod : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hCell : g+2=v := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hMod] using hh
  omega

private theorem state_nine_phase50_seven_large_preimage
    (S Y : List Nat) (v : Nat) (hv : 7≤v)
    (hS : bounded S) (hI : bounded (aligned S 1 0))
    (hReverse : exitCarry S.reverse 0=1)
    (hState : Terminal16State (S++[4,10]) 9)
    (hMap : paddedScan (aligned S 1 0) 0 0
      (5+exitCarry (aligned S 1 0).reverse 0) 8=(7::v::Y)++[16]) :
    ∃ z V, z≤9 ∧ S=15::z::V := by
  have hSne : S≠[] := by
    intro he
    have hz : (0:Nat)=1 := by
      simpa only [he,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨s,T,hWord⟩ := List.exists_cons_of_ne_nil hSne
  have hs : s≤18 := hS s (by rw [hWord]; exact List.mem_cons_self)
  have hT : bounded T := fun x hx => hS x
    (by rw [hWord]; exact List.mem_cons_of_mem s hx)
  let r := exitCarry T.reverse 0
  have hr : r≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hPort : (s+r)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  let g := (s+1)%10+(s+r)%10
  let K := aligned T ((s+1)/10) 0
  have hImage : aligned S 1 0=g::K := by
    rw [hWord,aligned_cons] <;> rfl
  have hK : bounded K := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hRear : exitCarry (g::K).reverse 0=(g+q)/10 := by
    rw [List.reverse_cons,exit_append] <;> rfl
  have hCut := hMap
  rw [hImage,padded_scan_cons] at hCut
  have hCell : g%10+(5+(g+q)/10)=7 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,hRear] using hh
  have hRest : paddedScan K (g/10) 0 ((g+q)%10) 8=(v::Y)++[16] := by
    have hh := congrArg (fun L : List Nat => L.tail) hCut
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero] using hh
  rcases first_seven_scalar s r q g hs hr hq hPort rfl hCell with
    ⟨hs10,hr1,hg2⟩|⟨hs15,hr0,hg11⟩
  · have hKI : K=aligned T 1 0 := by
      simp only [K,hs10,Nat.reduceAdd,Nat.reduceDiv]
    have hStateT : Terminal16State (T++[4,10]) 1 :=
      terminal16_normal_step (T++[4,10]) 9 10
        (by simpa only [hWord,hs10,List.cons_append] using hState)
        (by decide) (by decide)
    have hMod : (2+q)%10=2+q := by omega
    have hRest0 : paddedScan K 0 0 (2+q) 8=(v::Y)++[16] := by
      simpa only [hg2,Nat.reduceDiv,hMod] using hRest
    exact False.elim (state_one_phase50_large_second_impossible T Y v hv hT
      (by simpa only [hKI] using hK) hr1 hStateT
      (by simpa only [q,hKI] using hRest0))
  · have hTne : T≠[] := by
      intro he
      have hh := congrArg List.length hRest
      rw [padded_scan_length] at hh
      change (aligned T ((s+1)/10) 0).length+1=((v::Y)++[16]).length at hh
      rw [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
      simp only [he,List.length_nil,List.length_append,List.length_cons] at hh
      omega
    obtain ⟨z,V,hTWord⟩ := List.exists_cons_of_ne_nil hTne
    have hZport : (z+exitCarry V.reverse 0)/10=0 := by
      simpa only [r,hTWord,List.reverse_cons,exit_append,exitCarry] using hr0
    refine ⟨z,V,by omega,?_⟩
    simpa only [hs15,hTWord] using hWord

/-- Complete original phase50 predecessor, retaining the terminal suffix. -/
theorem phase50_original_state_seven_large_preimage
    (R Y : List Nat) (v : Nat) (hv : 7≤v)
    (hR : bounded R)
    (hI : bounded (aligned (8::R) 0 0))
    (hReverse : exitCarry R.reverse 0=1)
    (hState : Terminal16State ((7::8::R)++[4,10]) 2)
    (hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::7::v::Y)++[16]) :
    ∃ z V, z≤9 ∧ R=12::15::z::V := by
  have hFive : Terminal16State ((8::R)++[4,10]) 5 :=
    terminal16_normal_step ((8::R)++[4,10]) 2 7
      (by simpa only [List.cons_append] using hState)
      (by decide) (by decide)
  have hThree : Terminal16State (R++[4,10]) 3 :=
    terminal16_normal_step (R++[4,10]) 5 8
      (by simpa only [List.cons_append] using hFive)
      (by decide) (by decide)
  obtain ⟨S,hS,hSI,hCases⟩ :=
    phase50_head_eight_fourteen_thirteen_preimage R (7::v::Y)
      hR hI hReverse hMap
  rcases hCases with ⟨hWord,hSr,hRest⟩|⟨hWord,hSr,hRest⟩
  · have hNine : Terminal16State (S++[4,10]) 9 :=
      terminal16_normal_step (S++[4,10]) 3 12
        (by simpa only [hWord,List.cons_append] using hThree)
        (by decide) (by decide)
    obtain ⟨z,V,hz,hSWord⟩ := state_nine_phase50_seven_large_preimage
      S Y v hv hS hSI hSr hNine hRest
    refine ⟨z,V,hz,?_⟩
    simpa only [hSWord] using hWord
  · have hh := terminal16_head_bounds ((17::S)++[4,10]) 3
      (by simpa only [hWord] using hThree)
    have hz : (17:Nat)≤13 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh.2
    omega

/-- The phase47 prefix belongs to the SAME returning history as phase51. -/
theorem phase51_seven_large_second_original_history_impossible
    (Q : Nat → List Nat) (C X Y F : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y)
    (h47word : Q 47=16::11::8::F) : False := by
  let R : List Nat := (Q 49).drop 2
  have h49 := phase51_prefix_forces_phase49_eight Q C X h51
  have hWord49 : Q 49=7::8::R := h49.word49
  have hR : bounded R := h49.bounded49_tail
  have hReverse : exitCarry R.reverse 0=1 := h49.reverse49_tail
  have hState : Terminal16State ((7::8::R)++[4,10]) 2 := by
    simpa only [hWord49] using h49.phase48.state49
  have hEdge49 := h51.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at hEdge49
  have hAligned50 := phase49_four_aligned (Q 49) (Q 50) hEdge49
  have hReverseEight : exitCarry (8::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hWord50 : Q 50=15::aligned (8::R) 0 0 := by
    calc
      Q 50=aligned (Q 49) 1 0 := hAligned50.2.2
      _=aligned (7::8::R) 1 0 :=
        congrArg (fun W : List Nat => aligned W 1 0) hWord49
      _=15::aligned (8::R) 0 0 := by
        simpa only [hReverseEight,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
          using (aligned_cons 7 (8::R) 1 0)
  have hTail50 : (Q 50).tail=aligned (8::R) 0 0 := by
    simpa only [List.tail_cons] using congrArg List.tail hWord50
  have hEdge50 := h51.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at hEdge50
  have hBound50 : bounded (Q 50) :=
    fun z hz => hEdge50.1 z (List.mem_append_left _ hz)
  have hImage : bounded (aligned (8::R) 0 0) := by
    intro z hz
    exact hBound50 z
      (by simpa only [hWord50] using (List.mem_cons_of_mem 15 hz))
  have hBit : exitCarry (aligned (8::R) 0 0).reverse 0≤1 :=
    exit_bound (aligned (8::R) 0 0).reverse 0 (by decide)
      (fun z hz => hImage z (List.mem_reverse.mp hz))
  have hMod : (15+exitCarry (aligned (8::R) 0 0).reverse 0)%10=
      5+exitCarry (aligned (8::R) 0 0).reverse 0 := by omega
  have hResidual : phase50SevenResidual (aligned (8::R) 0 0) 15=
      (14::13::7::v::Y)++[16] := by
    simpa only [hTail50,hX] using h51.residual50
  have hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::7::v::Y)++[16] := by
    simpa only [phase50SevenResidual,paddedScan,hMod] using hResidual
  obtain ⟨z,V,hz,hRWord⟩ := phase50_original_state_seven_large_preimage
    R Y v hv hR hImage hReverse hState hMap
  have h49word : Q 49=7::8::12::15::z::V := by
    simpa only [hRWord] using hWord49
  exact returning_phase47_eight_phase49_fifteen_small_impossible
    Q F V z hz h51.returning h47word h49word

#print axioms phase50_original_state_seven_large_preimage
#print axioms phase51_seven_large_second_original_history_impossible
end PhaseFiftySevenLargeOriginalK7Exclusion
end UniformCapLeftTailDynamics
