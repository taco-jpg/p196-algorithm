import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase47Prefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveFifteenEightPreimage

/-! SAME original C14 history: original48 forces Q47 prefix16,11,4,3.
Original44 supplies the literal45 state; original46 then forces Q45 prefix8,9,5.
The deficit5/state6 step keeps the exact suffix[16,16] and gives state10.
No new realization or original-arrival premise. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyOneFortyFiveComplete PhaseFortySixFiftyComplete
open PhaseFortyEightTwelveFifteenEightPreimage
open PhaseSixtyOneThirteenFourteenPhase47Prefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenPhase45Prefix

private theorem padding_four_balance (c : Nat) : 4+c+1=5+c := by omega

private theorem eighteen_mod (c : Nat) (hc : c≤1) : (18+c)%10=8+c := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl|rfl <;> decide

structure ThirteenFourteenPhase45PrefixData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat) : Prop where
  earlier : ThirteenFourteenPhase47PrefixData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
  history41_45 : FortyOneFortyFiveTrace Q
  map42 : paddedScan (Q 42) 0 0 (5+exitCarry (Q 42).reverse 0) 2=Q 43++[4]
  map44 : paddedScan (Q 44) 1 0 (4+exitCarry (Q 44).reverse 0) 8=Q 45++[16]
  state43 : Terminal16State (Q 43++[4,10]) 5
  state45 : Terminal16State (Q 45++[16,16]) 5
  state45_drop2 : Terminal16State ((Q 45).drop 2++[16,16]) 6
  phase47_preimage : TwelveFifteenEightPreimageData
    ((Q 47).drop 2) (5::V) ((Q 47).drop 4)
  word47 : Q 47=16::11::4::3::(Q 47).drop 4
  word45 : Q 45=8::9::5::(Q 45).drop 3
  bounded45_drop3 : bounded ((Q 45).drop 3)
  reverse45_drop3 : exitCarry ((Q 45).drop 3).reverse 1=1
  state45_drop3 : Terminal16State ((Q 45).drop 3++[16,16]) 10

theorem fourteen_phase47_prefix_forces_phase45_five
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (h : ThirteenFourteenPhase47PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    ThirteenFourteenPhase45PrefixData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V := by
  have hPrior := h.phase47_preimage
  obtain ⟨J,hRaw⟩ := phase48_twelve_fifteen_eight_preimage
    ((Q 47).drop 2) (5::V) hPrior.bounded_remainder hPrior.bounded_remainder_image
    hPrior.remainder_reverse hPrior.remainder_forward hPrior.remainder_state hPrior.remainder_map
  have hWord47 : Q 47=16::11::4::3::J :=
    hPrior.source_word.trans (congrArg (fun W : List Nat => 16::11::W) hRaw.source_word)
  have hDrop47 : (Q 47).drop 4=J := by
    have hh := congrArg (fun W : List Nat => W.drop 4) hWord47
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have hCanonicalRaw : TwelveFifteenEightPreimageData
      ((Q 47).drop 2) (5::V) ((Q 47).drop 4) :=
    Eq.mp (congrArg (fun W : List Nat =>
      TwelveFifteenEightPreimageData ((Q 47).drop 2) (5::V) W) hDrop47.symm) hRaw
  have hCanonical47 : Q 47=16::11::4::3::(Q 47).drop 4 :=
    hWord47.trans (congrArg (fun W : List Nat => 16::11::4::3::W) hDrop47.symm)
  have hHistory : FortyOneFortyFiveTrace Q :=
    (returning_phase41_fortyfive_complete Q h.earlier.phase49.earlier.returning).2.2.2
  have hSaved := hHistory
  obtain ⟨hEdges,L0,h42,h43,h44,h45,h41f,h42word,h42prefix,h43f,h43r,h44word,
    h44prefix,h45image,h45word0,hL0,hL0Ne,hL0r,h45r0,h46word0⟩ := hHistory
  have hMap42 : paddedScan (Q 42) 0 0
      (5+exitCarry (Q 42).reverse 0) 2=Q 43++[4] := h42prefix
  have hMap44 : paddedScan (Q 44) 1 0
      (4+exitCarry (Q 44).reverse 0) 8=Q 45++[16] := h44prefix
  have hState43 : Terminal16State (Q 43++[4,10]) 5 := by
    have hs := padded_terminal16_state (Q 42) (Q 43++[4])
      0 0 (5+exitCarry (Q 42).reverse 0) 2 5
      h42 (by decide) (by decide) (by decide) rfl hMap42.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hState45 : Terminal16State (Q 45++[16,16]) 5 := by
    have hs := padded_terminal16_state (Q 44) (Q 45++[16])
      1 0 (4+exitCarry (Q 44).reverse 0) 8 5
      h44 (by decide) (by decide) (by decide)
      (padding_four_balance (exitCarry (Q 44).reverse 0)) hMap44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hState45Word : Terminal16State
      ((8::9::(Q 45).drop 2)++[16,16]) 5 :=
    Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[16,16]) 5) h.word45) hState45
  have hState45First : Terminal16State
      (8::(9::((Q 45).drop 2++[16,16]))) 5 := by
    simpa only [List.cons_append] using hState45Word
  have hState45One : Terminal16State (9::((Q 45).drop 2++[16,16])) 3 :=
    terminal16_normal_step (9::((Q 45).drop 2++[16,16])) 5 8 hState45First
      (by decide) (by decide)
  have hState45Two : Terminal16State ((Q 45).drop 2++[16,16]) 6 :=
    terminal16_normal_step ((Q 45).drop 2++[16,16]) 3 9 hState45One
      (by decide) (by decide)
  have hHistory46 := h.history46_50
  obtain ⟨hEdges46,L,h45word,hL,hLNe,hLr,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := hHistory46
  have hLWord : L=9::(Q 45).drop 2 := by
    have hh := congrArg List.tail (h45word.symm.trans h.word45)
    simpa only [List.tail_cons] using hh
  let G := aligned ((Q 45).drop 2) 0 1++[13+exitCarry ((Q 45).drop 2) 0]
  have hLiteral46 : Q 46=
      aligned (9::(Q 45).drop 2) 0 1++[13+exitCarry (9::(Q 45).drop 2) 0] :=
    h46word.trans (congrArg (fun W : List Nat => aligned W 0 1++[13+exitCarry W 0]) hLWord)
  have hWord46 : Q 46=18::G := by
    rw [hLiteral46,aligned_cons,h.reverse45_remainder] <;>
      simp only [exitCarry,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,List.cons_append,G]
  have hG : bounded G := by
    intro x hx
    exact h46 x (by rw [hWord46]; exact List.mem_cons_of_mem 18 hx)
  have hGbit : exitCarry G.reverse 1≤1 :=
    exit_bound G.reverse 1 (by decide) (fun x hx => hG x (List.mem_reverse.mp hx))
  have hReverse46 : exitCarry (Q 46).reverse 1=(18+exitCarry G.reverse 1)/10 := by
    rw [hWord46,List.reverse_cons,exit_append] <;> rfl
  have hMapG : paddedScan G 1 1
      (8+exitCarry G.reverse 1) 4=(11::4::3::J)++[10] := by
    have hc := h.map46
    rw [hReverse46,hWord46,padded_scan_cons,hWord47] at hc
    have ht := congrArg List.tail hc
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,
      eighteen_mod _ hGbit] using ht
  obtain ⟨hFive,hTail,hTailR,hTailState⟩ :=
    phase46_eleven_source_five ((Q 45).drop 2) (4::3::J)
      (13+exitCarry ((Q 45).drop 2) 0) h.bounded45_remainder hG
      h.reverse45_remainder hState45Two hMapG
  have hNew45 : Q 45=8::9::5::((Q 45).drop 2).tail :=
    h.word45.trans (congrArg (fun W : List Nat => 8::9::W) hFive)
  have hDrop45 : (Q 45).drop 3=((Q 45).drop 2).tail := by
    have hh := congrArg (fun W : List Nat => W.drop 3) hNew45
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have hCanonical45 : Q 45=8::9::5::(Q 45).drop 3 :=
    hNew45.trans (congrArg (fun W : List Nat => 8::9::5::W) hDrop45.symm)
  refine ⟨h,hSaved,hMap42,hMap44,hState43,hState45,hState45Two,
    hCanonicalRaw,hCanonical47,hCanonical45,?_,?_,?_⟩
  · exact Eq.mp (congrArg bounded hDrop45.symm) hTail
  · exact Eq.mp (congrArg (fun W : List Nat => exitCarry W.reverse 1=1) hDrop45.symm) hTailR
  · exact Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[16,16]) 10) hDrop45.symm) hTailState

#print axioms fourteen_phase47_prefix_forces_phase45_five
end PhaseSixtyOneThirteenFourteenPhase45Prefix
end UniformCapLeftTailDynamics
