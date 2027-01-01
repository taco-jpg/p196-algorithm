import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenSevenNotNines
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySixSevenElevenDeficit

/-! SAME C14 following history excludes its T11 alternative.
The complete earlier record, literal states and all independent ports
remain retained; the two T10 alternatives are returned without a new guard.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFourteenSevenFollowing
open PhaseSixtyOneThirteenFourteenSevenNotNines PhaseFiftySixSevenElevenDeficit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenSevenTen

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem tail_append (W S : List Nat) (hW : W≠[]) :
    (W++S).tail=W.tail++S := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X => rfl

private theorem small_div (q : Nat) (hq : q≤1) : (2+q)/10=0 := by omega

private theorem small_mod (q : Nat) (hq : q≤1) : (2+q)%10=2+q := by omega

private theorem large_div (q : Nat) (hq : q≤1) : (15+q)/10=1 := by omega

private theorem large_mod (q : Nat) (hq : q≤1) : (15+q)%10=5+q := by omega

private theorem ten_eleven_impossible (T V : List Nat)
    (hWord : T=10::V) (hHead : T.headD 0=11) : False := by
  have hh : (10:Nat)=11 := by simpa only [hWord,List.headD_cons] using hHead
  exact (by decide : ¬((10:Nat)=11)) hh

theorem fourteen_seven_eleven_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenFollowingData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1)
    (hTHead : T.headD 0=11) : False := by
  have hEight := fourteen_seven_eleven_forces_nine_eight
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 h hTHead
  have hZWord : Z=9::8::Z.tail.tail := hEight.word63
  have hHigh :
      C2=10::C3 ∧ exitCarry C3.reverse 1=0 ∧ exitCarry D3.reverse 0=1 ∧
      E2=11::E3 ∧ exitCarry E3.reverse 1=0 ∧ T=11::T1 ∧
      Terminal16State (E3++[16,16]) 6 ∧ Terminal16State (T1++[10,13]) 2 := by
    rcases h.rows with hA|hB|hC
    · obtain ⟨_,_,_,_,_,hT10,_,_,_⟩ := hA
      exact False.elim (ten_eleven_impossible T T1 hT10 hTHead)
    · obtain ⟨_,_,_,_,_,hT10,_,_⟩ := hB
      exact False.elim (ten_eleven_impossible T T1 hT10 hTHead)
    · exact hC
  obtain ⟨hC2Ten,hC3Zero,hD3One,hE2Eleven,hE3Zero,hTEleven,hE3State,hT1State⟩ := hHigh
  have hDeep := h.earlier.earlier
  have hLate := h.earlier.earlier.earlier.earlier.earlier
  rcases hDeep.rows with hSix|hSeven
  · have hz := hSix.2.2.2.1
    have hh : (1:Nat)=0 := by
      simpa only [hE2Eleven,List.reverse_cons,exit_append,exitCarry,
        hE3Zero,Nat.reduceAdd,Nat.reduceDiv] using hz
    exact (by decide : ¬((1:Nat)=0)) hh
  · obtain ⟨hC7,hD7,hE8,hE2Reverse,hC2State,hD2State,hE2State,h54,h56,h58⟩ := hSeven
    have hDImage : aligned D2 0 0=15::aligned D3 0 0 := by
      rw [h.word55,aligned_cons,hD3One] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hD3I : bounded (aligned D3 0 0) := fun x hx =>
      hDeep.image55_following_bounded x
        (by rw [hDImage]; exact List.mem_cons_of_mem 15 hx)
    have hDq := reverse_bit (aligned D3 0 0) 0 hD3I (by decide)
    have hDPort : exitCarry (aligned D2 0 0).reverse 0=1 := by
      simpa only [hDImage,List.reverse_cons,exit_append,exitCarry] using large_div _ hDq
    have hDMod := large_mod (exitCarry (aligned D3 0 0).reverse 0) hDq
    have h56Cut := h56
    rw [hDPort,hDImage,padded_scan_cons] at h56Cut
    have h56Tail := congrArg List.tail h56Cut
    have h56Following : paddedScan (aligned D3 0 0) 1 0
        (5+exitCarry (aligned D3 0 0).reverse 0) 8=E3++[16] := by
      simpa only [hE2Eleven,List.cons_append,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hDMod] using h56Tail
    have hEImage : aligned E2 0 1=2::aligned E3 1 1 := by
      rw [hE2Eleven,aligned_cons,hE3Zero] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hE3I : bounded (aligned E3 1 1) := fun x hx =>
      hDeep.image57_following_bounded x
        (by rw [hEImage]; exact List.mem_cons_of_mem 2 hx)
    have hEq := reverse_bit (aligned E3 1 1) 1 hE3I (by decide)
    have hEPort : exitCarry (aligned E2 0 1).reverse 1=0 := by
      simpa only [hEImage,List.reverse_cons,exit_append,exitCarry] using small_div _ hEq
    have hEMod := small_mod (exitCarry (aligned E3 1 1).reverse 1) hEq
    have hTne : T≠[] := by
      intro hn
      have hh : (0:Nat)=11 := by simpa only [hn,List.headD_nil] using hTHead
      exact (by decide : ¬((0:Nat)=11)) hh
    have h58Cut := h58
    rw [hEPort,hEImage,padded_scan_cons] at h58Cut
    have h58Tail := congrArg List.tail h58Cut
    have h58Following : paddedScan (aligned E3 1 1) 0 1
        (2+exitCarry (aligned E3 1 1).reverse 1) 4=T.tail++[10] := by
      simpa only [List.tail_cons,tail_append T [10] hTne,
        Nat.reduceAdd,Nat.reduceDiv,hEMod] using h58Tail
    have hNineZero : exitCarry (9::Z).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hLate.forward.reverse63_following,
        Nat.reduceAdd,Nat.reduceDiv]
    have hImageR : aligned R 0 1=10::9::aligned Z 1 1 := by
      rw [hLate.forward.word63_tail,aligned_cons,hNineZero,aligned_cons,
        hLate.forward.reverse63_following] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hZI : bounded (aligned Z 1 1) := fun x hx =>
      hLate.forward.earlier.bounded63_image x
        (by rw [hImageR]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 hx))
    exact phase56_phase62_eleven_nine_eight_state_impossible D3 E3 T U Z Z.tail.tail
      h.bounded55 h.bounded57 hLate.bounded59_following hLate.bounded61_following
      hLate.forward.bounded63_following hD3I hE3I
      hLate.image59_following_bounded hLate.image61_following_bounded hZI
      hD3One hE3Zero hLate.reverse61_following hLate.forward.reverse63_following
      hLate.forward.image63_following_positive h.state55 hE3State
      hLate.state59_following hTHead hZWord
      h56Following h58Following hLate.residual60_following hLate.residual62_following

structure ThirteenFourteenSevenTenData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat) : Prop where
  earlier : ThirteenFourteenSevenFollowingData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
  word59_following : T=10::T1
  rows :
    (C2=9::C3 ∧ exitCarry C3.reverse 1=1 ∧ exitCarry D3.reverse 0=0 ∧
      E2=10::E3 ∧ exitCarry E3.reverse 1=1 ∧ T=10::T1 ∧
      Terminal16State (C3++[10,13]) 9 ∧
      Terminal16State (E3++[16,16]) 5 ∧ Terminal16State (T1++[10,13]) 1) ∨
    (C2=10::C3 ∧ exitCarry C3.reverse 1=0 ∧ exitCarry D3.reverse 0=0 ∧
      E2=10::E3 ∧ exitCarry E3.reverse 1=1 ∧ T=10::T1 ∧
      Terminal16State (E3++[16,16]) 5 ∧ Terminal16State (T1++[10,13]) 1)

theorem fourteen_seven_forces_ten
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenFollowingData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1) :
    ThirteenFourteenSevenTenData Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 := by
  rcases h.rows with hA|hB|hC
  · have hKeep := hA
    obtain ⟨_,_,_,_,_,hT10,_,_,_⟩ := hA
    exact { earlier := h, word59_following := hT10, rows := Or.inl hKeep }
  · have hKeep := hB
    obtain ⟨_,_,_,_,_,hT10,_,_⟩ := hB
    exact { earlier := h, word59_following := hT10, rows := Or.inr hKeep }
  · obtain ⟨_,_,_,_,_,hT11,_,_⟩ := hC
    have hHead : T.headD 0=11 := by simp only [hT11,List.headD_cons]
    exact False.elim (fourteen_seven_eleven_impossible
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 h hHead)

#print axioms fourteen_seven_eleven_impossible
#print axioms fourteen_seven_forces_ten
end PhaseSixtyOneThirteenFourteenSevenTen
end UniformCapLeftTailDynamics
