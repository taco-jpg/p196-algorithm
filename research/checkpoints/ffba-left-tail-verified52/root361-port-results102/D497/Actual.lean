import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenSevenFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySixSevenElevenDoubleNine
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenElevenNines

/-! SAME complete C14 high-row history excludes the double-nine alternative
and retains the actual nine-eight deficit branch with all earlier records.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFourteenSevenFollowing PhaseFiftySixSevenElevenDoubleNine
open PhaseSixtyOneThirteenElevenNines
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenFourteenSevenNotNines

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

theorem fourteen_seven_eleven_double_nine_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 Z2 : List Nat)
    (h : ThirteenFourteenSevenFollowingData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1)
    (hTHead : T.headD 0=11) (hZWord : Z=9::9::Z2) : False := by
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
    exact phase56_phase62_eleven_double_nine_impossible D3 E3 T U Z Z2
      h.bounded55 h.bounded57 hLate.bounded59_following hLate.bounded61_following
      hLate.forward.bounded63_following hD3I hE3I
      hLate.image59_following_bounded hLate.image61_following_bounded hZI
      hD3One hE3Zero hLate.reverse61_following hLate.forward.reverse63_following
      hLate.forward.image63_following_positive h.state55 hE3State hTHead hZWord
      h56Following h58Following hLate.residual60_following hLate.residual62_following

structure ThirteenFourteenSevenElevenEightData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat) : Prop where
  earlier : ThirteenFourteenSevenFollowingData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
  head59 : T.headD 0=11
  word63 : Z=9::8::Z.tail.tail
  bounded63_tail : bounded Z.tail
  image63_tail_bounded : bounded (aligned Z.tail 1 1)
  reverse63_tail : exitCarry Z.tail.reverse 1=0
  image63_tail_positive : exitCarry (aligned Z.tail 1 1).reverse 1=1
  state63_tail : Terminal16State (Z.tail++[16,16]) 9
  head63_tail : Z.tail.headD 0=8

theorem fourteen_seven_eleven_forces_nine_eight
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenFollowingData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1)
    (hTHead : T.headD 0=11) :
    ThirteenFourteenSevenElevenEightData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 := by
  have hLate := h.earlier.earlier.earlier.earlier.earlier
  obtain ⟨hZFirst,hZt,hZtI,hZtr,hZtIr,hZtS,hCases⟩ :=
    earlier_eleven_forces_forward_nine Q C D E F K X R A B Z T U A1 B1 N P hLate hTHead
  have hEight : Z.tail.headD 0=8 := by
    rcases hCases with h8|h9
    · exact h8
    · obtain ⟨hNines,_,_,_,_,_⟩ :=
        earlier_eleven_forward_nine_nine Q C D E F K X R A B Z T U A1 B1 N P
          hLate hTHead h9
      exact False.elim (fourteen_seven_eleven_double_nine_impossible
        Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
        Z.tail.tail h hTHead hNines)
  have hTailWord : Z.tail=8::Z.tail.tail := by
    cases he : Z.tail with
    | nil =>
      have hh : (0:Nat)=8 := by simpa only [he,List.headD_nil] using hEight
      exact False.elim ((by decide : ¬((0:Nat)=8)) hh)
    | cons x V =>
      have hx : x=8 := by simpa only [he,List.headD_cons] using hEight
      simp only [he,List.tail_cons,hx]
  exact {
    earlier := h
    head59 := hTHead
    word63 := hZFirst.trans (congrArg (List.cons 9) hTailWord)
    bounded63_tail := hZt
    image63_tail_bounded := hZtI
    reverse63_tail := hZtr
    image63_tail_positive := hZtIr
    state63_tail := hZtS
    head63_tail := hEight }

structure ThirteenFourteenSevenElevenEightTailData
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat) : Prop where
  earlier : ThirteenFourteenSevenElevenEightData
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1
  bounded63_following : bounded Z.tail.tail
  reverse63_following : exitCarry Z.tail.tail.reverse 1=1
  state63_following : Terminal16State (Z.tail.tail++[16,16]) 10
  image63_tail_word : aligned Z.tail 1 1=18::aligned Z.tail.tail 0 1
  image63_following_bounded : bounded (aligned Z.tail.tail 0 1)

theorem fourteen_seven_eleven_deficit_tail
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 : List Nat)
    (h : ThirteenFourteenSevenElevenEightData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1) :
    ThirteenFourteenSevenElevenEightTailData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 := by
  have hTailWord : Z.tail=8::Z.tail.tail := by
    have hh := congrArg List.tail h.word63
    simpa only [List.tail_cons] using hh
  have hY : bounded Z.tail.tail := fun x hx =>
    h.bounded63_tail x (by rw [hTailWord]; exact List.mem_cons_of_mem 8 hx)
  have hTransport :
      Terminal16State ((8::Z.tail.tail)++[16,16]) 9 :=
    Eq.mp (congrArg
      (fun W : List Nat => Terminal16State (W++[16,16]) 9) hTailWord) h.state63_tail
  have hState : Terminal16State (8::(Z.tail.tail++[16,16])) 9 := by
    simpa only [List.cons_append] using hTransport
  obtain ⟨hReverse,hNext⟩ := state_nine_eight_deficit_tail Z.tail.tail hY hState
  have hImage : aligned Z.tail 1 1=18::aligned Z.tail.tail 0 1 := by
    rw [hTailWord,aligned_cons,hReverse] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImageBound : bounded (aligned Z.tail.tail 0 1) := fun x hx =>
    h.image63_tail_bounded x (by rw [hImage]; exact List.mem_cons_of_mem 18 hx)
  exact {
    earlier := h
    bounded63_following := hY
    reverse63_following := hReverse
    state63_following := hNext
    image63_tail_word := hImage
    image63_following_bounded := hImageBound }

#print axioms fourteen_seven_eleven_double_nine_impossible
#print axioms fourteen_seven_eleven_forces_nine_eight
#print axioms fourteen_seven_eleven_deficit_tail
end PhaseSixtyOneThirteenFourteenSevenNotNines
end UniformCapLeftTailDynamics
