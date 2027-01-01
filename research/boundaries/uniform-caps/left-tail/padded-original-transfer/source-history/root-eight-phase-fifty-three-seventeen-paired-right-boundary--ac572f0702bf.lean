import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenReflectedTailChain
import P196.UniformCapLeftTailDynamics.RootEightPaddedTenReflectedBoundary

/-! The same head17 trace couples both terminal10 right boundaries to
the retained phase59/61 right-end rows. Source and prefix nonemptiness
come from complete-map lengths, and the last15 excess case is preserved.
Its phase57 predecessor must end in12, never16.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseSixtyOneReflectedBoundary
open PhaseFiftyThreeSeventeenReflectedTailChain PaddedScanReflection PaddedTenReflectedBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenPairedRightBoundary

private theorem sixteen_source_last_target_head_bound
    (X Y P : List Nat) (b f : Nat) (J : List Nat)
    (h : AlignedElevenTerminalTenRightData X Y b 16 P)
    (hY : Y.reverse=f::J) (hJne : J≠[]) : f≤14 := by
  have hu : exitCarry P.reverse 1=1 := by
    rcases h.rows with hh|hh
    · omega
    · exact hh.2
  let I := aligned P 1 1
  let q := exitCarry I.reverse 0
  have hq : q≤1 := h.image_tail_exit_bound
  have hMod : (14+q)%10=4+q := by
    rw [Nat.mod_eq_sub_mod (show 10≤14+q by omega),
      Nat.mod_eq_of_lt (show 14+q-10<10 by omega)]
    omega
  have hMap : paddedScan I 1 0 (4+q) b=Y.reverse := by
    have hh := h.full_reverse_tail
    change paddedScan I ((2*16+exitCarry P.reverse 1-19+1)/10) 0
      ((2*16+exitCarry P.reverse 1-19+q)%10) b=Y.reverse at hh
    simpa only [hu,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,hMod]
      using hh
  cases hI : I with
  | nil =>
    have hl := congrArg List.length hMap
    simp only [padded_scan_length,hI,List.length_nil,hY,List.length_cons] at hl
    have hJLength : J.length=0 := by omega
    exact False.elim (hJne (List.eq_nil_of_length_eq_zero hJLength))
  | cons g V =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simp only [hI,padded_scan_cons,hY,List.headD_cons] at hh
    have hm : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

structure SeventeenPairedRightBoundaryData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T : List Nat) : Prop where
  earlier : SeventeenReflectedTailData Q C D E F K R A B a f J H
  boundary58 : AlignedElevenTerminalTenRightData E F 5 last57 P
  boundary64 : ∃ U, AlignedElevenTerminalTenRightData (Q 63) (Q 65) 3 last63 U
  forward57_tail : exitCarry E 1=1
  length57_prefix : P.length=J.length
  nonempty57_prefix : P≠[]
  forward57_prefix : exitCarry P 1=1
  reverse_word63_tail : R.reverse=last63::T
  word63_tail : R=T.reverse++[last63]
  bounded63_prefix : bounded T
  length63_prefix : T.length=H.length
  nonempty63_prefix : T≠[]
  forward63_prefix : exitCarry T 1=1
  rows63 : (last63=12 ∧ exitCarry T.reverse 0=0) ∨
    (last63=16 ∧ exitCarry T.reverse 0=1)
  right_state57_tail : Terminal16State (E.reverse++[17]) 8
  right_state57_prefix_twelve : last57=12 → Terminal16State (P++[17]) 4
  right_state57_prefix_sixteen : last57=16 → Terminal16State (P++[17]) 8
  right_state63_tail : Terminal16State (R.reverse++[8,10]) 8
  right_state63_prefix_twelve : last63=12 → Terminal16State (T++[8,10]) 4
  right_state63_prefix_sixteen : last63=16 → Terminal16State (T++[8,10]) 8
  excess15_predecessor : f=15 → last57=12
  sixteen_predecessor_rows : last57=16 → f=10 ∨ f=12

theorem phase53_head17_paired_right_boundaries
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (h : SeventeenReflectedTailData Q C D E F K R A B a f J H) :
    ∃ last57 last63 P T,
      SeventeenPairedRightBoundaryData Q C D E F K R A B a f J H last57 last63 P T := by
  have h58 : paddedScan (aligned E 1 1) 0 1
      (5+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.earlier.residual58
  have hEFLength : E.length=F.length := by
    have hh := congrArg List.length h58
    rw [padded_scan_length,aligned_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hFne : F≠[] := by
    intro hz
    have hh := h.reverse_word59_tail
    simp only [hz,List.reverse_nil] at hh
    cases hh
  have hEne : E≠[] := by
    intro hz
    have hFLength : F.length=0 := by simpa only [hz,List.length_nil] using hEFLength.symm
    exact hFne (List.eq_nil_of_length_eq_zero hFLength)
  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Word,hMap58,h59Forward,h59Reverse,h60Word,hMap60⟩ :=
      h.earlier.earlier.earlier.later
  have h57 : Q 57=8::12::E := by
    simpa only [Nat.reduceAdd] using h.earlier.earlier.phase57
  have hEForward : exitCarry E 1=1 := by
    simpa only [h57,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h57Forward
  obtain ⟨last57,P,hE⟩ := aligned_eleven_terminal_ten_reflected_boundary
    E F 5 h.earlier.earlier.second_bounded h.earlier.earlier.image58_bounded
    hEne hEForward h58
  have hPDiv : (last57+1)/10=1 := by
    rcases hE.rows with hh|hh <;> simp only [hh.1,Nat.reduceAdd,Nat.reduceDiv]
  have hPForward : exitCarry P 1=1 := by
    have hh := h.earlier.earlier.second_port.symm
    simpa only [hE.reverse_word,exitCarry,hPDiv] using hh
  have hPLength : P.length=J.length := by
    have hEL := congrArg List.length hE.reverse_word
    have hFL := congrArg List.length h.reverse_word59_tail
    simp only [List.length_reverse,List.length_cons] at hEL hFL
    omega
  have hPne : P≠[] := by
    intro hz
    have hJLength : J.length=0 := by simpa only [hz,List.length_nil] using hPLength.symm
    exact h.nonempty59_prefix (List.eq_nil_of_length_eq_zero hJLength)
  have hQ63ne : Q 63≠[] := by
    intro hz
    have hh := h.earlier.word63
    rw [hz] at hh
    cases hh
  have hImage63 : bounded (aligned (Q 63) 1 1) := by
    simpa only [h.earlier.frames61_64.full63] using h.earlier.frames61_64.bounded64
  have h64 : paddedScan (aligned (Q 63) 1 1) 0 1
      (3+exitCarry (aligned (Q 63) 1 1).reverse 1) 4=Q 65++[10] := by
    simpa only [h.earlier.frames61_64.full63] using h.earlier.frames61_64.full64
  obtain ⟨last63,U,hRBoundary⟩ := aligned_eleven_terminal_ten_reflected_boundary
    (Q 63) (Q 65) 3 h.earlier.frames61_64.bounded63 hImage63 hQ63ne
    h.earlier.frames61_64.forward63 h64
  have hRReverseNe : R.reverse≠[] := by
    intro hz
    have hh := congrArg List.reverse hz
    simp only [List.reverse_reverse,List.reverse_nil] at hh
    exact h.earlier.nonempty63_tail hh
  obtain ⟨r,T,hRReverse⟩ := List.exists_cons_of_ne_nil hRReverseNe
  have hQ63Reverse : (Q 63).reverse=r::(T++[8]) := by
    simp only [h.earlier.word63,List.reverse_cons,hRReverse,List.cons_append]
  have hSame : last63::U=r::(T++[8]) := hRBoundary.reverse_word.symm.trans hQ63Reverse
  have hr : r=last63 := (List.cons.inj hSame).1.symm
  subst r
  have hUWord : U=T++[8] := (List.cons.inj hSame).2
  have hUPort : exitCarry U.reverse 1=exitCarry T.reverse 0 := by
    simp only [hUWord,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hRRows : (last63=12 ∧ exitCarry T.reverse 0=0) ∨
      (last63=16 ∧ exitCarry T.reverse 0=1) := by
    simpa only [hUPort] using hRBoundary.rows
  have hRWord : R=T.reverse++[last63] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hRReverse
  have hT : bounded T := by
    intro x hx
    apply h.earlier.bounded63_tail x
    apply List.mem_reverse.mp
    rw [hRReverse]
    exact List.mem_cons_of_mem last63 hx
  have hTDiv : (last63+1)/10=1 := by
    rcases hRRows with hh|hh <;> simp only [hh.1,Nat.reduceAdd,Nat.reduceDiv]
  have hTForward : exitCarry T 1=1 := by
    simpa only [hRReverse,exitCarry,hTDiv] using h.earlier.reverse63_tail
  have hTLength : T.length=H.length := by
    have hRL := congrArg List.length hRReverse
    have hKL := congrArg List.length h.reverse_word61_tail
    simp only [List.length_reverse,List.length_cons] at hRL hKL
    have hRK := h.earlier.length63_tail
    omega
  have hTne : T≠[] := by
    intro hz
    have hHLength : H.length=0 := by simpa only [hz,List.length_nil] using hTLength.symm
    exact h.nonempty61_prefix (List.eq_nil_of_length_eq_zero hHLength)
  have h56 : paddedScan (aligned D 0 0) 1 0
      (8+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using h.earlier.earlier.residual56
  have hState56 := padded_scan_reflected_terminal_state
    (aligned D 0 0) (E++[16]) 1 0 8 8 h.earlier.earlier.image56_bounded
    (by decide) (by decide) (by decide) h56
  have hEWholeState : Terminal16State (16::(E.reverse++[17])) 8 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,Nat.add_zero,Nat.reduceAdd]
      using hState56
  have hEState : Terminal16State (E.reverse++[17]) 8 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (E.reverse++[17]) 8 16 hEWholeState (by decide) (by decide)
  have hPState12 : last57=12 → Terminal16State (P++[17]) 4 := by
    intro he
    have hh : Terminal16State (12::(P++[17])) 8 := by
      simpa only [hE.reverse_word,he,List.cons_append] using hEState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (P++[17]) 8 12 hh (by decide) (by decide)
  have hPState16 : last57=16 → Terminal16State (P++[17]) 8 := by
    intro he
    have hh : Terminal16State (16::(P++[17])) 8 := by
      simpa only [hE.reverse_word,he,List.cons_append] using hEState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (P++[17]) 8 16 hh (by decide) (by decide)
  obtain ⟨P61,hShared⟩ := h.shared
  have hRState : Terminal16State (R.reverse++[8,10]) 8 := by
    simpa only [h.earlier.word63,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append] using hShared.right_state63
  have hTState12 : last63=12 → Terminal16State (T++[8,10]) 4 := by
    intro hr12
    have hh : Terminal16State (12::(T++[8,10])) 8 := by
      simpa only [hRReverse,hr12,List.cons_append] using hRState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (T++[8,10]) 8 12 hh (by decide) (by decide)
  have hTState16 : last63=16 → Terminal16State (T++[8,10]) 8 := by
    intro hr16
    have hh : Terminal16State (16::(T++[8,10])) 8 := by
      simpa only [hRReverse,hr16,List.cons_append] using hRState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (T++[8,10]) 8 16 hh (by decide) (by decide)
  have hSixteen : last57=16 → f=10 ∨ f=12 := by
    intro he
    have hb : AlignedElevenTerminalTenRightData E F 5 16 P := by
      simpa only [he] using hE
    have hfBound := sixteen_source_last_target_head_bound E F P 5 f J hb h.reverse_word59_tail h.nonempty59_prefix
    rcases h.rows with hh|hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
    · omega
  have hExcess : f=15 → last57=12 := by
    intro hf
    rcases hE.rows with hh|hh
    · exact hh.1
    · have hhf := hSixteen hh.1
      omega
  refine ⟨last57,last63,P,T,?_⟩
  exact
    { earlier := h
      boundary58 := hE
      boundary64 := ⟨U,hRBoundary⟩
      forward57_tail := hEForward
      length57_prefix := hPLength
      nonempty57_prefix := hPne
      forward57_prefix := hPForward
      reverse_word63_tail := hRReverse
      word63_tail := hRWord
      bounded63_prefix := hT
      length63_prefix := hTLength
      nonempty63_prefix := hTne
      forward63_prefix := hTForward
      rows63 := hRRows
      right_state57_tail := hEState
      right_state57_prefix_twelve := hPState12
      right_state57_prefix_sixteen := hPState16
      right_state63_tail := hRState
      right_state63_prefix_twelve := hTState12
      right_state63_prefix_sixteen := hTState16
      excess15_predecessor := hExcess
      sixteen_predecessor_rows := hSixteen }

#print axioms phase53_head17_paired_right_boundaries
end PhaseFiftyThreeSeventeenPairedRightBoundary
end UniformCapLeftTailDynamics
