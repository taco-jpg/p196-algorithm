import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneReflectedBoundary

/-! The owned head17/state7 arm is coupled at the opposite ends of the
same complete58/60/62 maps. The phase59 tail ends in10,12 or15, with
the prefix inlet-one outlet and the actual phase61 last coefficient
retained in three correlated rows. All reflected residuals and literal
terminal states remain visible. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseSixtyOneReflectedBoundary
open PaddedScanReflection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenReflectedTailChain

private theorem reflected_sixty_scalar
    (f v q a g : Nat) (hf : f≤15) (hv : v≤1) (hq : q≤1)
    (hForward : (f+v)/10=1)
    (hImage : g=(f+1)%10+(f+v)%10)
    (hLast : a=4 ∨ a=8)
    (hHead : g%10+2+(g+q)/10=a) :
    (f=10 ∧ v=1 ∧ a=4) ∨
    (f=12 ∧ v=1 ∧ a=8) ∨
    (f=15 ∧ v=0 ∧ a=4) := by
  have hDecomp := Nat.mod_add_div (f+v) 10
  rw [hForward] at hDecomp
  have hNine : 9≤f := by omega
  by_cases hEqNine : f=9
  · have hvOne : v=1 := by omega
    have hGZero : g=0 := by
      simpa only [hEqNine,hvOne,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hDiv : q/10=0 := Nat.div_eq_of_lt (by omega)
    have haTwo : a=2 := by
      simpa only [hGZero,Nat.zero_add,Nat.add_zero,Nat.reduceMod,hDiv]
        using hHead.symm
    rcases hLast with ha|ha <;> omega
  · have hTen : 10≤f := by omega
    have hM1 : (f+1)%10=f+1-10 := by
      rw [Nat.mod_eq_sub_mod (show 10≤f+1 by omega),
        Nat.mod_eq_of_lt (show f+1-10<10 by omega)]
    have hM2 : (f+v)%10=f+v-10 := by
      rw [Nat.mod_eq_sub_mod (show 10≤f+v by omega),
        Nat.mod_eq_of_lt (show f+v-10<10 by omega)]
    have hLinear : g+19=2*f+v := by
      rw [hM1,hM2] at hImage
      omega
    have hG : g≤12 := by omega
    by_cases hLow : g<10
    · have hMod : g%10=g := Nat.mod_eq_of_lt hLow
      rw [hMod] at hHead
      have hLastBound : a≤8 := by rcases hLast with ha|ha <;> omega
      have hSix : g≤6 := by omega
      have hDiv : (g+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hDiv] at hHead
      rcases hLast with ha|ha
      · exact Or.inl ⟨by omega,by omega,ha⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,ha⟩)
    · have hTenG : 10≤g := by omega
      have hMod : g%10=g-10 := by
        rw [Nat.mod_eq_sub_mod hTenG,
          Nat.mod_eq_of_lt (show g-10<10 by omega)]
      have hDiv : (g+q)/10=1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hMod,hDiv] at hHead
      have haFour : a=4 := by rcases hLast with ha|ha <;> omega
      exact Or.inr (Or.inr ⟨by omega,by omega,haFour⟩)

structure SeventeenReflectedTailData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat) : Prop where
  earlier : SeventeenHeadSeventeenData Q C D E F K R A B
  shared : ∃ P, SixtyOneReflectedBoundaryData Q a P
  reverse_word61_tail : K.reverse=a::H
  word61_tail : K=H.reverse++[a]
  bounded61_prefix : bounded H
  nonempty61_prefix : H≠[]
  forward61_prefix : exitCarry H 0=1
  last61_rows : (a=4 ∧ exitCarry H.reverse 1=0) ∨
    (a=8 ∧ exitCarry H.reverse 1=1)
  reverse_word59_tail : F.reverse=f::J
  word59_tail : F=J.reverse++[f]
  bounded59_prefix : bounded J
  nonempty59_prefix : J≠[]
  forward59_prefix : exitCarry J 1=0
  forward59_tail : exitCarry F 1=1
  last59_bound : f≤15
  right_state59_tail : Terminal16State (F.reverse++[13]) 5
  right_state61_tail : Terminal16State (K.reverse++[15]) 2
  right_state61_prefix_four : a=4 → Terminal16State (H++[15]) 2
  right_state61_prefix_eight : a=8 → Terminal16State (H++[15]) 6
  right_state59_prefix_ten : f=10 → Terminal16State (J++[13]) 5
  right_state59_prefix_twelve : f=12 → Terminal16State (J++[13]) 7
  full_reverse58 : paddedScan (aligned E 1 1).reverse 1 0
    (4+exitCarry (aligned E 1 1) 0) 5=10::F.reverse
  full_reverse60 : paddedScan (aligned F 1 1).reverse 0 0
    (2+exitCarry (aligned F 1 1) 0) 7=K.reverse
  full_image60 : (aligned F 1 1).reverse=
    (2*f+exitCarry J.reverse 1-19)::aligned J 1 1
  bounded_image60 : bounded (aligned J 1 1)
  image60_exit_bound : exitCarry (aligned J 1 1).reverse 0≤1
  full_tail60 : paddedScan (aligned J 1 1)
    ((2*f+exitCarry J.reverse 1-19)/10) 0
    ((2*f+exitCarry J.reverse 1-19+exitCarry (aligned J 1 1).reverse 0)%10) 7=H
  rows :
    (f=10 ∧ exitCarry J.reverse 1=1 ∧ a=4 ∧ exitCarry H.reverse 1=0) ∨
    (f=12 ∧ exitCarry J.reverse 1=1 ∧ a=8 ∧ exitCarry H.reverse 1=1) ∨
    (f=15 ∧ exitCarry J.reverse 1=0 ∧ a=4 ∧ exitCarry H.reverse 1=0)

theorem phase53_head17_reflected_tail_chain
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    ∃ a f J H, SeventeenReflectedTailData Q C D E F K R A B a f J H := by
  obtain ⟨a,P,hRight⟩ := phase61_phase62_reflected_boundary Q h.frames61_64
  have h61 : Q 61=17::K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.phase61
  have hKne : K.reverse≠[] := by
    intro hz
    have hh := congrArg List.reverse hz
    simp only [List.reverse_reverse,List.reverse_nil] at hh
    exact h.earlier.final_nonempty hh
  obtain ⟨k,H,hKReverse⟩ := List.exists_cons_of_ne_nil hKne
  have h61Reverse : (Q 61).reverse=k::(H++[17]) := by
    simp only [h61,List.reverse_cons,hKReverse,List.cons_append]
  have hSame : a::P=k::(H++[17]) :=
    hRight.reverse_word61.symm.trans h61Reverse
  have hk : k=a := (List.cons.inj hSame).1.symm
  subst k
  have hPWord : P=H++[17] := (List.cons.inj hSame).2
  have hPort : exitCarry P.reverse 0=exitCarry H.reverse 1 := by
    simp only [hPWord,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hKRows : (a=4 ∧ exitCarry H.reverse 1=0) ∨
      (a=8 ∧ exitCarry H.reverse 1=1) := by
    simpa only [hPort] using hRight.rows
  have hLast : a=4 ∨ a=8 := hKRows.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
  have hKWord : K=H.reverse++[a] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hKReverse
  have hH : bounded H := by
    intro x hx
    apply h.earlier.final_bounded x
    apply List.mem_reverse.mp
    rw [hKReverse]
    exact List.mem_cons_of_mem a hx
  have hADiv : a/10=0 := Nat.div_eq_of_lt (by rcases hLast with ha|ha <;> omega)
  have hHForward : exitCarry H 0=1 := by
    have hh := h.reverse61_tail
    simpa only [hKReverse,exitCarry,Nat.add_zero,hADiv] using hh
  have hHne : H≠[] := by
    intro hz
    have hh : (0:Nat)=1 := by simpa only [hz,exitCarry] using hHForward
    omega
  have hFne : F≠[] := by
    intro hz
    have hh : (6:Nat)≤0 := by simpa only [hz,List.headD_nil] using h.source59_head_lower
    omega
  have hFRevNe : F.reverse≠[] := by
    intro hz
    have hh := congrArg List.reverse hz
    simp only [List.reverse_reverse,List.reverse_nil] at hh
    exact hFne hh
  obtain ⟨f,J,hFReverse⟩ := List.exists_cons_of_ne_nil hFRevNe
  have hFWord : F=J.reverse++[f] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hFReverse
  have hJ : bounded J := by
    intro x hx
    apply h.earlier.third_bounded x
    apply List.mem_reverse.mp
    rw [hFReverse]
    exact List.mem_cons_of_mem f hx
  have h58 : paddedScan (aligned E 1 1) 0 1
      (5+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.residual58
  have h60 : paddedScan (aligned F 1 1) 0 0
      (7+exitCarry (aligned F 1 1).reverse 0) 2=K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.residual60
  have hReverse58 : paddedScan (aligned E 1 1).reverse 1 0
      (4+exitCarry (aligned E 1 1) 0) 5=10::F.reverse := by
    have hh := congrArg List.reverse h58
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append] using hh
  have hReverse60 : paddedScan (aligned F 1 1).reverse 0 0
      (2+exitCarry (aligned F 1 1) 0) 7=K.reverse := by
    have hh := congrArg List.reverse h60
    simpa only [padded_scan_reverse_carry_shift] using hh
  have hState58 := padded_scan_reflected_terminal_state
    (aligned E 1 1) (F++[10]) 0 1 5 4 h.earlier.image58_bounded
    (by decide) (by decide) (by decide) h58
  have hState58Word : Terminal16State (10::(F.reverse++[13])) 5 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,Nat.reduceAdd] using hState58
  have hFState : Terminal16State (F.reverse++[13]) 5 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (F.reverse++[13]) 5 10 hState58Word (by decide) (by decide)
  have hKState : Terminal16State (K.reverse++[15]) 2 := by
    simpa only [Nat.reduceAdd] using
      padded_scan_reflected_terminal_state (aligned F 1 1) K 0 0 7 2
        h.earlier.image60_bounded (by decide) (by decide) (by decide) h60
  have hf : f≤15 := by
    have hh := (terminal16_head_bounds (F.reverse++[13]) 5 hFState).2
    simpa only [hFReverse,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Word,hMap58,h59Forward,h59Reverse,h60Word,hMap60⟩ :=
    h.earlier.earlier.later
  have h59 : Q 59=14::13::F := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.phase59
  have hFForward : exitCarry F 1=1 := by
    simpa only [h59,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h59Forward
  let v := exitCarry J.reverse 1
  have hv : v≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hForward : (f+v)/10=1 := by
    have hh := hFForward
    rw [hFWord] at hh
    simpa only [exit_append,exitCarry] using hh
  let g := (f+1)%10+(f+v)%10
  let I := aligned J ((f+1)/10) 1
  have hImage : (aligned F 1 1).reverse=g::I := by
    calc
      (aligned F 1 1).reverse=aligned F.reverse 1 1 := aligned_reverse_exact F 1 1
      _=aligned (f::J) 1 1 := congrArg (fun W => aligned W 1 1) hFReverse
      _=g::I := by simpa only [g,I,v] using aligned_cons f J 1 1
  have hI : bounded I := by
    intro x hx
    apply h.earlier.image60_bounded x
    apply List.mem_reverse.mp
    rw [hImage]
    exact List.mem_cons_of_mem g hx
  let w := exitCarry I.reverse 0
  have hw : w≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hCarry : exitCarry (aligned F 1 1) 0=(g+w)/10 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 0) hImage
    simpa only [List.reverse_reverse,List.reverse_cons,exit_append,exitCarry] using hh
  have hCons := hReverse60
  rw [hImage,padded_scan_cons,hKReverse] at hCons
  have hHead := (List.cons.inj hCons).1
  have hScalar : g%10+2+(g+w)/10=a := by
    rw [hCarry] at hHead
    simpa only [Nat.add_zero,Nat.add_assoc] using hHead
  have hRows := reflected_sixty_scalar f v w a g hf hv hw hForward rfl hLast hScalar
  have hfTen : 10≤f := by rcases hRows with hh|hh|hh <;> omega
  have hFDiv : (f+1)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hIFull : I=aligned J 1 1 := by simp only [I,hFDiv]
  have hGLinear : g=2*f+v-19 := by
    rcases hRows with hh|hh|hh <;>
      simp only [g,hh.1,hh.2.1,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceMod]
  have hImageFull : (aligned F 1 1).reverse=
      (2*f+exitCarry J.reverse 1-19)::aligned J 1 1 := by
    simpa only [hIFull,hGLinear,v] using hImage
  have hJImage : bounded (aligned J 1 1) := by simpa only [hIFull] using hI
  have hJImagePort : exitCarry (aligned J 1 1).reverse 0≤1 := by
    simpa only [w,hIFull] using hw
  have hTail : paddedScan (aligned J 1 1)
      ((2*f+exitCarry J.reverse 1-19)/10) 0
      ((2*f+exitCarry J.reverse 1-19+exitCarry (aligned J 1 1).reverse 0)%10) 7=H := by
    simpa only [Nat.add_zero,hIFull,hGLinear,v,w] using (List.cons.inj hCons).2
  have hJForward : exitCarry J 1=0 := by
    have hh := h.earlier.third_port.symm
    simpa only [hFReverse,exitCarry,hFDiv] using hh
  have hJne : J≠[] := by
    intro hz
    have hh : (1:Nat)=0 := by simpa only [hz,exitCarry] using hJForward
    omega
  have hHState4 : a=4 → Terminal16State (H++[15]) 2 := by
    intro ha
    have hs : Terminal16State (4::(H++[15])) 2 := by
      simpa only [hKReverse,ha,List.cons_append] using hKState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (H++[15]) 2 4 hs (by decide) (by decide)
  have hHState8 : a=8 → Terminal16State (H++[15]) 6 := by
    intro ha
    have hs : Terminal16State (8::(H++[15])) 2 := by
      simpa only [hKReverse,ha,List.cons_append] using hKState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (H++[15]) 2 8 hs (by decide) (by decide)
  have hJState10 : f=10 → Terminal16State (J++[13]) 5 := by
    intro hf10
    have hs : Terminal16State (10::(J++[13])) 5 := by
      simpa only [hFReverse,hf10,List.cons_append] using hFState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (J++[13]) 5 10 hs (by decide) (by decide)
  have hJState12 : f=12 → Terminal16State (J++[13]) 7 := by
    intro hf12
    have hs : Terminal16State (12::(J++[13])) 5 := by
      simpa only [hFReverse,hf12,List.cons_append] using hFState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (J++[13]) 5 12 hs (by decide) (by decide)
  have hCoupled :
      (f=10 ∧ exitCarry J.reverse 1=1 ∧ a=4 ∧ exitCarry H.reverse 1=0) ∨
      (f=12 ∧ exitCarry J.reverse 1=1 ∧ a=8 ∧ exitCarry H.reverse 1=1) ∨
      (f=15 ∧ exitCarry J.reverse 1=0 ∧ a=4 ∧ exitCarry H.reverse 1=0) := by
    rcases hRows with hh|hh|hh <;> rcases hKRows with hk|hk
    all_goals simp only [v] at hh
    all_goals omega
  refine ⟨a,f,J,H,?_⟩
  exact
    { earlier := h
      shared := ⟨P,hRight⟩
      reverse_word61_tail := hKReverse
      word61_tail := hKWord
      bounded61_prefix := hH
      nonempty61_prefix := hHne
      forward61_prefix := hHForward
      last61_rows := hKRows
      reverse_word59_tail := hFReverse
      word59_tail := hFWord
      bounded59_prefix := hJ
      nonempty59_prefix := hJne
      forward59_prefix := hJForward
      forward59_tail := hFForward
      last59_bound := hf
      right_state59_tail := hFState
      right_state61_tail := hKState
      right_state61_prefix_four := hHState4
      right_state61_prefix_eight := hHState8
      right_state59_prefix_ten := hJState10
      right_state59_prefix_twelve := hJState12
      full_reverse58 := hReverse58
      full_reverse60 := hReverse60
      full_image60 := hImageFull
      bounded_image60 := hJImage
      image60_exit_bound := hJImagePort
      full_tail60 := hTail
      rows := hCoupled }

#print axioms phase53_head17_reflected_tail_chain
end PhaseFiftyThreeSeventeenReflectedTailChain
end UniformCapLeftTailDynamics
