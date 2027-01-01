import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced
import P196.UniformCapLeftTailDynamics.RootEightPaddedScanReflection

/-! The same complete61--64 Returning trace has a rigid right boundary.
Reflection retains the entire phase62 map and its literal terminal16.
The last phase61 coefficient is4 or8, coupled to the actual forward
outlet of its prefix. No phase61 left-head or terminal-state premise is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PaddedScanReflection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneReflectedBoundary

private theorem right_boundary_scalar
    (a u q g : Nat) (hImage : g=2*a+u)
    (hu : u≤1) (hq : q≤1) (hSmall : a+u<10)
    (hHead : g%10+8+(g+q)/10=16) :
    (a=4 ∧ u=0) ∨ (a=8 ∧ u=1) := by
  have hg : g≤18 := by omega
  by_cases hLow : g<10
  · have hMod : g%10=g := Nat.mod_eq_of_lt hLow
    rw [hMod] at hHead
    have hEight : g≤8 := by omega
    have hDiv : (g+q)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hDiv] at hHead
    exact Or.inl ⟨by omega,by omega⟩
  · have hTen : 10≤g := by omega
    have hMod : g%10=g-10 := by
      rw [Nat.mod_eq_sub_mod hTen,Nat.mod_eq_of_lt (show g-10<10 by omega)]
    have hDiv : (g+q)/10=1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hMod,hDiv] at hHead
    exact Or.inr ⟨by omega,by omega⟩

structure SixtyOneReflectedBoundaryData
    (Q : Nat → List Nat) (a : Nat) (P : List Nat) : Prop where
  frames : SixtyOneSixtyFourReturningData Q
  reverse_word61 : (Q 61).reverse=a::P
  word61 : Q 61=P.reverse++[a]
  prefix_eq : P=(Q 61).reverse.tail
  prefix_nonempty : P≠[]
  bounded_prefix : bounded P
  last_bound : a≤18
  prefix_exit_bound : exitCarry P.reverse 0≤1
  rows : (a=4 ∧ exitCarry P.reverse 0=0) ∨
    (a=8 ∧ exitCarry P.reverse 0=1)
  full_reverse61 : (Q 62).reverse=
    (2*a+exitCarry P.reverse 0)::aligned P 0 0
  bounded_image : bounded (aligned P 0 0)
  image_exit_bound : exitCarry (aligned P 0 0).reverse 1≤1
  image_exit_eq : exitCarry (Q 62) 1=
    (2*a+exitCarry P.reverse 0+exitCarry (aligned P 0 0).reverse 1)/10
  full_reverse62 : paddedScan (Q 62).reverse 0 1
    (8+exitCarry (Q 62) 1) 1=16::(Q 63).reverse
  full_tail62 : paddedScan (aligned P 0 0)
    ((2*a+exitCarry P.reverse 0)/10) 1
    ((2*a+exitCarry P.reverse 0+exitCarry (aligned P 0 0).reverse 1)%10) 1=
      (Q 63).reverse
  right_state63 : Terminal16State ((Q 63).reverse++[10]) 8

theorem phase61_phase62_reflected_boundary
    (Q : Nat → List Nat) (h : SixtyOneSixtyFourReturningData Q) :
    ∃ a P, SixtyOneReflectedBoundaryData Q a P := by
  have hLength : 2≤(Q 61).length :=
    opposite_zero_exits_length (Q 61) h.forward61 h.reverse61
  have hNonempty : (Q 61).reverse≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_reverse,List.length_nil] at hl
    omega
  obtain ⟨a,P,hWord⟩ := List.exists_cons_of_ne_nil hNonempty
  have hForwardWord : Q 61=P.reverse++[a] := by
    have hh := congrArg List.reverse hWord
    simpa only [List.reverse_reverse,List.reverse_cons] using hh
  have hPrefix : P=(Q 61).reverse.tail := by
    simpa only [hWord,List.tail_cons] using (rfl : P=P)
  have hPNonempty : P≠[] := by
    intro hz
    have hl := congrArg List.length hWord
    simp only [List.length_reverse,List.length_cons,hz,List.length_nil] at hl
    omega
  have hRev61 : bounded (Q 61).reverse :=
    fun x hx => h.bounded61 x (List.mem_reverse.mp hx)
  have ha : a≤18 := hRev61 a (by rw [hWord]; exact List.mem_cons_self)
  have hP : bounded P :=
    fun x hx => hRev61 x (by rw [hWord]; exact List.mem_cons_of_mem a hx)
  let u := exitCarry P.reverse 0
  let G := aligned P 0 0
  let q := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound P.reverse 0 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hForward : (a+u)/10=0 := by
    have hh := h.forward61
    rw [hForwardWord] at hh
    simpa only [exit_append,exitCarry] using hh
  have hSmall : a+u<10 := by
    have hEq := Nat.mod_add_div (a+u) 10
    have hLt : (a+u)%10<10 := Nat.mod_lt (a+u) (by decide)
    rw [hForward] at hEq
    omega
  have hAMod : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hUMod : (a+u)%10=a+u := Nat.mod_eq_of_lt hSmall
  have hADiv : a/10=0 := Nat.div_eq_of_lt (by omega)
  have hImage : (Q 62).reverse=(2*a+u)::G := by
    calc
      (Q 62).reverse=(aligned (Q 61) 0 0).reverse :=
        congrArg List.reverse h.full61
      _=aligned (Q 61).reverse 0 0 := aligned_reverse_exact (Q 61) 0 0
      _=aligned (a::P) 0 0 := congrArg (fun W => aligned W 0 0) hWord
      _=(2*a+u)::G := by
        rw [aligned_cons]
        change ((a+0)%10+(a+u)%10)::aligned P ((a+0)/10) 0=
          (2*a+u)::aligned P 0 0
        simpa only [Nat.add_zero,hAMod,hUMod,hADiv] using
          congrArg (fun x : Nat => x::aligned P 0 0)
            (show a+(a+u)=2*a+u by omega)
  have hRev62 : bounded (Q 62).reverse :=
    fun x hx => h.bounded62 x (List.mem_reverse.mp hx)
  have hG : bounded G :=
    fun x hx => hRev62 x (by rw [hImage]; exact List.mem_cons_of_mem (2*a+u) hx)
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hCarry : exitCarry (Q 62) 1=(2*a+u+q)/10 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 1) hImage
    simpa only [List.reverse_reverse,List.reverse_cons,exit_append,exitCarry] using hh
  have hReverse : paddedScan (Q 62).reverse 0 1
      (8+exitCarry (Q 62) 1) 1=16::(Q 63).reverse := by
    have hh := congrArg List.reverse h.full62
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append] using hh
  have hCons := hReverse
  rw [hImage,padded_scan_cons] at hCons
  have hHead := (List.cons.inj hCons).1
  have hScalar : (2*a+u)%10+8+(2*a+u+q)/10=16 := by
    rw [hCarry] at hHead
    simpa only [Nat.add_zero,Nat.add_assoc] using hHead
  have hRows := right_boundary_scalar a u q (2*a+u) rfl hu hq hSmall hScalar
  have hTail : paddedScan G ((2*a+u)/10) 1 ((2*a+u+q)%10) 1=
      (Q 63).reverse := by
    simpa only [Nat.add_zero] using (List.cons.inj hCons).2
  have hWholeState := padded_scan_reflected_terminal_state
    (Q 62) (Q 63++[16]) 1 0 1 8
    h.bounded62 (by decide) (by decide) (by decide) h.full62
  have hState : Terminal16State (16::((Q 63).reverse++[10])) 8 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,Nat.reduceAdd]
      using hWholeState
  have hRightState : Terminal16State ((Q 63).reverse++[10]) 8 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step ((Q 63).reverse++[10]) 8 16 hState
        (by decide) (by decide)
  refine ⟨a,P,?_⟩
  exact
    { frames := h
      reverse_word61 := hWord
      word61 := hForwardWord
      prefix_eq := hPrefix
      prefix_nonempty := hPNonempty
      bounded_prefix := hP
      last_bound := ha
      prefix_exit_bound := hu
      rows := hRows
      full_reverse61 := hImage
      bounded_image := hG
      image_exit_bound := hq
      image_exit_eq := hCarry
      full_reverse62 := hReverse
      full_tail62 := hTail
      right_state63 := hRightState }

theorem returning_phase61_reflected_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ a P, SixtyOneReflectedBoundaryData Q a P := by
  exact phase61_phase62_reflected_boundary Q (phase61_phase64_returning_trace Q h)

#print axioms phase61_phase62_reflected_boundary
#print axioms returning_phase61_reflected_boundary
end PhaseSixtyOneReflectedBoundary
end UniformCapLeftTailDynamics
