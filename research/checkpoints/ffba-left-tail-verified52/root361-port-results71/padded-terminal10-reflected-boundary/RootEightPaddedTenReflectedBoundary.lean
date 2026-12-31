import P196.UniformCapLeftTailDynamics.RootEightPaddedScanReflection

/-! Exact right boundary for a complete aligned11 scan with terminal10.
The source nonempty hypothesis is explicit: an empty source at baseline5
would otherwise produce the literal singleton10. The source prefix may
remain empty. All actual reflected image carries and the full residual
map are retained. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PaddedScanReflection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedTenReflectedBoundary

private theorem terminal_ten_scalar
    (a u q g : Nat) (ha : a≤18) (hu : u≤1) (hq : q≤1)
    (hForward : (a+u)/10=1)
    (hImage : g=(a+1)%10+(a+u)%10)
    (hHead : (g+1)%10+4+(g+q)/10=10) :
    (a=12 ∧ u=0) ∨ (a=16 ∧ u=1) := by
  have hDecomp := Nat.mod_add_div (a+u) 10
  rw [hForward] at hDecomp
  have hNine : 9≤a := by omega
  by_cases hEqNine : a=9
  · have huOne : u=1 := by omega
    have hGZero : g=0 := by
      simpa only [hEqNine,huOne,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hDiv : q/10=0 := Nat.div_eq_of_lt (by omega)
    have hBad : (5:Nat)=10 := by
      simpa only [hGZero,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod,hDiv] using hHead
    omega
  · have hTen : 10≤a := by omega
    have hM1 : (a+1)%10=a+1-10 := by
      rw [Nat.mod_eq_sub_mod (show 10≤a+1 by omega),
        Nat.mod_eq_of_lt (show a+1-10<10 by omega)]
    have hM2 : (a+u)%10=a+u-10 := by
      rw [Nat.mod_eq_sub_mod (show 10≤a+u by omega),
        Nat.mod_eq_of_lt (show a+u-10<10 by omega)]
    have hLinear : g+19=2*a+u := by
      rw [hM1,hM2] at hImage
      omega
    have hG : g≤18 := by omega
    by_cases hLow : g<9
    · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hDiv : (g+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hMod,hDiv] at hHead
      exact Or.inl ⟨by omega,by omega⟩
    · by_cases hEqG : g=9
      · have hDiv : (9+q)/10≤1 := by omega
        have hBad : 4+(9+q)/10=10 := by
          simpa only [hEqG,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hHead
        omega
      · have hTenG : 10≤g := by omega
        have hMod : (g+1)%10=g+1-10 := by
          rw [Nat.mod_eq_sub_mod (show 10≤g+1 by omega),
            Nat.mod_eq_of_lt (show g+1-10<10 by omega)]
        have hDiv : (g+q)/10=1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hMod,hDiv] at hHead
        exact Or.inr ⟨by omega,by omega⟩

structure AlignedElevenTerminalTenRightData
    (X Y : List Nat) (b a : Nat) (P : List Nat) : Prop where
  source_bounded : bounded X
  image_bounded : bounded (aligned X 1 1)
  source_nonempty : X≠[]
  source_forward : exitCarry X 1=1
  full_map : paddedScan (aligned X 1 1) 0 1
    (b+exitCarry (aligned X 1 1).reverse 1) 4=Y++[10]
  reverse_word : X.reverse=a::P
  word : X=P.reverse++[a]
  bounded_prefix : bounded P
  last_bound : a≤18
  prefix_exit_bound : exitCarry P.reverse 1≤1
  rows : (a=12 ∧ exitCarry P.reverse 1=0) ∨
    (a=16 ∧ exitCarry P.reverse 1=1)
  full_image : (aligned X 1 1).reverse=
    (2*a+exitCarry P.reverse 1-19)::aligned P 1 1
  bounded_tail_image : bounded (aligned P 1 1)
  image_tail_exit_bound : exitCarry (aligned P 1 1).reverse 0≤1
  full_reverse_map : paddedScan (aligned X 1 1).reverse 1 0
    (4+exitCarry (aligned X 1 1) 0) b=10::Y.reverse
  full_reverse_tail : paddedScan (aligned P 1 1)
    ((2*a+exitCarry P.reverse 1-19+1)/10) 0
    ((2*a+exitCarry P.reverse 1-19+exitCarry (aligned P 1 1).reverse 0)%10) b=
      Y.reverse
  target_nonempty : Y≠[]
  reflected_state : b≤8 → Terminal16State (Y.reverse++[8+b]) 5

theorem aligned_eleven_terminal_ten_reflected_boundary
    (X Y : List Nat) (b : Nat)
    (hX : bounded X) (hImageBound : bounded (aligned X 1 1))
    (hNonempty : X≠[]) (hForward : exitCarry X 1=1)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (b+exitCarry (aligned X 1 1).reverse 1) 4=Y++[10]) :
    ∃ a P, AlignedElevenTerminalTenRightData X Y b a P := by
  have hReverseNonempty : X.reverse≠[] := by
    intro hz
    have hh := congrArg List.reverse hz
    simp only [List.reverse_reverse,List.reverse_nil] at hh
    exact hNonempty hh
  obtain ⟨a,P,hWord⟩ := List.exists_cons_of_ne_nil hReverseNonempty
  have hWordForward : X=P.reverse++[a] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hWord
  have hXReverse : bounded X.reverse :=
    fun x hx => hX x (List.mem_reverse.mp hx)
  have ha : a≤18 := hXReverse a (by rw [hWord]; exact List.mem_cons_self)
  have hP : bounded P :=
    fun x hx => hXReverse x (by rw [hWord]; exact List.mem_cons_of_mem a hx)
  let u := exitCarry P.reverse 1
  let g := (a+1)%10+(a+u)%10
  let G := aligned P ((a+1)/10) 1
  let q := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hForwardScalar : (a+u)/10=1 := by
    have hh := hForward
    rw [hWordForward] at hh
    simpa only [exit_append,exitCarry] using hh
  have hImage : (aligned X 1 1).reverse=g::G := by
    calc
      (aligned X 1 1).reverse=aligned X.reverse 1 1 := aligned_reverse_exact X 1 1
      _=aligned (a::P) 1 1 := congrArg (fun W => aligned W 1 1) hWord
      _=g::G := by simpa only [g,G,u] using aligned_cons a P 1 1
  have hG : bounded G := by
    intro x hx
    apply hImageBound x
    apply List.mem_reverse.mp
    rw [hImage]
    exact List.mem_cons_of_mem g hx
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hCarry : exitCarry (aligned X 1 1) 0=(g+q)/10 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 0) hImage
    simpa only [List.reverse_reverse,List.reverse_cons,exit_append,exitCarry] using hh
  have hReverseMap : paddedScan (aligned X 1 1).reverse 1 0
      (4+exitCarry (aligned X 1 1) 0) b=10::Y.reverse := by
    have hh := congrArg List.reverse hMap
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append] using hh
  have hCons := hReverseMap
  rw [hImage,padded_scan_cons] at hCons
  have hHead := (List.cons.inj hCons).1
  have hScalar : (g+1)%10+4+(g+q)/10=10 := by
    rw [hCarry] at hHead
    simpa only [Nat.add_assoc] using hHead
  have hRows := terminal_ten_scalar a u q g ha hu hq hForwardScalar rfl hScalar
  have hDiv : (a+1)/10=1 := by
    rcases hRows with hh|hh <;>
      simp only [hh.1,Nat.reduceAdd,Nat.reduceDiv]
  have hGFull : G=aligned P 1 1 := by simp only [G,hDiv]
  have hLinear : g=2*a+u-19 := by
    rcases hRows with hh|hh <;>
      simp only [g,hh.1,hh.2,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceMod]
  have hImageFull : (aligned X 1 1).reverse=
      (2*a+exitCarry P.reverse 1-19)::aligned P 1 1 := by
    simpa only [hGFull,hLinear,u] using hImage
  have hTailBound : bounded (aligned P 1 1) := by simpa only [hGFull] using hG
  have hTailPort : exitCarry (aligned P 1 1).reverse 0≤1 := by
    simpa only [q,hGFull] using hq
  have hTailMap : paddedScan (aligned P 1 1)
      ((2*a+exitCarry P.reverse 1-19+1)/10) 0
      ((2*a+exitCarry P.reverse 1-19+exitCarry (aligned P 1 1).reverse 0)%10) b=
        Y.reverse := by
    simpa only [hGFull,hLinear,u,q] using (List.cons.inj hCons).2
  have hYNonempty : Y≠[] := by
    intro hz
    have hl := congrArg List.length hMap
    rw [padded_scan_length,aligned_length] at hl
    simp only [hz,List.length_append,List.length_cons,List.length_nil] at hl
    have hZero : X.length=0 := by omega
    exact hNonempty (List.eq_nil_of_length_eq_zero hZero)
  have hState : b≤8 → Terminal16State (Y.reverse++[8+b]) 5 := by
    intro hb
    have hh := padded_scan_reflected_terminal_state
      (aligned X 1 1) (Y++[10]) 0 1 b 4 hImageBound
      (by decide) (by decide) hb hMap
    have hWhole : Terminal16State (10::(Y.reverse++[8+b])) 5 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.cons_append,Nat.add_zero,Nat.reduceAdd]
        using hh
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (Y.reverse++[8+b]) 5 10 hWhole (by decide) (by decide)
  refine ⟨a,P,?_⟩
  exact
    { source_bounded := hX
      image_bounded := hImageBound
      source_nonempty := hNonempty
      source_forward := hForward
      full_map := hMap
      reverse_word := hWord
      word := hWordForward
      bounded_prefix := hP
      last_bound := ha
      prefix_exit_bound := hu
      rows := hRows
      full_image := hImageFull
      bounded_tail_image := hTailBound
      image_tail_exit_bound := hTailPort
      full_reverse_map := hReverseMap
      full_reverse_tail := hTailMap
      target_nonempty := hYNonempty
      reflected_state := hState }

#print axioms aligned_eleven_terminal_ten_reflected_boundary
end PaddedTenReflectedBoundary
end UniformCapLeftTailDynamics
