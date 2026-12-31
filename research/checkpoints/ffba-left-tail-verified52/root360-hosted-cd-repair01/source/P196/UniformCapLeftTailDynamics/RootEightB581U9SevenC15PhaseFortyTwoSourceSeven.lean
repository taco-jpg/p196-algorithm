import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC16PhaseFortyTwoSevenCut
import Lean.PrivateName

/-! The original C15 phase40/42 words force the same source7 cut.
The complete maps, independent carries and literal terminal borders remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581U9SevenC16PhaseFortyTwoSevenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenC15PhaseFortyTwoSourceSeven

macro "c15_first_image_rows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC16PhaseFortyTwoSevenCut
    `UniformCapLeftTailDynamics.B581U9SevenC16PhaseFortyTwoSevenCut.first_image_rows))

macro "c15_phase40_eight_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightB581U9SevenC16PhaseFortyTwoSevenCut
    `UniformCapLeftTailDynamics.B581U9SevenC16PhaseFortyTwoSevenCut.phase40_eight_source))

private theorem zero_terminal_small_output_source
    (x z g u y : Nat)
    (hx : x≤10) (hz : z≤1)
    (hSource : (x+z)/10=1)
    (hImage : g=x%10+(x+z)%10)
    (hHead : y=g%10+7+u) (hy : y≤9) : x=10 := by
  have hX : x=9 ∨ x=10 := by omega
  rcases hX with h9|h10
  · have hz1 : z=1 := by omega
    have hg9 : g=9 := by
      simpa only [h9,hz1,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hBad : 16≤y := by
      rw [hHead]
      simp only [hg9,Nat.reduceMod,Nat.reduceAdd]
      omega
    omega
  · exact h10

private theorem zero_source_small_output_bound
    (x z g b u y : Nat)
    (hz : z≤1) (hg : g≤18) (hb : b≤1) (hu : u≤1)
    (hSource : (x+z)/10=0)
    (hImage : g=x%10+(x+z)%10)
    (hReverse : u=(g+b)/10)
    (hHead : y=(g+1)%10+6+u) (hy : y≤9) : x≤5 := by
  have hLinear : g=2*x+z := by omega
  have hG : g≤11 := by
    by_cases hSmall : g≤11
    · exact hSmall
    · have hu1 : u=1 := by omega
      have hm : (g+1)%10=g-9 := by omega
      rw [hu1,hm] at hHead
      omega
  omega

private theorem zero_head_from_zero_quotient
    (y w : Nat) (hQ : (y+w)/10=0) (hHead : y%10+5=5) : y=0 := by
  omega

structure C15FortyTwoSourceSevenData
    (H T R : List Nat) (a s : Nat) : Prop where
  source_seven : R=7::R.tail
  earlier_cut : C16FortyTwoSevenData H T R.tail a s
  original_target_state : Terminal16State (R++[4,10]) 7
  original_target_reverse : exitCarry R.reverse 0=0
  original_phase42 :
    paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=(15::R)++[4]

/-- The conditional nonzero premise is supplied by the original phase39
alignment when a=5; it is not an additional orbit hypothesis. -/
theorem phase40_phase42_c15_source_seven
    (H T R : List Nat) (a s : Nat)
    (hH : bounded H) (hT : bounded T) (hR : bounded R)
    (hImage : bounded (aligned (s::T) 0 1))
    (ha : a≤12)
    (hSourceReverse : exitCarry (s::T).reverse 1=0)
    (hState : Terminal16State ((4::s::T)++[10,13]) 1)
    (hTargetState : Terminal16State (R++[4,10]) 7)
    (hTargetReverse : exitCarry R.reverse 0=0)
    (hFifth : s=(a+1)%10+2+(a+exitCarry H.reverse 1)/10)
    (h40 : paddedScan H ((a+1)/10) 1
      ((a+exitCarry H.reverse 1)%10) 4=T++[10])
    (h42 : paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=(15::R)++[4])
    (hNoZero : a=5 → H.headD 0≠0) :
    C15FortyTwoSourceSevenData H T R a s := by
  have hRNe : R≠[] := by
    intro hz
    have hh := (terminal16_head_bounds (R++[4,10]) 7 hTargetState).1
    simp only [hz,List.nil_append,List.cons_append,List.headD_cons] at hh
    omega
  obtain ⟨y,C,hRw⟩ : ∃ y C, R=y::C := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons y C => exact ⟨y,C,rfl⟩
  have hy : y≤9 := by
    have hh : (y+exitCarry C.reverse 0)/10=0 := by
      simpa only [hRw,List.reverse_cons,exit_append,exitCarry] using hTargetReverse
    omega
  have hLength : T.length=R.length := by
    have hl := congrArg List.length h42
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hHL : H.length=T.length := by
    have hl := congrArg List.length h40
    simp only [padded_scan_length,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hRPos : 0<R.length := by
    simp only [hRw,List.length_cons]
    omega
  have hTNe : T≠[] := by
    intro hz
    have ht := congrArg List.length hz
    simp only [List.length_nil] at ht
    omega
  have hHNe : H≠[] := by
    intro hz
    have ht := congrArg List.length hz
    simp only [List.length_nil] at ht
    omega
  obtain ⟨x,A,hTw⟩ : ∃ x A, T=x::A := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨v,B,hHw⟩ : ∃ v B, H=v::B := by
    cases H with
    | nil => exact False.elim (hHNe rfl)
    | cons v B => exact ⟨v,B,rfl⟩
  have hA : bounded A := fun z hz => hT z
    (by rw [hTw]; exact List.mem_cons_of_mem x hz)
  have hB : bounded B := fun z hz => hH z
    (by rw [hHw]; exact List.mem_cons_of_mem v hz)
  let q := exitCarry T.reverse 1
  let h := exitCarry H.reverse 1
  let z := exitCarry A.reverse 1
  let w := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hh : h≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hw : w≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hSourceQuot : (s+q)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSourceReverse
  have hsDiv : s/10=0 := by omega
  let m := 2*s+q
  let G := aligned T 0 1
  have hmCell : s%10+(s+q)%10=m := by
    dsimp only [m]
    omega
  have hImageWord : aligned (s::T) 0 1=m::G := by
    calc
      aligned (s::T) 0 1=
          (s%10+(s+q)%10)::aligned T (s/10) 1 := by
        simp only [aligned_cons,Nat.add_zero,q]
      _=m::G := by rw [hmCell,hsDiv]
  have hm : m≤18 := hImage m
    (by rw [hImageWord]; exact List.mem_cons_self)
  have hG : bounded G := fun z hz => hImage z
    (by rw [hImageWord]; exact List.mem_cons_of_mem m hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  let g := x%10+(x+z)%10
  let F := aligned A (x/10) 1
  have hGWord : G=g::F := by
    simp only [G,hTw,aligned_cons,Nat.add_zero,g,F,z]
  have hg : g≤18 := hG g
    (by rw [hGWord]; exact List.mem_cons_self)
  have hF : bounded F := fun z hz => hG z
    (by rw [hGWord]; exact List.mem_cons_of_mem g hz)
  let b := exitCarry F.reverse 0
  have hb : b≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have hqEq : q=(x+z)/10 := by
    simp only [q,hTw,List.reverse_cons,exit_append,exitCarry,z]
  have huEq : u=(g+b)/10 := by
    simp only [u,hGWord,List.reverse_cons,exit_append,exitCarry,b]
  have hhEq : h=(v+w)/10 := by
    simp only [h,hHw,List.reverse_cons,exit_append,exitCarry,w]
  have hHead15 : m%10+8+(m+u)/10=15 := by
    have ht := congrArg (fun W : List Nat => W.headD 0) h42
    simp only [hImageWord,padded_scan_cons,List.cons_append,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry] at ht
    change m%10+(8+(m+u)/10)=15 at ht
    simpa only [Nat.add_assoc] using ht
  have hAfter15 : paddedScan G (m/10) 0 ((m+u)%10) 2=R++[4] := by
    have ht := congrArg List.tail h42
    simpa only [hImageWord,padded_scan_cons,Nat.add_zero,
      List.cons_append,List.tail_cons] using ht
  have hNextHead : (g+m/10)%10+(m+u)%10=y := by
    have ht := congrArg (fun W : List Nat => W.headD 0) hAfter15
    simpa only [hGWord,hRw,padded_scan_cons,List.cons_append,List.headD_cons] using ht
  have hState3 : Terminal16State ((s::T)++[10,13]) 3 := by
    have ht : Terminal16State (4::((s::T)++[10,13])) 1 := by
      simpa only [List.cons_append] using hState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step ((s::T)++[10,13]) 1 4 ht (by decide) (by decide)
  have hFifthEq : s=(a+1)%10+2+(a+h)/10 := hFifth
  have h40Eq : paddedScan H ((a+1)/10) 1 ((a+h)%10) 4=T++[10] := h40
  have hRows : (s=3 ∧ q=1 ∧ m=7) ∨ (s=8 ∧ q=0 ∧ m=16) :=
    c15_first_image_rows s q m u hq hu hm rfl hHead15
  have hySeven : y=7 := by
    rcases hRows with h3|h8
    · obtain ⟨hs3,hq1,hm7⟩ := h3
      have hTState0 : Terminal16State (T++[10,13]) 0 := by
        have ht : Terminal16State (3::(T++[10,13])) 3 := by
          simpa only [hs3,List.cons_append] using hState3
        simpa only [Nat.sub_self] using
          terminal16_normal_step (T++[10,13]) 3 3 ht (by decide) (by decide)
      have hx10 : x≤10 := by
        have ht := (terminal16_head_bounds (T++[10,13]) 0 hTState0).2
        simpa only [hTw,List.cons_append,List.headD_cons,Nat.zero_add] using ht
      have hSource1 : (x+z)/10=1 := by
        simpa only [hq1] using hqEq.symm
      have h7Mod : (7+u)%10=7+u :=
        Nat.mod_eq_of_lt (by omega)
      have hNext3 : y=g%10+7+u := by
        simpa only [hm7,Nat.reduceDiv,Nat.add_zero,h7Mod,Nat.add_assoc]
          using hNextHead.symm
      have hxTen : x=10 :=
        zero_terminal_small_output_source x z g u y hx10 hz hSource1 rfl hNext3 hy
      have hZZero : z=0 := by
        by_cases hz0 : z=0
        · exact hz0
        · have hz1 : z=1 := by omega
          have hAPad : bounded (A++[10,13]) := by
            intro a ha
            rcases List.mem_append.mp ha with ha|ha
            · exact hA a ha
            · simp only [List.mem_cons,List.mem_singleton] at ha
              rcases ha with h10|h13|hNil
              · rw [h10]; decide
              · rw [h13]; decide
              · cases hNil
          have hPadReverse : exitCarry (A++[10,13]).reverse 1=1 := by
            simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
              List.nil_append,List.cons_append,exit_append,exitCarry,
              Nat.reduceAdd,Nat.reduceDiv] using hz1
          have hExcess : Terminal16State ((0+10)::(A++[10,13])) 0 := by
            simpa only [hTw,hxTen,List.cons_append,Nat.zero_add] using hTState0
          exact False.elim
            (terminal16_excess_reverse_impossible (A++[10,13]) 0 hExcess hAPad hPadReverse)
      have hgZero : g=0 := by
        simp only [g,hxTen,hZZero,Nat.reduceAdd,Nat.reduceMod]
      have huZero : u=0 := by
        have hbDiv : b/10=0 := Nat.div_eq_of_lt (by omega)
        simpa only [hgZero,Nat.zero_add,hbDiv] using huEq
      simpa only [hgZero,huZero,Nat.reduceMod,Nat.zero_add,Nat.add_zero] using hNext3
    · obtain ⟨hs8,hq0,hm16⟩ := h8
      have hSource0 : (x+z)/10=0 := by
        simpa only [hq0] using hqEq.symm
      have h16Mod : (16+u)%10=6+u := by omega
      have hNext8 : y=(g+1)%10+6+u := by
        simpa only [hm16,Nat.reduceDiv,h16Mod,Nat.add_assoc] using hNextHead.symm
      have hxFive : x≤5 :=
        zero_source_small_output_bound x z g b u y hz hg hb hu hSource0 rfl huEq hNext8 hy
      have hFifth8 : 8=(a+1)%10+2+(a+h)/10 := by
        simpa only [hs8] using hFifthEq
      have haFive : a=5 := c15_phase40_eight_source a h ha hh hFifth8
      have h5Mod : (5+h)%10=5+h := Nat.mod_eq_of_lt (by omega)
      have h40Low : paddedScan H 0 1 (5+h) 4=T++[10] := by
        simpa only [haFive,Nat.reduceAdd,Nat.reduceDiv,h5Mod] using h40Eq
      have hLower : 5+h≤x := by
        have ht := (scan4_head_bounds H 0 1 (5+h) (by decide)).1
        rw [h40Low] at ht
        simpa only [hTw,List.cons_append,List.headD_cons] using ht
      have hxEq : x=5 := by omega
      have hhZero : h=0 := by omega
      have hSourceH : (v+w)/10=0 := by
        simpa only [hhZero] using hhEq.symm
      have hHeadH : v%10+5=5 := by
        have ht := congrArg (fun W : List Nat => W.headD 0) h40Low
        simpa only [hHw,hTw,padded_scan_cons,List.cons_append,List.headD_cons,
          Nat.add_zero,hhZero,hxEq] using ht
      have hvZero : v=0 :=
        zero_head_from_zero_quotient v w hSourceH hHeadH
      have hHZero : H.headD 0=0 := by
        simp only [hHw,List.headD_cons,hvZero]
      exact False.elim (hNoZero haFive hHZero)
  have hRSeven : R=7::R.tail := by
    simp only [hRw,List.tail_cons,hySeven]
  have h42Seven : paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=
        (15::7::R.tail)++[4] :=
    Eq.mp (congrArg (fun W : List Nat =>
      paddedScan (aligned (s::T) 0 1) 0 0
        (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=(15::W)++[4]) hRSeven) h42
  have hCut := phase40_phase42_c16_fifteen_seven_cut H T R.tail a s
    hH hT hImage ha hSourceReverse hState hFifth h40 h42Seven
  exact ⟨hRSeven,hCut,hTargetState,hTargetReverse,h42⟩

end B581U9SevenC15PhaseFortyTwoSourceSeven
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581U9SevenC15PhaseFortyTwoSourceSeven.phase40_phase42_c15_source_seven
