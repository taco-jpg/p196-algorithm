import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Exact opening-map obstructions for the retained raw26 Q1 word.
The source terminal pad is literally[10,13], and each scan keeps its
actual outer inlet. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningElevenTailObstructions

theorem opening_zero_small_terminal_ten_ten_impossible
    (X R : List Nat) (b : Nat) (hb : b≤2)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) b)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        10::10::R) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : (g+1)%10+(g+u)/10=10 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    have hForced : x=9 ∧ s=0 := by dsimp [g] at hHead; omega
    have hAr : exitCarry A.reverse 1=0 := hForced.2
    have hg18 : g=18 := by
      simp only [g,hForced.1,hForced.2,Nat.reduceAdd,Nat.reduceMod]
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
      dsimp [G]
      rw [hForced.1]
      rfl
    have hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
      simpa only [hGWord] using hG
    have hNine : Terminal16State (9::(A++[10,13])) b := by
      simpa only [hForced.1,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) (9-b) :=
      terminal16_normal_step (A++[10,13]) b 9 hNine (by omega) (by omega)
    have hPad : (18+u)%10=8+u := by omega
    have hCutG : paddedScan G 1 0 (8+u) 2=10::R := by
      have he := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,List.tail_cons,hg18,Nat.reduceAdd,
        Nat.reduceDiv,hPad,u] using he
    have hCut : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=
          10::R := by
      simpa only [hGWord,u] using hCutG
    cases A with
    | nil => simp only [List.reverse_nil,exitCarry] at hAr
    | cons y B =>
      have hB : bounded B := fun q hq => hA q (List.mem_cons_of_mem y hq)
      let t := exitCarry B.reverse 1
      have ht : t≤1 := exit_bound B.reverse 1 (by decide)
        (fun q hq => hB q (List.mem_reverse.mp hq))
      have hSource2 : (y+t)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,t] using hAr
      have hLower : 9-b≤y+1 := by
        have hh := (terminal16_head_bounds ((y::B)++[10,13]) (9-b) hATerminal).1
        simpa only [List.cons_append,List.headD_cons] using hh
      let a := y%10+(y+t)%10
      let H := N152CarrySeparation.NeutralRunInverse.aligned B (y/10) 1
      have hAlign2 :
          N152CarrySeparation.NeutralRunInverse.aligned (y::B) 0 1=a::H := by
        simp only [aligned_cons,Nat.add_zero,a,H,t]
      have hH : bounded H := fun q hq => hAImage q
        (by rw [hAlign2]; exact List.mem_cons_of_mem a hq)
      let v := exitCarry H.reverse 0
      have hv : v≤1 := exit_bound H.reverse 0 (by decide)
        (fun q hq => hH q (List.mem_reverse.mp hq))
      have hHead2 : (a+1)%10+(8+(a+v)/10)=10 := by
        have he := congrArg (fun xs : List Nat => xs.headD 0) hCut
        simpa only [hAlign2,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.headD_cons,v] using he
      dsimp [a] at hHead2
      omega

theorem opening_zero_terminal_positive_one_above_impossible
    (X R : List Nat) (i p : Nat) (hi : i≤1) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) i 0
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        (p+i+1)::R) : False := by
  cases X with
  | nil =>
    have hl := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [List.length_nil,List.length_cons] at hl
    have hLength : R.length=0 := by omega
    exact hR (List.length_eq_zero.mp hLength)
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds ((x::A)++[10,13]) 0 hTerminal).2
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : (g+i)%10+(p+(g+u)/10)=p+i+1 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    have hForced : x=10 ∧ s=1 := by dsimp [g] at hHead; omega
    have hMarked : Terminal16State (10::(A++[10,13])) 0 := by
      simpa only [hForced.1,List.cons_append] using hTerminal
    have hAr : exitCarry A.reverse 1=1 := hForced.2
    have hPadBound : bounded (A++[10,13]) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · have hCases : q=10 ∨ q=13 := by
          simpa only [List.mem_cons,List.mem_singleton] using hq
        rcases hCases with rfl | rfl <;> decide
    have hPadReverse : exitCarry (A++[10,13]).reverse 1=1 :=
      (terminal_ten_thirteen_reverse_one A).trans hAr
    exact terminal16_excess_reverse_impossible (A++[10,13]) 0
      hMarked hPadBound hPadReverse

theorem opening_positive_small_low_one_ten_impossible
    (X R : List Nat) (b : Nat) (hb : b≤3) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) b)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        10::R) : False := by
  cases X with
  | nil =>
    have hl := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [List.length_nil,List.length_cons] at hl
    have hLength : R.length=0 := by omega
    exact hR (List.length_eq_zero.mp hLength)
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hUpper : x≤b+10 := by
      have hh := (terminal16_head_bounds ((x::A)++[10,13]) b hTerminal).2
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : g%10+(1+(g+u)/10)=10 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    dsimp [g] at hHead
    omega

theorem opening_zero_terminal_nine_low_one_six_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 9)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        6::R) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hLower : 9≤x+1 := by
      have hh := (terminal16_head_bounds ((x::A)++[10,13]) 9 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : g%10+(5+(g+u)/10)=6 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    dsimp [g] at hHead
    omega

#print axioms opening_zero_small_terminal_ten_ten_impossible
#print axioms opening_zero_terminal_positive_one_above_impossible
#print axioms opening_positive_small_low_one_ten_impossible
#print axioms opening_zero_terminal_nine_low_one_six_impossible
end B537OpeningElevenTailObstructions
end UniformCapLeftTailDynamics
