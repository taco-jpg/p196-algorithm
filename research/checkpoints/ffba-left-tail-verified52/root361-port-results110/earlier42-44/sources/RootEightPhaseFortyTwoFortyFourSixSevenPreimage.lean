import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete original44 preimage of8,9,5 and the matching original42 first cell.
Literal terminal suffixes and all actual image carries are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyTwoFortyFourSixSevenPreimage

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => exact hW
  | cons x W => exact fun y hy => hW y (List.mem_cons_of_mem x hy)

private theorem head_word (W : List Nat) (hW : W≠[]) :
    W=W.headD 0::W.tail := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem head_append (W V : List Nat) (hW : W≠[]) :
    (W++V).headD 0=W.headD 0 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => rfl

private theorem reverse_head (W : List Nat) (c : Nat) (hW : W≠[]) :
    exitCarry W.reverse c=(W.headD 0+exitCarry W.tail.reverse c)/10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W =>
    rw [List.reverse_cons,exit_append] <;> rfl

private theorem image_word (W : List Nat) (l h : Nat) (hW : W≠[]) :
    aligned W l h=
      ((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)::
        aligned W.tail ((W.headD 0+l)/10) h := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x W => exact aligned_cons x W l h

private theorem image_tail_bounded (W : List Nat) (l h : Nat)
    (hW : W≠[]) (hI : bounded (aligned W l h)) :
    bounded (aligned W.tail ((W.headD 0+l)/10) h) := by
  intro x hx
  apply hI x
  rw [image_word W l h hW]
  exact List.mem_cons_of_mem _ hx

private theorem padded_aligned_head (W V S : List Nat)
    (l h i j b t : Nat) (hW : W≠[]) (hV : V≠[])
    (hm : paddedScan (aligned W l h) i j
      (b+exitCarry (aligned W l h).reverse j) t=V++S) :
    (((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+i)%10+
      (b+(((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)/10)=V.headD 0 := by
  let g := (W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10
  let G := aligned W.tail ((W.headD 0+l)/10) h
  have hWord : aligned W l h=g::G := image_word W l h hW
  have hReverse : exitCarry (aligned W l h).reverse j=(g+exitCarry G.reverse j)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hCut := hm
  rw [hReverse,hWord,padded_scan_cons] at hCut
  have hh := congrArg (fun A : List Nat => A.headD 0) hCut
  simpa only [List.headD_cons,head_append V S hV,g,G] using hh

private theorem tail_append (W S : List Nat) (hW : W≠[]) :
    (W++S).tail=W.tail++S := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X => rfl

private theorem state_head_upper (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b) :
    W.headD 0≤b+10 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simpa only [List.cons_append,List.headD_cons] using
      (terminal16_head_bounds ((x::X)++S) b h).2

private theorem state_normal_tail (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b)
    (hl : b≤W.headD 0) (hu : W.headD 0≤b+9) :
    Terminal16State (W.tail++S) (W.headD 0-b) := by
  have hw := head_word W hW
  have ht : Terminal16State ((W.headD 0::W.tail)++S) b :=
    Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++S) b) hw) h
  have hs : Terminal16State (W.headD 0::(W.tail++S)) b := by
    simpa only [List.cons_append] using ht
  exact terminal16_normal_step (W.tail++S) b (W.headD 0) hs hl hu

private theorem padded_aligned_tail (W V S : List Nat)
    (l h i j b t : Nat) (hW : W≠[]) (hV : V≠[])
    (hm : paddedScan (aligned W l h) i j
      (b+exitCarry (aligned W l h).reverse j) t=V++S) :
    paddedScan (aligned W.tail ((W.headD 0+l)/10) h)
      ((((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+i)/10) j
      ((((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)%10) t=
      V.tail++S := by
  let g := (W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10
  let G := aligned W.tail ((W.headD 0+l)/10) h
  have hWord : aligned W l h=g::G := image_word W l h hW
  have hReverse : exitCarry (aligned W l h).reverse j=(g+exitCarry G.reverse j)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hCut := hm
  rw [hReverse,hWord,padded_scan_cons] at hCut
  have hh := congrArg List.tail hCut
  simpa only [List.tail_cons,tail_append V S hV,g,G] using hh

private theorem bounded_head (W : List Nat)
    (hW : bounded W) (hNe : W≠[]) : W.headD 0≤18 := by
  cases W with
  | nil => exact False.elim (hNe rfl)
  | cons w A => exact hW w List.mem_cons_self

private theorem scan_source_nonempty (W V : List Nat)
    (l h i j p t a k : Nat)
    (hm : paddedScan (aligned W l h) i j p t=(a::V)++[k]) : W≠[] := by
  intro hn
  have hl := congrArg List.length hm
  simp only [padded_scan_length,aligned_length,hn,List.length_nil,
    List.length_append,List.length_cons] at hl
  omega

private theorem state_head_lower (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b) :
    b≤W.headD 0+1 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simpa only [List.cons_append,List.headD_cons] using
      (terminal16_head_bounds ((x::X)++S) b h).1

private theorem padding_mods (q : Nat) (hq : q≤1) :
    (12+q)%10=2+q ∧ (15+q)%10=5+q ∧ (6+q)%10=6+q ∧
      (1+q)%10=1+q ∧ (10+q)%10=q := by
  rcases bit_cases q hq with rfl|rfl <;> decide

private theorem first44_rows (x r q : Nat)
    (hl : 5≤x+1) (hr : r≤1) (hq : q≤1)
    (hR : (x+r)/10=0)
    (he : (((x+0)%10+(x+r)%10)+1)%10+
      (4+(((x+0)%10+(x+r)%10)+q)/10)=8) : x=6 ∧ r=0 := by
  have hx : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem second44_rows (x r q : Nat)
    (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=0)
    (he : (((x+0)%10+(x+r)%10)+1)%10+
      (2+(((x+0)%10+(x+r)%10)+q)/10)=9) :
    (x=3 ∧ r=0) ∨ (x=7 ∧ r=1) := by
  have hx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem third44_rows (x r q : Nat)
    (hx : x≤18) (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=1)
    (he : (((x+0)%10+(x+r)%10)+1)%10+
      (5+(((x+0)%10+(x+r)%10)+q)/10)=5) :
    (x=9 ∨ x=14) ∧ r=1 ∧ q=0 := by
  have hcases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨
      x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem first42_rows (x r q : Nat)
    (hx : x≤18) (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=1)
    (he : (((x+1)%10+(x+r)%10)+0)%10+
      (5+(((x+1)%10+(x+r)%10)+q)/10)=6) :
    (x=10 ∧ r=0) ∨ (x=14 ∧ r=1) := by
  have hcases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨
      x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem padding_six_not_five (a q : Nat) (he : a+(6+q)=5) : False := by
  omega

private theorem six_bounds (x : Nat) (hx : x=9 ∨ x=14) : 6≤x ∧ x≤6+9 := by
  omega

structure SixSevenPreimageData (S Y C : List Nat) : Prop where
  bounded_source : bounded S
  bounded_image : bounded (aligned S 0 0)
  source_reverse : exitCarry S.reverse 0=0
  source_state : Terminal16State (S++[4,10]) 5
  original_map : paddedScan (aligned S 0 0) 1 0
    (4+exitCarry (aligned S 0 0).reverse 0) 8=(8::9::5::Y)++[16]
  source_word : S=6::7::C
  canonical : C=S.drop 2
  second_reverse : exitCarry S.tail.reverse 0=0
  second_state : Terminal16State (S.tail++[4,10]) 1
  second_map : paddedScan (aligned S.tail 0 0) 1 0
    (2+exitCarry (aligned S.tail 0 0).reverse 0) 8=(9::5::Y)++[16]
  bounded_third : bounded C
  bounded_third_image : bounded (aligned C 0 0)
  third_reverse : exitCarry C.reverse 0=1
  third_state : Terminal16State (C++[4,10]) 6
  third_nonempty : C≠[]
  third_heads : C.headD 0=9 ∨ C.headD 0=14
  third_map : paddedScan (aligned C 0 0) 1 0
    (5+exitCarry (aligned C 0 0).reverse 0) 8=(5::Y)++[16]
  following_bounded : bounded C.tail
  following_image_bounded : bounded (aligned C.tail (C.headD 0/10) 0)
  following_reverse : exitCarry C.tail.reverse 0=1
  following_image_reverse : exitCarry (aligned C.tail (C.headD 0/10) 0).reverse 0=0
  following_state : Terminal16State (C.tail++[4,10]) (C.headD 0-6)
  following_map : paddedScan (aligned C.tail (C.headD 0/10) 0) 1 0 9 8=Y++[16]

theorem phase44_eight_nine_five_six_seven (S Y : List Nat)
    (hS : bounded S) (hSI : bounded (aligned S 0 0))
    (hSr : exitCarry S.reverse 0=0)
    (hState : Terminal16State (S++[4,10]) 5)
    (hMap : paddedScan (aligned S 0 0) 1 0
      (4+exitCarry (aligned S 0 0).reverse 0) 8=(8::9::5::Y)++[16]) :
    ∃ C, SixSevenPreimageData S Y C := by
  have hNe := scan_source_nonempty S (9::5::Y) 0 0 1 0
    (4+exitCarry (aligned S 0 0).reverse 0) 8 8 16 hMap
  have hA := tail_bounded S hS
  have hAI0 := image_tail_bounded S 0 0 hNe hSI
  have hrA := reverse_bit S.tail 0 hA (by decide)
  have hqA0 := reverse_bit (aligned S.tail ((S.headD 0+0)/10) 0) 0 hAI0 (by decide)
  have hR : (S.headD 0+exitCarry S.tail.reverse 0)/10=0 :=
    (reverse_head S 0 hNe).symm.trans hSr
  have he0 := padded_aligned_head S (8::9::5::Y) [16] 0 0 1 0 4 8
    hNe (by intro hn; cases hn) hMap
  have he : (((S.headD 0+0)%10+(S.headD 0+exitCarry S.tail.reverse 0)%10)+1)%10+
      (4+(((S.headD 0+0)%10+(S.headD 0+exitCarry S.tail.reverse 0)%10)+
        exitCarry (aligned S.tail ((S.headD 0+0)/10) 0).reverse 0)/10)=8 := by
    simpa only [List.headD_cons] using he0
  obtain ⟨hSix,hAr⟩ := first44_rows _ _ _
    (state_head_lower S [4,10] 5 hNe hState) hrA hqA0 hR he
  have hAI : bounded (aligned S.tail 0 0) := by
    simpa only [hSix,Nat.reduceAdd,Nat.reduceDiv] using hAI0
  have hqA := reverse_bit (aligned S.tail 0 0) 0 hAI (by decide)
  have hStateA : Terminal16State (S.tail++[4,10]) 1 := by
    have hs := state_normal_tail S [4,10] 5 hNe hState
      (by simpa only [hSix] using (by decide : (5:Nat)≤6))
      (by simpa only [hSix] using (by decide : (6:Nat)≤5+9))
    simpa only [hSix,Nat.reduceSub] using hs
  have hMapA : paddedScan (aligned S.tail 0 0) 1 0
      (2+exitCarry (aligned S.tail 0 0).reverse 0) 8=(9::5::Y)++[16] := by
    have ht := padded_aligned_tail S (8::9::5::Y) [16] 0 0 1 0 4 8
      hNe (by intro hn; cases hn) hMap
    simpa only [hSix,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqA).1,List.tail_cons] using ht
  have hANe := scan_source_nonempty S.tail (5::Y) 0 0 1 0
    (2+exitCarry (aligned S.tail 0 0).reverse 0) 8 9 16 hMapA
  have hC := tail_bounded S.tail hA
  have hCI0 := image_tail_bounded S.tail 0 0 hANe hAI
  have hrC := reverse_bit S.tail.tail 0 hC (by decide)
  have hqC0 := reverse_bit (aligned S.tail.tail ((S.tail.headD 0+0)/10) 0) 0 hCI0 (by decide)
  have hRA : (S.tail.headD 0+exitCarry S.tail.tail.reverse 0)/10=0 :=
    (reverse_head S.tail 0 hANe).symm.trans hAr
  have heA0 := padded_aligned_head S.tail (9::5::Y) [16] 0 0 1 0 2 8
    hANe (by intro hn; cases hn) hMapA
  have heA : (((S.tail.headD 0+0)%10+(S.tail.headD 0+exitCarry S.tail.tail.reverse 0)%10)+1)%10+
      (2+(((S.tail.headD 0+0)%10+(S.tail.headD 0+exitCarry S.tail.tail.reverse 0)%10)+
        exitCarry (aligned S.tail.tail ((S.tail.headD 0+0)/10) 0).reverse 0)/10)=9 := by
    simpa only [List.headD_cons] using heA0
  have hARows := second44_rows _ _ _ hrC hqC0 hRA heA
  have hSeven : S.tail.headD 0=7 ∧ exitCarry S.tail.tail.reverse 0=1 := by
    rcases hARows with hThree|hSeven
    · obtain ⟨hThree,hCr⟩ := hThree
      have hCI : bounded (aligned S.tail.tail 0 0) := by
        simpa only [hThree,Nat.reduceAdd,Nat.reduceDiv] using hCI0
      have hqC := reverse_bit (aligned S.tail.tail 0 0) 0 hCI (by decide)
      have hMapC : paddedScan (aligned S.tail.tail 0 0) 0 0
          (6+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8=(5::Y)++[16] := by
        have ht := padded_aligned_tail S.tail (9::5::Y) [16] 0 0 1 0 2 8
          hANe (by intro hn; cases hn) hMapA
        simpa only [hThree,hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
          (padding_mods _ hqC).2.2.1,List.tail_cons] using ht
      have hCNe := scan_source_nonempty S.tail.tail Y 0 0 0 0
        (6+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8 5 16 hMapC
      have heC := padded_aligned_head S.tail.tail (5::Y) [16] 0 0 0 0 6 8
        hCNe (by intro hn; cases hn) hMapC
      have heFive :
          (((S.tail.tail.headD 0+0)%10+
            (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 0)%10)+0)%10+
          (6+(((S.tail.tail.headD 0+0)%10+
            (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 0)%10)+
            exitCarry (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 0).reverse 0)/10)=5 := by
        simpa only [List.headD_cons] using heC
      exact False.elim (padding_six_not_five _ _ heFive)
    · exact hSeven
  obtain ⟨hSeven,hCr⟩ := hSeven
  have hCI : bounded (aligned S.tail.tail 0 0) := by
    simpa only [hSeven,Nat.reduceAdd,Nat.reduceDiv] using hCI0
  have hqC := reverse_bit (aligned S.tail.tail 0 0) 0 hCI (by decide)
  have hMapC : paddedScan (aligned S.tail.tail 0 0) 1 0
      (5+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8=(5::Y)++[16] := by
    have ht := padded_aligned_tail S.tail (9::5::Y) [16] 0 0 1 0 2 8
      hANe (by intro hn; cases hn) hMapA
    simpa only [hSeven,hCr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqC).2.1,List.tail_cons] using ht
  have hCNe := scan_source_nonempty S.tail.tail Y 0 0 1 0
    (5+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8 5 16 hMapC
  have hStateC : Terminal16State (S.tail.tail++[4,10]) 6 := by
    have hs := state_normal_tail S.tail [4,10] 1 hANe hStateA
      (by simpa only [hSeven] using (by decide : (1:Nat)≤7))
      (by simpa only [hSeven] using (by decide : (7:Nat)≤1+9))
    simpa only [hSeven,Nat.reduceSub] using hs
  have hD := tail_bounded S.tail.tail hC
  have hDI0 := image_tail_bounded S.tail.tail 0 0 hCNe hCI
  have hrD := reverse_bit S.tail.tail.tail 0 hD (by decide)
  have hqD0 := reverse_bit (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 0) 0 hDI0 (by decide)
  have hRC : (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 0)/10=1 :=
    (reverse_head S.tail.tail 0 hCNe).symm.trans hCr
  have heC0 := padded_aligned_head S.tail.tail (5::Y) [16] 0 0 1 0 5 8
    hCNe (by intro hn; cases hn) hMapC
  have heC : (((S.tail.tail.headD 0+0)%10+
      (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 0)%10)+1)%10+
      (5+(((S.tail.tail.headD 0+0)%10+
      (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 0)%10)+
      exitCarry (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 0).reverse 0)/10)=5 := by
    simpa only [List.headD_cons] using heC0
  obtain ⟨hHeads,hDr,hDIr0⟩ := third44_rows _ _ _
    (bounded_head S.tail.tail hC hCNe) hrD hqD0 hRC heC
  have hDI : bounded (aligned S.tail.tail.tail (S.tail.tail.headD 0/10) 0) := by
    simpa only [Nat.add_zero] using hDI0
  have hDIr : exitCarry (aligned S.tail.tail.tail (S.tail.tail.headD 0/10) 0).reverse 0=0 := by
    simpa only [Nat.add_zero] using hDIr0
  have hStateD : Terminal16State (S.tail.tail.tail++[4,10]) (S.tail.tail.headD 0-6) :=
    state_normal_tail S.tail.tail [4,10] 6 hCNe hStateC
      (six_bounds _ hHeads).1 (six_bounds _ hHeads).2
  have hMapD : paddedScan (aligned S.tail.tail.tail (S.tail.tail.headD 0/10) 0)
      1 0 9 8=Y++[16] := by
    have ht := padded_aligned_tail S.tail.tail (5::Y) [16] 0 0 1 0 5 8
      hCNe (by intro hn; cases hn) hMapC
    rw [hDIr0] at ht
    rcases hHeads with hNine|hFourteen
    · simpa only [hNine,hDr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        List.tail_cons] using ht
    · simpa only [hFourteen,hDr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        List.tail_cons] using ht
  have hWordS : S=6::S.tail := by simpa only [hSix] using head_word S hNe
  have hWordA : S.tail=7::S.tail.tail := by simpa only [hSeven] using head_word S.tail hANe
  have hWord : S=6::7::S.tail.tail :=
    hWordS.trans (congrArg (fun W : List Nat => 6::W) hWordA)
  have hCanonical : S.tail.tail=S.drop 2 := by
    have hh := congrArg (fun W : List Nat => W.drop 2) hWord
    simpa only [List.drop_succ_cons,List.drop_zero] using hh.symm
  exact ⟨S.tail.tail,⟨hS,hSI,hSr,hState,hMap,hWord,hCanonical,hAr,hStateA,hMapA,
    hC,hCI,hCr,hStateC,hCNe,hHeads,hMapC,hD,hDI,hDr,hDIr,hStateD,hMapD⟩⟩

structure TenOrFourteenPreimageData (S Y : List Nat) : Prop where
  bounded_source : bounded S
  bounded_image : bounded (aligned S 1 1)
  source_reverse : exitCarry S.reverse 1=1
  original_map : paddedScan (aligned S 1 1) 0 0
    (5+exitCarry (aligned S 1 1).reverse 0) 2=(6::Y)++[4]
  source_nonempty : S≠[]
  source_word : S=S.headD 0::S.tail
  bounded_tail : bounded S.tail
  bounded_tail_image : bounded (aligned S.tail 1 1)
  rows :
    (S.headD 0=10 ∧ exitCarry S.tail.reverse 1=0 ∧
      paddedScan (aligned S.tail 1 1) 0 0
        (1+exitCarry (aligned S.tail 1 1).reverse 0) 2=Y++[4]) ∨
    (S.headD 0=14 ∧ exitCarry S.tail.reverse 1=1 ∧
      paddedScan (aligned S.tail 1 1) 1 0
        (exitCarry (aligned S.tail 1 1).reverse 0) 2=Y++[4])

theorem phase42_six_source_ten_or_fourteen (S Y : List Nat)
    (hS : bounded S) (hSI : bounded (aligned S 1 1))
    (hSr : exitCarry S.reverse 1=1)
    (hMap : paddedScan (aligned S 1 1) 0 0
      (5+exitCarry (aligned S 1 1).reverse 0) 2=(6::Y)++[4]) :
    TenOrFourteenPreimageData S Y := by
  have hNe := scan_source_nonempty S Y 1 1 0 0
    (5+exitCarry (aligned S 1 1).reverse 0) 2 6 4 hMap
  have hA := tail_bounded S hS
  have hAI0 := image_tail_bounded S 1 1 hNe hSI
  have hrA := reverse_bit S.tail 1 hA (by decide)
  have hqA0 := reverse_bit (aligned S.tail ((S.headD 0+1)/10) 1) 0 hAI0 (by decide)
  have hR : (S.headD 0+exitCarry S.tail.reverse 1)/10=1 :=
    (reverse_head S 1 hNe).symm.trans hSr
  have he0 := padded_aligned_head S (6::Y) [4] 1 1 0 0 5 2
    hNe (by intro hn; cases hn) hMap
  have he : (((S.headD 0+1)%10+(S.headD 0+exitCarry S.tail.reverse 1)%10)+0)%10+
      (5+(((S.headD 0+1)%10+(S.headD 0+exitCarry S.tail.reverse 1)%10)+
      exitCarry (aligned S.tail ((S.headD 0+1)/10) 1).reverse 0)/10)=6 := by
    simpa only [List.headD_cons] using he0
  have hRows := first42_rows _ _ _ (bounded_head S hS hNe) hrA hqA0 hR he
  have hAI : bounded (aligned S.tail 1 1) := by
    rcases hRows with ⟨hTen,_⟩|⟨hFourteen,_⟩
    · simpa only [hTen,Nat.reduceAdd,Nat.reduceDiv] using hAI0
    · simpa only [hFourteen,Nat.reduceAdd,Nat.reduceDiv] using hAI0
  have hqA := reverse_bit (aligned S.tail 1 1) 0 hAI (by decide)
  refine ⟨hS,hSI,hSr,hMap,hNe,head_word S hNe,hA,hAI,?_⟩
  have ht := padded_aligned_tail S (6::Y) [4] 1 1 0 0 5 2
    hNe (by intro hn; cases hn) hMap
  rcases hRows with ⟨hTen,hAr⟩|⟨hFourteen,hAr⟩
  · refine Or.inl ⟨hTen,hAr,?_⟩
    simpa only [hTen,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqA).2.2.2.1,List.tail_cons] using ht
  · refine Or.inr ⟨hFourteen,hAr,?_⟩
    simpa only [hFourteen,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqA).2.2.2.2,List.tail_cons] using ht

#print axioms phase44_eight_nine_five_six_seven
#print axioms phase42_six_source_ten_or_fourteen
end PhaseFortyTwoFortyFourSixSevenPreimage
end UniformCapLeftTailDynamics
