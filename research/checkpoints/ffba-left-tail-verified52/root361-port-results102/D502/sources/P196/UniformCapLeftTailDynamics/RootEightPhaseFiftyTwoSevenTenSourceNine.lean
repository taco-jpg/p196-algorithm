import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The same complete phase52/54/56 maps and literal source state8
exclude the first-source coefficient8 in the retained T10 history.
The remaining coefficient9 keeps its own image carry and exact state1.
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
namespace PhaseFiftyTwoSevenTenSourceNine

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

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem scan_target_nonempty (G W : List Nat) (i j p t : Nat)
    (h : paddedScan G i j p t=W) : W≠[] := by
  intro hn
  have hh := congrArg List.length h
  simp only [padded_scan_length,hn,List.length_nil] at hh
  omega

private theorem flush_target_nonempty (W V : List Nat) (l h i j p t k : Nat)
    (hW : W≠[])
    (hm : paddedScan (aligned W l h) i j p t=V++[k]) : V≠[] := by
  intro hn
  have hh := congrArg List.length hm
  simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
    hn,List.length_nil,List.length_append,List.length_cons,Nat.add_zero,Nat.zero_add] at hh
  have hz : W.length=0 := by omega
  exact hW (List.eq_nil_of_length_eq_zero hz)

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

private theorem state_zero_sixteen_nonempty (W : List Nat)
    (h : Terminal16State (W++[16,16]) 0) : W≠[] := by
  intro hn
  have hh := (terminal16_head_bounds (W++[16,16]) 0 h).2
  simp only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
  omega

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

private theorem state_zero_ten_tail_zero (W S : List Nat)
    (hW : bounded W) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1)
    (hNe : W≠[]) (hHead : W.headD 0=10)
    (hState : Terminal16State (W++S) 0) :
    exitCarry W.tail.reverse 1=0 := by
  have hTail := tail_bounded W hW
  have hBit := reverse_bit W.tail 1 hTail (by decide)
  by_cases hZero : exitCarry W.tail.reverse 1=0
  · exact hZero
  · have hOne : exitCarry W.tail.reverse 1=1 :=
      (bit_cases _ hBit).resolve_left hZero
    have hWord : W=10::W.tail := by simpa only [hHead] using head_word W hNe
    have hPad : bounded (W.tail++S) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hTail x hx
      · exact hS x hx
    have hReverse : exitCarry (W.tail++S).reverse 1=1 := by
      rw [List.reverse_append,exit_append,hSr]
      exact hOne
    have hTransport : Terminal16State ((10::W.tail)++S) 0 :=
      Eq.mp (congrArg (fun L : List Nat => Terminal16State (L++S) 0) hWord) hState
    have hStart : Terminal16State ((0+10)::(W.tail++S)) 0 := by
      simpa only [List.cons_append,Nat.reduceAdd] using hTransport
    exact False.elim
      (terminal16_excess_reverse_impossible (W.tail++S) 0 hStart hPad hReverse)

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

private theorem eighteen_mod (r : Nat) (hr : r≤1) :
    (18+r)%10=8+r := by omega

private theorem eight_to_nine_tail (s q : Nat) (hs : s≤1) (hq : q≤1)
    (h : ((8+1)%10+(8+s)%10)%10+
      (((8+1)%10+(8+s)%10+q)/10)=9) : s=1 := by
  rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h ⊢ <;> omega

private theorem fourteen_mod (r : Nat) (hr : r≤1) :
    (14+r)%10=4+r := by omega

private theorem first52_rows (y r q c : Nat)
    (hylo : 7≤y) (hyhi : y≤9) (hr : r≤1) (hq : q≤1)
    (hYr : (y+r)/10=0) (hC : c=9 ∨ c=10)
    (hOut : ((y+1)%10+(y+r)%10)%10+
      (((y+1)%10+(y+r)%10+q)/10)=c) :
    (y=8 ∧ r=1 ∧ c=9) ∨ (y=9 ∧ r=0 ∧ c=9+q) := by
  have hyCases : y=7 ∨ y=8 ∨ y=9 := by omega
  rcases hyCases with rfl|rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    rcases hC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hYr hOut ⊢ <;> omega

private theorem state_zero_eight_output_rows (y r q c d : Nat)
    (hy : y≤10) (hr : r≤1) (hq : q≤1) (hd : d≤1)
    (hYr : (y+r)/10=1) (hEx : y=10 → r=0)
    (hOut : ((y%10+(y+r)%10)+1)%10+
      (8+((y%10+(y+r)%10)+q)/10)=c)
    (hCr : (c+d)/10=1) : c=9 := by
  have hyCases : y=9 ∨ y=10 := by omega
  rcases hyCases with hyNine|hyTen
  · subst y
    rcases bit_cases r hr with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      rcases bit_cases d hd with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hYr hOut hCr ⊢ <;> omega
  · have hrZero := hEx hyTen
    subst y
    subst r
    rcases bit_cases q hq with rfl|rfl <;>
      rcases bit_cases d hd with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hOut hCr ⊢ <;> omega

private theorem nine_div (q : Nat) (hq : q≤1) : (9+q)/10=q := by omega

private theorem nine_positive_tail (q : Nat) (hq : q≤1)
    (h : (9+q)/10=1) : q=1 := by omega

private theorem nine_zero_tail (q : Nat) (hq : q≤1)
    (h : (9+q)/10=0) : q=0 := by omega

private theorem six_to_seven_bit (q : Nat) (h : 6+q=7) : q=1 := by omega

private theorem eight_lower_seven (y : Nat) (h : 8≤y+1) : 7≤y := by omega

private theorem reverse_zero_upper (y r : Nat)
    (h : (y+r)/10=0) : y≤9 := by omega

private theorem zero56_positive_impossible (s q e r : Nat)
    (hs : s≤1) (hq : q≤1) (hr : r≤1)
    (hOut : (s+1)%10+(4+(s+q)/10)=e)
    (hEr : (e+r)/10=1) : False := by
  rcases bit_cases s hs with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hOut hEr <;> omega

private theorem state_zero_eight_output_nine (Y C : List Nat)
    (hY : bounded Y) (hC : bounded C)
    (hYI : bounded (aligned Y 0 1))
    (hYn : Y≠[]) (hCn : C≠[])
    (hYr : exitCarry Y.reverse 1=1)
    (hCr : exitCarry C.reverse 1=1)
    (hState : Terminal16State (Y++[16,16]) 0)
    (h52 : paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4=C++[10]) :
    C.headD 0=9 := by
  have hYt := tail_bounded Y hY
  have hr := reverse_bit Y.tail 1 hYt (by decide)
  let G := aligned Y.tail (Y.headD 0/10) 1
  have hG : bounded G := by
    simpa only [G,Nat.add_zero] using image_tail_bounded Y 0 1 hYn hYI
  have hq := reverse_bit G 1 hG (by decide)
  have hd := reverse_bit C.tail 1 (tail_bounded C hC) (by decide)
  have hy : Y.headD 0≤10 := by
    simpa only [Nat.reduceAdd] using state_head_upper Y [16,16] 0 hYn hState
  have hp : (Y.headD 0+exitCarry Y.tail.reverse 1)/10=1 := by
    simpa only [reverse_head Y 1 hYn] using hYr
  have hc : (C.headD 0+exitCarry C.tail.reverse 1)/10=1 := by
    simpa only [reverse_head C 1 hCn] using hCr
  have hEx : Y.headD 0=10 → exitCarry Y.tail.reverse 1=0 := by
    intro hTen
    have hSuffix : bounded ([16,16] : List Nat) := by
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        decide
      · have hx16 := List.mem_singleton.mp hx
        subst x
        decide
    exact state_zero_ten_tail_zero Y [16,16] hY hSuffix
      (by decide) hYn hTen hState
  have hCell := padded_aligned_head Y C [10] 0 1 1 1 8 4 hYn hCn h52
  exact state_zero_eight_output_rows (Y.headD 0) (exitCarry Y.tail.reverse 1)
    (exitCarry G.reverse 1) (C.headD 0) (exitCarry C.tail.reverse 1)
    hy hr hq hd hp hEx (by simpa only [Nat.add_zero,G] using hCell) hc

theorem phase52_eight_ten_history_impossible
    (Y C D E : List Nat)
    (hY : bounded Y) (hC : bounded C) (hD : bounded D) (hE : bounded E)
    (hYI : bounded (aligned Y 1 1))
    (hCI : bounded (aligned C 0 1))
    (hDI : bounded (aligned D 0 0))
    (hYr : exitCarry Y.reverse 1=0)
    (hYS : Terminal16State (Y++[16,16]) 8)
    (hYHead : Y.headD 0=8)
    (hCHead : C.headD 0=9) (hCTail : exitCarry C.tail.reverse 1=1)
    (hDHead : D.headD 0=7) (hDTail : exitCarry D.tail.reverse 0=0)
    (hEHead : E.headD 0=10) (hETail : exitCarry E.tail.reverse 1=1)
    (h52 : paddedScan (aligned Y 1 1) 0 1
      (exitCarry (aligned Y 1 1).reverse 1) 4=C++[10])
    (h54 : paddedScan (aligned C 0 1) 1 0
      (6+exitCarry (aligned C 0 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (4+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]) : False := by
  have hYn := reverse_zero_nonempty Y hYr
  have hCn : C≠[] := by
    intro hn
    have hh : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hCHead
    exact (by decide : ¬((0:Nat)=9)) hh
  have hDn := scan_target_nonempty (aligned C 0 1) D 1 0
    (6+exitCarry (aligned C 0 1).reverse 0) 2 h54
  have hEn : E≠[] := by
    intro hn
    have hh : (0:Nat)=10 := by simpa only [hn,List.headD_nil] using hEHead
    exact (by decide : ¬((0:Nat)=10)) hh
  let Y1 := Y.tail
  let C1 := C.tail
  let D1 := D.tail
  let E1 := E.tail
  have hY1 : bounded Y1 := tail_bounded Y hY
  have hC1 : bounded C1 := tail_bounded C hC
  have hD1 : bounded D1 := tail_bounded D hD
  have hE1 : bounded E1 := tail_bounded E hE
  have hY1Bit := reverse_bit Y1 1 hY1 (by decide)
  have hY1I : bounded (aligned Y1 0 1) := by
    simpa only [hYHead,Nat.reduceAdd,Nat.reduceDiv,Y1] using
      image_tail_bounded Y 1 1 hYn hYI
  have hY1q := reverse_bit (aligned Y1 0 1) 1 hY1I (by decide)
  have h52Head := padded_aligned_head Y C [10] 1 1 0 1 0 4 hYn hCn
    (by simpa only [Nat.zero_add] using h52)
  have hY1r : exitCarry Y1.reverse 1=1 :=
    eight_to_nine_tail (exitCarry Y1.reverse 1)
      (exitCarry (aligned Y1 0 1).reverse 1) hY1Bit hY1q
      (by simpa only [hYHead,hCHead,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Y1] using h52Head)
  have hY1S : Terminal16State (Y1++[16,16]) 0 := by
    have hh := state_normal_tail Y [16,16] 8 hYn hYS
      (by simpa only [hYHead] using (Nat.le_refl 8))
      (by simpa only [hYHead] using (by decide : (8:Nat)≤8+9))
    simpa only [hYHead,Nat.reduceSub,Y1] using hh
  have hY1n := state_zero_sixteen_nonempty Y1 hY1S
  have hEighteenMod := eighteen_mod (exitCarry (aligned Y1 0 1).reverse 1) hY1q
  have h52Tail := padded_aligned_tail Y C [10] 1 1 0 1 0 4 hYn hCn
    (by simpa only [Nat.zero_add] using h52)
  have h52Following : paddedScan (aligned Y1 0 1) 1 1
      (8+exitCarry (aligned Y1 0 1).reverse 1) 4=C1++[10] := by
    simpa only [hYHead,hY1r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      hEighteenMod,Y1,C1] using h52Tail
  have hC1n := flush_target_nonempty Y1 C1 0 1 1 1
    (8+exitCarry (aligned Y1 0 1).reverse 1) 4 10 hY1n h52Following
  have hC1Head : C1.headD 0=9 :=
    state_zero_eight_output_nine Y1 C1 hY1 hC1 hY1I hY1n hC1n
      hY1r hCTail hY1S h52Following
  have hC1I : bounded (aligned C1 0 1) := by
    simpa only [hCHead,Nat.add_zero,Nat.reduceDiv,C1] using
      image_tail_bounded C 0 1 hCn hCI
  have hC1q := reverse_bit (aligned C1 0 1) 0 hC1I (by decide)
  have hNineDiv := nine_div (exitCarry (aligned C1 0 1).reverse 0) hC1q
  have h54Head := padded_aligned_head C D [] 0 1 1 0 6 2 hCn hDn
    (by simpa only [List.append_nil] using h54)
  have hC1ImageOne : exitCarry (aligned C1 0 1).reverse 0=1 :=
    six_to_seven_bit (exitCarry (aligned C1 0 1).reverse 0)
      (by simpa only [hCHead,hDHead,hCTail,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,hNineDiv,C1] using h54Head)
  have h54Tail := padded_aligned_tail C D [] 0 1 1 0 6 2 hCn hDn
    (by simpa only [List.append_nil] using h54)
  have h54Following : paddedScan (aligned C1 0 1) 1 0 0 2=D1 := by
    simpa only [hCHead,hCTail,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hC1ImageOne,List.append_nil,C1,D1] using h54Tail
  have hD1n := scan_target_nonempty (aligned C1 0 1) D1 1 0 0 2 h54Following
  have hC1FollowingBit := reverse_bit C1.tail 1 (tail_bounded C1 hC1) (by decide)
  have hC1FollowingOne : exitCarry C1.tail.reverse 1=1 :=
    nine_positive_tail (exitCarry C1.tail.reverse 1) hC1FollowingBit
      (by simpa only [reverse_head C1 1 hC1n,hC1Head,C1] using hCTail)
  have hC1Image : aligned C1 0 1=9::aligned C1.tail 0 1 := by
    simpa only [hC1Head,hC1FollowingOne,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using image_word C1 0 1 hC1n
  have hD1Map := h54Following
  rw [hC1Image,padded_scan_cons] at hD1Map
  have hD1Head : D1.headD 0=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hD1Map
    have hz : (0:Nat)=D1.headD 0 := by
      simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh
    exact hz.symm
  have hD1I : bounded (aligned D1 0 0) := by
    simpa only [hDHead,Nat.add_zero,Nat.reduceDiv,D1] using
      image_tail_bounded D 0 0 hDn hDI
  have hD1q := reverse_bit (aligned D1 0 0) 0 hD1I (by decide)
  have hFourteenMod := fourteen_mod (exitCarry (aligned D1 0 0).reverse 0) hD1q
  have h56Tail := padded_aligned_tail D E [16] 0 0 1 0 4 8 hDn hEn h56
  have h56Following : paddedScan (aligned D1 0 0) 1 0
      (4+exitCarry (aligned D1 0 0).reverse 0) 8=E1++[16] := by
    simpa only [hDHead,hDTail,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hFourteenMod,D1,E1] using h56Tail
  have hE1n := flush_target_nonempty D1 E1 0 0 1 0
    (4+exitCarry (aligned D1 0 0).reverse 0) 8 16 hD1n h56Following
  have hs := reverse_bit D1.tail 0 (tail_bounded D1 hD1) (by decide)
  have hJ : bounded (aligned D1.tail 0 0) := by
    simpa only [hD1Head,Nat.add_zero,Nat.reduceDiv] using
      image_tail_bounded D1 0 0 hD1n hD1I
  have hq := reverse_bit (aligned D1.tail 0 0) 0 hJ (by decide)
  have hr := reverse_bit E1.tail 1 (tail_bounded E1 hE1) (by decide)
  have hSmall : exitCarry D1.tail.reverse 0%10=exitCarry D1.tail.reverse 0 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hs (by decide))
  have h56Cell := padded_aligned_head D1 E1 [16] 0 0 1 0 4 8 hD1n hE1n h56Following
  have hE1Port : (E1.headD 0+exitCarry E1.tail.reverse 1)/10=1 := by
    simpa only [reverse_head E1 1 hE1n,E1] using hETail
  exact zero56_positive_impossible (exitCarry D1.tail.reverse 0)
    (exitCarry (aligned D1.tail 0 0).reverse 0) (E1.headD 0)
    (exitCarry E1.tail.reverse 1) hs hq hr
    (by simpa only [hD1Head,Nat.add_zero,Nat.zero_add,Nat.reduceDiv,
      Nat.reduceMod,hSmall] using h56Cell) hE1Port

theorem phase52_ten_history_forces_nine
    (Y C D E : List Nat)
    (hY : bounded Y) (hC : bounded C) (hD : bounded D) (hE : bounded E)
    (hYI : bounded (aligned Y 1 1))
    (hCI : bounded (aligned C 0 1))
    (hDI : bounded (aligned D 0 0))
    (hYr : exitCarry Y.reverse 1=0)
    (hYS : Terminal16State (Y++[16,16]) 8)
    (hCRows : (C.headD 0=9 ∧ exitCarry C.tail.reverse 1=1) ∨
      (C.headD 0=10 ∧ exitCarry C.tail.reverse 1=0))
    (hDHead : D.headD 0=7) (hDTail : exitCarry D.tail.reverse 0=0)
    (hEHead : E.headD 0=10) (hETail : exitCarry E.tail.reverse 1=1)
    (h52 : paddedScan (aligned Y 1 1) 0 1
      (exitCarry (aligned Y 1 1).reverse 1) 4=C++[10])
    (h54 : paddedScan (aligned C 0 1) 1 0
      (6+exitCarry (aligned C 0 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (4+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]) :
    Y=9::Y.tail ∧ bounded Y.tail ∧ bounded (aligned Y.tail 1 1) ∧
    exitCarry Y.tail.reverse 1=0 ∧ Y.tail≠[] ∧
    Terminal16State (Y.tail++[16,16]) 1 ∧
    C.headD 0=9+exitCarry (aligned Y.tail 1 1).reverse 1 ∧
    paddedScan (aligned Y.tail 1 1) 0 1
      ((9+exitCarry (aligned Y.tail 1 1).reverse 1)%10) 4=C.tail++[10] := by
  have hYn := reverse_zero_nonempty Y hYr
  have hCn := flush_target_nonempty Y C 1 1 0 1
    (exitCarry (aligned Y 1 1).reverse 1) 4 10 hYn h52
  have hYt := tail_bounded Y hY
  have hr := reverse_bit Y.tail 1 hYt (by decide)
  let G := aligned Y.tail ((Y.headD 0+1)/10) 1
  have hG : bounded G := image_tail_bounded Y 1 1 hYn hYI
  have hq := reverse_bit G 1 hG (by decide)
  have hYL : 8≤Y.headD 0+1 := by
    simpa only [List.append_assoc,head_append Y ([16,16]++[16]) hYn] using
      (terminal16_head_bounds (Y++[16,16]) 8 hYS).1
  have hylo := eight_lower_seven (Y.headD 0) hYL
  have hYPort : (Y.headD 0+exitCarry Y.tail.reverse 1)/10=0 := by
    simpa only [reverse_head Y 1 hYn] using hYr
  have hyhi := reverse_zero_upper (Y.headD 0) (exitCarry Y.tail.reverse 1) hYPort
  have hCHeads : C.headD 0=9 ∨ C.headD 0=10 := by
    rcases hCRows with hNine|hTen
    · exact Or.inl hNine.1
    · exact Or.inr hTen.1
  have h52Head := padded_aligned_head Y C [10] 1 1 0 1 0 4 hYn hCn
    (by simpa only [Nat.zero_add] using h52)
  have hRows := first52_rows (Y.headD 0) (exitCarry Y.tail.reverse 1)
    (exitCarry G.reverse 1) (C.headD 0) hylo hyhi hr hq hYPort hCHeads
    (by simpa only [Nat.add_zero,Nat.zero_add,G] using h52Head)
  rcases hRows with hEight|hNine
  · obtain ⟨hYHead,hYTail,hCHead⟩ := hEight
    have hCTail : exitCarry C.tail.reverse 1=1 := by
      rcases hCRows with hcNine|hcTen
      · exact hcNine.2
      · have hh : (9:Nat)=10 := hCHead.symm.trans hcTen.1
        exact False.elim ((by decide : ¬((9:Nat)=10)) hh)
    exact False.elim (phase52_eight_ten_history_impossible Y C D E
      hY hC hD hE hYI hCI hDI hYr hYS hYHead hCHead hCTail
      hDHead hDTail hEHead hETail h52 h54 h56)
  · obtain ⟨hYHead,hYTail,hCHead⟩ := hNine
    have hWord : Y=9::Y.tail := by
      simpa only [hYHead] using head_word Y hYn
    have hTailImage : bounded (aligned Y.tail 1 1) := by
      simpa only [G,hYHead,Nat.reduceAdd,Nat.reduceDiv] using hG
    have hTailNe := reverse_zero_nonempty Y.tail hYTail
    have hTailState : Terminal16State (Y.tail++[16,16]) 1 := by
      have hh := state_normal_tail Y [16,16] 8 hYn hYS
        (by simpa only [hYHead] using (by decide : (8:Nat)≤9))
        (by simpa only [hYHead] using (by decide : (9:Nat)≤8+9))
      simpa only [hYHead,Nat.reduceSub] using hh
    have hTarget : C.headD 0=9+exitCarry (aligned Y.tail 1 1).reverse 1 := by
      simpa only [G,hYHead,Nat.reduceAdd,Nat.reduceDiv] using hCHead
    have h52Tail := padded_aligned_tail Y C [10] 1 1 0 1 0 4 hYn hCn
      (by simpa only [Nat.zero_add] using h52)
    have hFollowing : paddedScan (aligned Y.tail 1 1) 0 1
        ((9+exitCarry (aligned Y.tail 1 1).reverse 1)%10) 4=C.tail++[10] := by
      simpa only [hYHead,hYTail,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero] using h52Tail
    exact ⟨hWord,hYt,hTailImage,hYTail,hTailNe,hTailState,hTarget,hFollowing⟩

#print axioms phase52_eight_ten_history_impossible
#print axioms phase52_ten_history_forces_nine
end PhaseFiftyTwoSevenTenSourceNine
end UniformCapLeftTailDynamics
