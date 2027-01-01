import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The original phase46 state7 and complete phase48 map to prefix7,8,12
force the SAME phase47 source prefix16,11. The whole source,
terminal[10,13] state and complete output suffix are retained.
A separate phase46 first-cell theorem recovers source head9.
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
namespace PhaseFortyEightSevenEightTwelvePreimage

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

private theorem one_inlet_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh


private theorem first_rows (x a q : Nat)
    (hx : x≤18) (ha : a≤1) (hq : q≤1)
    (hr : (x+a)/10=1)
    (he : (((x+1)%10+(x+a)%10)+1)%10+
      (1+(((x+1)%10+(x+a)%10)+q)/10)=7) :
    (x=12 ∧ a=0) ∨ (x=16 ∧ a=1) := by
  by_cases hTwelve : x=12
  · refine Or.inl ⟨hTwelve,?_⟩
    subst x
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)
  · have hSixteen : x=16 := by
      have hCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
      rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases bit_cases a ha with rfl|rfl <;>
        rcases bit_cases q hq with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)
    refine Or.inr ⟨hSixteen,?_⟩
    subst x
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)

private theorem twelve_following_five (x a q : Nat)
    (hlo : 5≤x+1) (hhi : x≤15) (ha : a≤1) (hq : q≤1)
    (hr : (x+a)/10=0)
    (he : ((x+1)%10+(x+a)%10)%10+
      (5+(((x+1)%10+(x+a)%10)+q)/10)=8) : x=5 ∧ a=1 := by
  have hCases : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  constructor <;>
    rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem zero_state_next_twelve_impossible (x a q : Nat)
    (hhi : x≤10) (ha : a≤1) (hq : q≤1) (hr : (x+a)/10=1)
    (he : ((x%10+(x+a)%10)+1)%10+
      (2+((x%10+(x+a)%10)+q)/10)=12) : False := by
    have hCases : x=9 ∨ x=10 := by omega
    rcases hCases with rfl|rfl <;>
      rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem sixteen_following_rows (x a q : Nat)
    (hx : x≤18) (ha : a≤1) (hq : q≤1) (hr : (x+a)/10=1)
    (he : (((x+1)%10+(x+a)%10)+1)%10+
      (4+(((x+1)%10+(x+a)%10)+q)/10)=8) :
    (x=11 ∧ a=0) ∨ (x=15 ∧ a=1) := by
  by_cases hEleven : x=11
  · refine Or.inl ⟨hEleven,?_⟩
    subst x
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)
  · have hFifteen : x=15 := by
      have hCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
      rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases bit_cases a ha with rfl|rfl <;>
        rcases bit_cases q hq with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)
    refine Or.inr ⟨hFifteen,?_⟩
    subst x
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)

private theorem six_state_next_twelve_impossible (x a q : Nat)
    (hhi : x≤16) (ha : a≤1) (hq : q≤1) (hr : (x+a)/10=1)
    (he : (((x+1)%10+(x+a)%10)+1)%10+
      (2+(((x+1)%10+(x+a)%10)+q)/10)=12) : False := by
    have hCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 := by omega
    rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem phase46_sixteen_rows (x a q : Nat)
    (hx : x≤18) (ha : a≤1) (hq : q≤1) (hr : (x+a)/10=0)
    (he : ((x%10+(x+a)%10)+1)%10+
      (6+((x%10+(x+a)%10)+q)/10)=16) : x=9 ∧ a=0 := by
  have hCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  constructor <;>
    rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem padding_mods (q : Nat) (hq : q≤1) :
    (5+q)%10=5+q ∧ (14+q)%10=4+q ∧
    (12+q)%10=2+q ∧ (3+q)%10=3+q ∧ (3+q)/10=0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem state_zero_output_twelve_impossible (B Y : List Nat)
    (hB : bounded B) (hBI : bounded (aligned B 0 1))
    (hBr : exitCarry B.reverse 1=1)
    (hState : Terminal16State (B++[10,13]) 0)
    (hMap : paddedScan (aligned B 0 1) 1 0
      (2+exitCarry (aligned B 0 1).reverse 0) 2=(12::Y)++[4]) : False := by
  have hNe := scan_source_nonempty B Y 0 1 1 0
    (2+exitCarry (aligned B 0 1).reverse 0) 2 12 4 hMap
  have hTail := tail_bounded B hB
  have hTailI := image_tail_bounded B 0 1 hNe hBI
  have ha := reverse_bit B.tail 1 hTail (by decide)
  have hq := reverse_bit (aligned B.tail ((B.headD 0+0)/10) 1) 0 hTailI (by decide)
  have hr : (B.headD 0+exitCarry B.tail.reverse 1)/10=1 :=
    (reverse_head B 1 hNe).symm.trans hBr
  have he := padded_aligned_head B (12::Y) [4] 0 1 1 0 2 2
    hNe (by intro hn; cases hn) hMap
  have hEquation : ((B.headD 0%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+1)%10+
      (2+((B.headD 0%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+
        exitCarry (aligned B.tail ((B.headD 0+0)/10) 1).reverse 0)/10)=12 := by
    simpa only [Nat.add_zero,List.headD_cons] using he
  have hUpper : B.headD 0≤10 := by
    simpa only [Nat.zero_add] using state_head_upper B [10,13] 0 hNe hState
  exact zero_state_next_twelve_impossible _ _ _ hUpper ha hq hr hEquation

private theorem twelve_branch_impossible (A Y : List Nat)
    (hA : bounded A) (hAI : bounded (aligned A 1 1))
    (hAr : exitCarry A.reverse 1=0)
    (hState : Terminal16State (A++[10,13]) 5)
    (hMap : paddedScan (aligned A 1 1) 0 0
      (5+exitCarry (aligned A 1 1).reverse 0) 2=(8::12::Y)++[4]) : False := by
  have hNe := scan_source_nonempty A (12::Y) 1 1 0 0
    (5+exitCarry (aligned A 1 1).reverse 0) 2 8 4 hMap
  have hB := tail_bounded A hA
  have hBIDependent := image_tail_bounded A 1 1 hNe hAI
  have ha := reverse_bit A.tail 1 hB (by decide)
  have hq := reverse_bit (aligned A.tail ((A.headD 0+1)/10) 1) 0
    hBIDependent (by decide)
  have hr : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (reverse_head A 1 hNe).symm.trans hAr
  have he := padded_aligned_head A (8::12::Y) [4] 1 1 0 0 5 2
    hNe (by intro hn; cases hn) hMap
  have hEquation : ((A.headD 0+1)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)%10+
      (5+(((A.headD 0+1)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+
        exitCarry (aligned A.tail ((A.headD 0+1)/10) 1).reverse 0)/10)=8 := by
    simpa only [Nat.add_zero,List.headD_cons] using he
  have hRows := twelve_following_five _ _ _
    (state_head_lower A [10,13] 5 hNe hState)
    (state_head_upper A [10,13] 5 hNe hState) ha hq hr hEquation
  obtain ⟨hFive,hBr⟩ := hRows
  have hBI : bounded (aligned A.tail 0 1) := by
    simpa only [hFive,Nat.reduceAdd,Nat.reduceDiv] using hBIDependent
  have hStateB : Terminal16State (A.tail++[10,13]) 0 := by
    have hs := state_normal_tail A [10,13] 5 hNe hState
      (by simpa only [hFive] using (by decide : (5:Nat)≤5))
      (by simpa only [hFive] using (by decide : (5:Nat)≤5+9))
    simpa only [hFive,Nat.reduceSub] using hs
  have hqB := reverse_bit (aligned A.tail 0 1) 0 hBI (by decide)
  have hMapB : paddedScan (aligned A.tail 0 1) 1 0
      (2+exitCarry (aligned A.tail 0 1).reverse 0) 2=(12::Y)++[4] := by
    have ht := padded_aligned_tail A (8::12::Y) [4] 1 1 0 0 5 2
      hNe (by intro hn; cases hn) hMap
    simpa only [hFive,hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqB).2.2.1,List.tail_cons] using ht
  exact state_zero_output_twelve_impossible A.tail Y hB hBI hBr hStateB hMapB

private theorem state_six_output_twelve_impossible (B Y : List Nat)
    (hB : bounded B) (hBI : bounded (aligned B 1 1))
    (hBr : exitCarry B.reverse 1=1)
    (hState : Terminal16State (B++[10,13]) 6)
    (hMap : paddedScan (aligned B 1 1) 1 0
      (2+exitCarry (aligned B 1 1).reverse 0) 2=(12::Y)++[4]) : False := by
  have hNe := scan_source_nonempty B Y 1 1 1 0
    (2+exitCarry (aligned B 1 1).reverse 0) 2 12 4 hMap
  have hTail := tail_bounded B hB
  have hTailI := image_tail_bounded B 1 1 hNe hBI
  have ha := reverse_bit B.tail 1 hTail (by decide)
  have hq := reverse_bit (aligned B.tail ((B.headD 0+1)/10) 1) 0 hTailI (by decide)
  have hr : (B.headD 0+exitCarry B.tail.reverse 1)/10=1 :=
    (reverse_head B 1 hNe).symm.trans hBr
  have he := padded_aligned_head B (12::Y) [4] 1 1 1 0 2 2
    hNe (by intro hn; cases hn) hMap
  have hEquation : (((B.headD 0+1)%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+1)%10+
      (2+(((B.headD 0+1)%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+
        exitCarry (aligned B.tail ((B.headD 0+1)/10) 1).reverse 0)/10)=12 := by
    simpa only [List.headD_cons] using he
  exact six_state_next_twelve_impossible _ _ _
    (state_head_upper B [10,13] 6 hNe hState) ha hq hr hEquation

structure SevenEightTwelvePreimageData (M Y S : List Nat) : Prop where
  bounded_source : bounded M
  bounded_image : bounded (aligned M 1 1)
  source_reverse : exitCarry M.reverse 1=1
  source_forward : exitCarry M 1=1
  source_state : Terminal16State (M++[10,13]) 7
  full_map : paddedScan (aligned M 1 1) 1 0
    (1+exitCarry (aligned M 1 1).reverse 0) 2=(7::8::12::Y)++[4]
  source_word : M=16::11::S
  canonical_remainder : S=M.drop 2
  bounded_remainder : bounded S
  bounded_remainder_image : bounded (aligned S 1 1)
  remainder_reverse : exitCarry S.reverse 1=0
  remainder_forward : exitCarry S 1=1
  remainder_nonempty : S≠[]
  remainder_state : Terminal16State (S++[10,13]) 2
  first_tail_reverse : exitCarry M.tail.reverse 1=1
  first_tail_state : Terminal16State (M.tail++[10,13]) 9
  first_tail_map : paddedScan (aligned M.tail 1 1) 1 0
    (4+exitCarry (aligned M.tail 1 1).reverse 0) 2=(8::12::Y)++[4]
  first_tail_image_reverse : exitCarry (aligned M.tail 1 1).reverse 0=0
  remainder_map : paddedScan (aligned S 1 1) 0 0
    (3+exitCarry (aligned S 1 1).reverse 0) 2=(12::Y)++[4]

theorem phase48_seven_eight_twelve_preimage (M Y : List Nat)
    (hM : bounded M) (hMI : bounded (aligned M 1 1))
    (hMr : exitCarry M.reverse 1=1) (hMf : exitCarry M 1=1)
    (hState : Terminal16State (M++[10,13]) 7)
    (hMap : paddedScan (aligned M 1 1) 1 0
      (1+exitCarry (aligned M 1 1).reverse 0) 2=(7::8::12::Y)++[4]) :
    ∃ S, SevenEightTwelvePreimageData M Y S := by
  have hMNe := scan_source_nonempty M (8::12::Y) 1 1 1 0
    (1+exitCarry (aligned M 1 1).reverse 0) 2 7 4 hMap
  have hA := tail_bounded M hM
  have hAIDependent := image_tail_bounded M 1 1 hMNe hMI
  have ha := reverse_bit M.tail 1 hA (by decide)
  have hq := reverse_bit (aligned M.tail ((M.headD 0+1)/10) 1) 0
    hAIDependent (by decide)
  have hr : (M.headD 0+exitCarry M.tail.reverse 1)/10=1 :=
    (reverse_head M 1 hMNe).symm.trans hMr
  have he := padded_aligned_head M (7::8::12::Y) [4] 1 1 1 0 1 2
    hMNe (by intro hn; cases hn) hMap
  have hEquation : (((M.headD 0+1)%10+(M.headD 0+exitCarry M.tail.reverse 1)%10)+1)%10+
      (1+(((M.headD 0+1)%10+(M.headD 0+exitCarry M.tail.reverse 1)%10)+
        exitCarry (aligned M.tail ((M.headD 0+1)/10) 1).reverse 0)/10)=7 := by
    simpa only [List.headD_cons] using he
  have hRows := first_rows _ _ _ (bounded_head M hM hMNe) ha hq hr hEquation
  rcases hRows with hTwelve|hSixteen
  · obtain ⟨hHead,hAr⟩ := hTwelve
    have hAI : bounded (aligned M.tail 1 1) := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIDependent
    have hStateA : Terminal16State (M.tail++[10,13]) 5 := by
      have hs := state_normal_tail M [10,13] 7 hMNe hState
        (by simpa only [hHead] using (by decide : (7:Nat)≤12))
        (by simpa only [hHead] using (by decide : (12:Nat)≤7+9))
      simpa only [hHead,Nat.reduceSub] using hs
    have hqA := reverse_bit (aligned M.tail 1 1) 0 hAI (by decide)
    have hMapA : paddedScan (aligned M.tail 1 1) 0 0
        (5+exitCarry (aligned M.tail 1 1).reverse 0) 2=(8::12::Y)++[4] := by
      have ht := padded_aligned_tail M (7::8::12::Y) [4] 1 1 1 0 1 2
        hMNe (by intro hn; cases hn) hMap
      simpa only [hHead,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        (padding_mods _ hqA).1,List.tail_cons] using ht
    exact False.elim (twelve_branch_impossible M.tail Y hA hAI hAr hStateA hMapA)
  · obtain ⟨hHead,hAr⟩ := hSixteen
    have hAI : bounded (aligned M.tail 1 1) := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIDependent
    have hStateA : Terminal16State (M.tail++[10,13]) 9 := by
      have hs := state_normal_tail M [10,13] 7 hMNe hState
        (by simpa only [hHead] using (by decide : (7:Nat)≤16))
        (by simpa only [hHead] using (by decide : (16:Nat)≤7+9))
      simpa only [hHead,Nat.reduceSub] using hs
    have hqA := reverse_bit (aligned M.tail 1 1) 0 hAI (by decide)
    have hMapA : paddedScan (aligned M.tail 1 1) 1 0
        (4+exitCarry (aligned M.tail 1 1).reverse 0) 2=(8::12::Y)++[4] := by
      have ht := padded_aligned_tail M (7::8::12::Y) [4] 1 1 1 0 1 2
        hMNe (by intro hn; cases hn) hMap
      simpa only [hHead,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        (padding_mods _ hqA).2.1,List.tail_cons] using ht
    have hANe := scan_source_nonempty M.tail (12::Y) 1 1 1 0
      (4+exitCarry (aligned M.tail 1 1).reverse 0) 2 8 4 hMapA
    have hS := tail_bounded M.tail hA
    have hSIDependent := image_tail_bounded M.tail 1 1 hANe hAI
    have hsBit := reverse_bit M.tail.tail 1 hS (by decide)
    have hqSDependent := reverse_bit
      (aligned M.tail.tail ((M.tail.headD 0+1)/10) 1) 0 hSIDependent (by decide)
    have hrA : (M.tail.headD 0+exitCarry M.tail.tail.reverse 1)/10=1 :=
      (reverse_head M.tail 1 hANe).symm.trans hAr
    have heA := padded_aligned_head M.tail (8::12::Y) [4] 1 1 1 0 4 2
      hANe (by intro hn; cases hn) hMapA
    have hEquationA : (((M.tail.headD 0+1)%10+
          (M.tail.headD 0+exitCarry M.tail.tail.reverse 1)%10)+1)%10+
        (4+(((M.tail.headD 0+1)%10+
          (M.tail.headD 0+exitCarry M.tail.tail.reverse 1)%10)+
          exitCarry (aligned M.tail.tail ((M.tail.headD 0+1)/10) 1).reverse 0)/10)=8 := by
      simpa only [List.headD_cons] using heA
    have hRowsA := sixteen_following_rows _ _ _
      (bounded_head M.tail hA hANe) hsBit hqSDependent hrA hEquationA
    rcases hRowsA with hEleven|hFifteen
    · obtain ⟨hAHead,hSr⟩ := hEleven
      have hSI : bounded (aligned M.tail.tail 1 1) := by
        simpa only [hAHead,Nat.reduceAdd,Nat.reduceDiv] using hSIDependent
      have hStateS : Terminal16State (M.tail.tail++[10,13]) 2 := by
        have hs := state_normal_tail M.tail [10,13] 9 hANe hStateA
          (by simpa only [hAHead] using (by decide : (9:Nat)≤11))
          (by simpa only [hAHead] using (by decide : (11:Nat)≤9+9))
        simpa only [hAHead,Nat.reduceSub] using hs
      have hqS := reverse_bit (aligned M.tail.tail 1 1) 0 hSI (by decide)
      have hMapS : paddedScan (aligned M.tail.tail 1 1) 0 0
          (3+exitCarry (aligned M.tail.tail 1 1).reverse 0) 2=(12::Y)++[4] := by
        have ht := padded_aligned_tail M.tail (8::12::Y) [4] 1 1 1 0 4 2
          hANe (by intro hn; cases hn) hMapA
        simpa only [hAHead,hSr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
          (padding_mods _ hqS).2.2.2.1,List.tail_cons] using ht
      have hMWord : M=16::M.tail := by
        simpa only [hHead] using head_word M hMNe
      have hAWord : M.tail=11::M.tail.tail := by
        simpa only [hAHead] using head_word M.tail hANe
      have hWord : M=16::11::M.tail.tail :=
        hMWord.trans (congrArg (fun W : List Nat => 16::W) hAWord)
      have hCanonical : M.tail.tail=M.drop 2 := by
        have hh := congrArg (fun W : List Nat => W.drop 2) hWord
        have hd : M.drop 2=M.tail.tail := by
          simpa only [List.drop_succ_cons,List.drop_zero] using hh
        exact hd.symm
      have hSf : exitCarry M.tail.tail 1=1 := by
        have hh : exitCarry (16::11::M.tail.tail) 1=1 :=
          Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=1) hWord) hMf
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
      have hAIWord : aligned M.tail 1 1=3::aligned M.tail.tail 1 1 := by
        simpa only [hAHead,hSr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
          image_word M.tail 1 1 hANe
      have hAIr : exitCarry (aligned M.tail 1 1).reverse 0=0 := by
        rw [hAIWord,List.reverse_cons,exit_append] <;>
          simp only [exitCarry,(padding_mods _ hqS).2.2.2.2]
      exact ⟨M.tail.tail,⟨hM,hMI,hMr,hMf,hState,hMap,hWord,hCanonical,hS,hSI,
        hSr,hSf,one_inlet_zero_nonempty M.tail.tail hSr,hStateS,hAr,hStateA,
        hMapA,hAIr,hMapS⟩⟩
    · obtain ⟨hAHead,hSr⟩ := hFifteen
      have hSI : bounded (aligned M.tail.tail 1 1) := by
        simpa only [hAHead,Nat.reduceAdd,Nat.reduceDiv] using hSIDependent
      have hStateS : Terminal16State (M.tail.tail++[10,13]) 6 := by
        have hs := state_normal_tail M.tail [10,13] 9 hANe hStateA
          (by simpa only [hAHead] using (by decide : (9:Nat)≤15))
          (by simpa only [hAHead] using (by decide : (15:Nat)≤9+9))
        simpa only [hAHead,Nat.reduceSub] using hs
      have hqS := reverse_bit (aligned M.tail.tail 1 1) 0 hSI (by decide)
      have hMapS : paddedScan (aligned M.tail.tail 1 1) 1 0
          (2+exitCarry (aligned M.tail.tail 1 1).reverse 0) 2=(12::Y)++[4] := by
        have ht := padded_aligned_tail M.tail (8::12::Y) [4] 1 1 1 0 4 2
          hANe (by intro hn; cases hn) hMapA
        simpa only [hAHead,hSr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
          (padding_mods _ hqS).2.2.1,List.tail_cons] using ht
      exact False.elim
        (state_six_output_twelve_impossible M.tail.tail Y hS hSI hSr hStateS hMapS)

theorem phase46_sixteen_source_nine (U M : List Nat)
    (hU : bounded U)
    (hG : bounded (aligned U 0 1++[13+exitCarry U 0]))
    (hUr : exitCarry U.reverse 1=0) (hMHead : M.headD 0=16)
    (hMap : paddedScan (aligned U 0 1++[13+exitCarry U 0]) 1 1
      (6+exitCarry (aligned U 0 1++[13+exitCarry U 0]).reverse 1) 4=M++[10]) :
    U=9::U.tail ∧ bounded U.tail ∧ exitCarry U.tail.reverse 1=0 ∧ U.tail≠[] := by
  have hUNe := one_inlet_zero_nonempty U hUr
  have hMNe : M≠[] := by
    intro hn
    have hh : (0:Nat)=16 := by simpa only [hn,List.headD_nil] using hMHead
    exact (by decide : ¬((0:Nat)=16)) hh
  have hTail := tail_bounded U hU
  have ha := reverse_bit U.tail 1 hTail (by decide)
  let g : Nat := (U.headD 0+0)%10+(U.headD 0+exitCarry U.tail.reverse 1)%10
  let H : List Nat := aligned U.tail ((U.headD 0+0)/10) 1++[13+exitCarry U 0]
  have hWord : aligned U 0 1++[13+exitCarry U 0]=g::H := by
    have hh := congrArg (fun W : List Nat => W++[13+exitCarry U 0])
      (image_word U 0 1 hUNe)
    simpa only [List.cons_append,g,H] using hh
  have hH : bounded H := by
    intro x hx
    apply hG x
    rw [hWord]
    exact List.mem_cons_of_mem g hx
  have hq := reverse_bit H 1 hH (by decide)
  have hReverse :
      exitCarry (aligned U 0 1++[13+exitCarry U 0]).reverse 1=
        (g+exitCarry H.reverse 1)/10 := by
    rw [hWord,List.reverse_cons,exit_append] <;> rfl
  have hm := hMap
  rw [hReverse,hWord,padded_scan_cons] at hm
  have hh := congrArg (fun W : List Nat => W.headD 0) hm
  have he : ((U.headD 0%10+(U.headD 0+exitCarry U.tail.reverse 1)%10)+1)%10+
      (6+((U.headD 0%10+(U.headD 0+exitCarry U.tail.reverse 1)%10)+
        exitCarry H.reverse 1)/10)=16 := by
    simpa only [List.headD_cons,head_append M [10] hMNe,hMHead,g,Nat.add_zero] using hh
  have hr : (U.headD 0+exitCarry U.tail.reverse 1)/10=0 :=
    (reverse_head U 1 hUNe).symm.trans hUr
  have hRows := phase46_sixteen_rows _ _ _ (bounded_head U hU hUNe) ha hq hr he
  have hUWord : U=9::U.tail := by
    simpa only [hRows.1] using head_word U hUNe
  exact ⟨hUWord,hTail,hRows.2,one_inlet_zero_nonempty U.tail hRows.2⟩

#print axioms phase48_seven_eight_twelve_preimage
#print axioms phase46_sixteen_source_nine
end PhaseFortyEightSevenEightTwelvePreimage
end UniformCapLeftTailDynamics
