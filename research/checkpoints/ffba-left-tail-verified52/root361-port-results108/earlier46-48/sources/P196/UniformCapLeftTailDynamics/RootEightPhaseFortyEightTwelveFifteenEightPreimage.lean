import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Exact original48 source restriction after the retained target12,15,8.
All states retain the literal source suffix[10,13]. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightTwelveFifteenEightPreimage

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


private theorem image_reverse_head (W : List Nat) (l h j : Nat) (hW : W≠[]) :
    exitCarry (aligned W l h).reverse j=
      (((W.headD 0+l)%10+(W.headD 0+exitCarry W.tail.reverse h)%10)+
        exitCarry (aligned W.tail ((W.headD 0+l)/10) h).reverse j)/10 := by
  rw [image_word W l h hW,List.reverse_cons,exit_append] <;> rfl

private theorem padding_mods (q : Nat) (hq : q≤1) :
    (18+q)%10=8+q ∧ (6+q)%10=6+q := by
  rcases bit_cases q hq with rfl|rfl <;> decide

private theorem first_rows (x r q : Nat) (hx : x≤18) (hr : r≤1) (hq : q≤1)
    (hR : (x+r)/10=0)
    (he : (((x+1)%10+(x+r)%10)+0)%10+
      (3+(((x+1)%10+(x+r)%10)+q)/10)=12) :
    (x=4 ∧ r=0 ∧ q=0) ∨ (x=8 ∧ r=1) ∨ (x=9 ∧ r=0 ∧ q=0) := by
  have hxCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem four_following_rows (x r q : Nat)
    (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=0)
    (hI : (((x+0)%10+(x+r)%10)+q)/10=0)
    (he : (((x+0)%10+(x+r)%10)+0)%10+
      (9+(((x+0)%10+(x+r)%10)+q)/10)=15) :
    x=3 ∧ r=0 := by
  have hxCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem nine_following_impossible (x r q : Nat)
    (hl : 7≤x+1) (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=0)
    (hI : (((x+1)%10+(x+r)%10)+q)/10=0)
    (he : (((x+1)%10+(x+r)%10)+0)%10+
      (9+(((x+1)%10+(x+r)%10)+q)/10)=15) : False := by
  have hxCases : x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem eight_following_rows (x r q : Nat)
    (hu : x≤16) (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=1)
    (he : (((x+0)%10+(x+r)%10)+1)%10+
      (8+(((x+0)%10+(x+r)%10)+q)/10)=15) :
    x=13 ∧ r=0 := by
  have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem seven_eight_impossible (x r q : Nat)
    (hl : 7≤x+1) (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=0)
    (he : (((x+1)%10+(x+r)%10)+0)%10+
      (6+(((x+1)%10+(x+r)%10)+q)/10)=8) : False := by
  have hxCases : x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

private theorem remainder_rows (x r q : Nat)
    (hr : r≤1) (hq : q≤1) (hR : (x+r)/10=0)
    (he : (((x+0)%10+(x+r)%10)+0)%10+
      (6+(((x+0)%10+(x+r)%10)+q)/10)=8) :
    (x=1 ∧ r=0) ∨ (x=5 ∧ r=1) := by
  have hxCases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)


private theorem state_seven_zero_image_fifteen_impossible (A Y : List Nat)
    (hA : bounded A) (hAI : bounded (aligned A 1 1))
    (hAr : exitCarry A.reverse 1=0)
    (hAIr : exitCarry (aligned A 1 1).reverse 0=0)
    (hState : Terminal16State (A++[10,13]) 7)
    (hMap : paddedScan (aligned A 1 1) 0 0
      (9+exitCarry (aligned A 1 1).reverse 0) 2=(15::Y)++[4]) : False := by
  have hNe := scan_source_nonempty A Y 1 1 0 0
    (9+exitCarry (aligned A 1 1).reverse 0) 2 15 4 hMap
  have hB := tail_bounded A hA
  have hBI := image_tail_bounded A 1 1 hNe hAI
  have hr := reverse_bit A.tail 1 hB (by decide)
  have hq := reverse_bit (aligned A.tail ((A.headD 0+1)/10) 1) 0 hBI (by decide)
  have hR : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (reverse_head A 1 hNe).symm.trans hAr
  have hI : (((A.headD 0+1)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+
      exitCarry (aligned A.tail ((A.headD 0+1)/10) 1).reverse 0)/10=0 :=
    (image_reverse_head A 1 1 0 hNe).symm.trans hAIr
  have he := padded_aligned_head A (15::Y) [4] 1 1 0 0 9 2
    hNe (by intro hn; cases hn) hMap
  have hE : (((A.headD 0+1)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+0)%10+
      (9+(((A.headD 0+1)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+
        exitCarry (aligned A.tail ((A.headD 0+1)/10) 1).reverse 0)/10)=15 := by
    simpa only [List.headD_cons] using he
  exact nine_following_impossible _ _ _
    (state_head_lower A [10,13] 7 hNe hState) hr hq hR hI hE

private theorem state_seven_eight_impossible (B Y : List Nat)
    (hB : bounded B) (hBI : bounded (aligned B 1 1))
    (hBr : exitCarry B.reverse 1=0)
    (hState : Terminal16State (B++[10,13]) 7)
    (hMap : paddedScan (aligned B 1 1) 0 0
      (6+exitCarry (aligned B 1 1).reverse 0) 2=(8::Y)++[4]) : False := by
  have hNe := scan_source_nonempty B Y 1 1 0 0
    (6+exitCarry (aligned B 1 1).reverse 0) 2 8 4 hMap
  have hTail := tail_bounded B hB
  have hTailI := image_tail_bounded B 1 1 hNe hBI
  have hr := reverse_bit B.tail 1 hTail (by decide)
  have hq := reverse_bit (aligned B.tail ((B.headD 0+1)/10) 1) 0 hTailI (by decide)
  have hR : (B.headD 0+exitCarry B.tail.reverse 1)/10=0 :=
    (reverse_head B 1 hNe).symm.trans hBr
  have he := padded_aligned_head B (8::Y) [4] 1 1 0 0 6 2
    hNe (by intro hn; cases hn) hMap
  have hE : (((B.headD 0+1)%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+0)%10+
      (6+(((B.headD 0+1)%10+(B.headD 0+exitCarry B.tail.reverse 1)%10)+
        exitCarry (aligned B.tail ((B.headD 0+1)/10) 1).reverse 0)/10)=8 := by
    simpa only [List.headD_cons] using he
  exact seven_eight_impossible _ _ _
    (state_head_lower B [10,13] 7 hNe hState) hr hq hR hE

private theorem state_six_fifteen_eight_impossible (A Y : List Nat)
    (hA : bounded A) (hAI : bounded (aligned A 0 1))
    (hAr : exitCarry A.reverse 1=1)
    (hState : Terminal16State (A++[10,13]) 6)
    (hMap : paddedScan (aligned A 0 1) 1 0
      (8+exitCarry (aligned A 0 1).reverse 0) 2=(15::8::Y)++[4]) : False := by
  have hNe := scan_source_nonempty A (8::Y) 0 1 1 0
    (8+exitCarry (aligned A 0 1).reverse 0) 2 15 4 hMap
  have hB := tail_bounded A hA
  have hBIDependent := image_tail_bounded A 0 1 hNe hAI
  have hr := reverse_bit A.tail 1 hB (by decide)
  have hq := reverse_bit (aligned A.tail ((A.headD 0+0)/10) 1) 0 hBIDependent (by decide)
  have hR : (A.headD 0+exitCarry A.tail.reverse 1)/10=1 :=
    (reverse_head A 1 hNe).symm.trans hAr
  have he := padded_aligned_head A (15::8::Y) [4] 0 1 1 0 8 2
    hNe (by intro hn; cases hn) hMap
  have hE : (((A.headD 0+0)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+1)%10+
      (8+(((A.headD 0+0)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+
        exitCarry (aligned A.tail ((A.headD 0+0)/10) 1).reverse 0)/10)=15 := by
    simpa only [List.headD_cons] using he
  obtain ⟨hHead,hBr⟩ := eight_following_rows _ _ _
    (state_head_upper A [10,13] 6 hNe hState) hr hq hR hE
  have hBI : bounded (aligned A.tail 1 1) := by
    simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hBIDependent
  have hStateB : Terminal16State (A.tail++[10,13]) 7 := by
    have hs := state_normal_tail A [10,13] 6 hNe hState
      (by simpa only [hHead] using (by decide : (6:Nat)≤13))
      (by simpa only [hHead] using (by decide : (13:Nat)≤6+9))
    simpa only [hHead,Nat.reduceSub] using hs
  have hqB := reverse_bit (aligned A.tail 1 1) 0 hBI (by decide)
  have hMapB : paddedScan (aligned A.tail 1 1) 0 0
      (6+exitCarry (aligned A.tail 1 1).reverse 0) 2=(8::Y)++[4] := by
    have ht := padded_aligned_tail A (15::8::Y) [4] 0 1 1 0 8 2
      hNe (by intro hn; cases hn) hMap
    simpa only [hHead,hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      (padding_mods _ hqB).2,List.tail_cons] using ht
  exact state_seven_eight_impossible A.tail Y hB hBI hBr hStateB hMapB

structure TwelveFifteenEightPreimageData (S Y J : List Nat) : Prop where
  bounded_source : bounded S
  bounded_source_image : bounded (aligned S 1 1)
  source_reverse : exitCarry S.reverse 1=0
  source_forward : exitCarry S 1=1
  source_state : Terminal16State (S++[10,13]) 2
  full_map : paddedScan (aligned S 1 1) 0 0
    (3+exitCarry (aligned S 1 1).reverse 0) 2=(12::15::8::Y)++[4]
  source_word : S=4::3::J
  canonical_remainder : J=S.drop 2
  bounded_remainder : bounded J
  bounded_remainder_image : bounded (aligned J 0 1)
  remainder_reverse : exitCarry J.reverse 1=0
  remainder_forward : exitCarry J 0=1
  remainder_nonempty : J≠[]
  remainder_state : Terminal16State (J++[10,13]) 1
  first_tail_reverse : exitCarry S.tail.reverse 1=0
  first_tail_image_reverse : exitCarry (aligned S.tail 0 1).reverse 0=0
  first_tail_state : Terminal16State (S.tail++[10,13]) 2
  first_tail_map : paddedScan (aligned S.tail 0 1) 0 0 9 2=(15::8::Y)++[4]
  remainder_map : paddedScan (aligned J 0 1) 0 0
    (6+exitCarry (aligned J 0 1).reverse 0) 2=(8::Y)++[4]
  remainder_head_rows :
    (J.headD 0=1 ∧ exitCarry J.tail.reverse 1=0) ∨
    (J.headD 0=5 ∧ exitCarry J.tail.reverse 1=1)

theorem phase48_twelve_fifteen_eight_preimage (S Y : List Nat)
    (hS : bounded S) (hSI : bounded (aligned S 1 1))
    (hSr : exitCarry S.reverse 1=0) (hSf : exitCarry S 1=1)
    (hState : Terminal16State (S++[10,13]) 2)
    (hMap : paddedScan (aligned S 1 1) 0 0
      (3+exitCarry (aligned S 1 1).reverse 0) 2=(12::15::8::Y)++[4]) :
    ∃ J, TwelveFifteenEightPreimageData S Y J := by
  have hNe := scan_source_nonempty S (15::8::Y) 1 1 0 0
    (3+exitCarry (aligned S 1 1).reverse 0) 2 12 4 hMap
  have hA := tail_bounded S hS
  have hAIDependent := image_tail_bounded S 1 1 hNe hSI
  have hr := reverse_bit S.tail 1 hA (by decide)
  have hq := reverse_bit (aligned S.tail ((S.headD 0+1)/10) 1) 0 hAIDependent (by decide)
  have hR : (S.headD 0+exitCarry S.tail.reverse 1)/10=0 :=
    (reverse_head S 1 hNe).symm.trans hSr
  have he := padded_aligned_head S (12::15::8::Y) [4] 1 1 0 0 3 2
    hNe (by intro hn; cases hn) hMap
  have hE : (((S.headD 0+1)%10+(S.headD 0+exitCarry S.tail.reverse 1)%10)+0)%10+
      (3+(((S.headD 0+1)%10+(S.headD 0+exitCarry S.tail.reverse 1)%10)+
        exitCarry (aligned S.tail ((S.headD 0+1)/10) 1).reverse 0)/10)=12 := by
    simpa only [List.headD_cons] using he
  have hRows := first_rows _ _ _ (bounded_head S hS hNe) hr hq hR hE
  rcases hRows with hFour|hEight|hNine
  · obtain ⟨hHead,hAr,hAIrDependent⟩ := hFour
    have hAI : bounded (aligned S.tail 0 1) := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIDependent
    have hAIr : exitCarry (aligned S.tail 0 1).reverse 0=0 := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIrDependent
    have hStateA : Terminal16State (S.tail++[10,13]) 2 := by
      have hs := state_normal_tail S [10,13] 2 hNe hState
        (by simpa only [hHead] using (by decide : (2:Nat)≤4))
        (by simpa only [hHead] using (by decide : (4:Nat)≤2+9))
      simpa only [hHead,Nat.reduceSub] using hs
    have hMapA0 : paddedScan (aligned S.tail 0 1) 0 0 9 2=(15::8::Y)++[4] := by
      have ht := padded_aligned_tail S (12::15::8::Y) [4] 1 1 0 0 3 2
        hNe (by intro hn; cases hn) hMap
      simpa only [hHead,hAr,hAIr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        List.tail_cons] using ht
    have hMapA : paddedScan (aligned S.tail 0 1) 0 0
        (9+exitCarry (aligned S.tail 0 1).reverse 0) 2=(15::8::Y)++[4] := by
      simpa only [hAIr,Nat.add_zero] using hMapA0
    have hANe := one_inlet_zero_nonempty S.tail hAr
    have hJ := tail_bounded S.tail hA
    have hJIDependent := image_tail_bounded S.tail 0 1 hANe hAI
    have hrJ := reverse_bit S.tail.tail 1 hJ (by decide)
    have hqJDependent := reverse_bit
      (aligned S.tail.tail ((S.tail.headD 0+0)/10) 1) 0 hJIDependent (by decide)
    have hRA : (S.tail.headD 0+exitCarry S.tail.tail.reverse 1)/10=0 :=
      (reverse_head S.tail 1 hANe).symm.trans hAr
    have hIA : (((S.tail.headD 0+0)%10+(S.tail.headD 0+exitCarry S.tail.tail.reverse 1)%10)+
        exitCarry (aligned S.tail.tail ((S.tail.headD 0+0)/10) 1).reverse 0)/10=0 :=
      (image_reverse_head S.tail 0 1 0 hANe).symm.trans hAIr
    have heA := padded_aligned_head S.tail (15::8::Y) [4] 0 1 0 0 9 2
      hANe (by intro hn; cases hn) hMapA
    have hEA : (((S.tail.headD 0+0)%10+(S.tail.headD 0+exitCarry S.tail.tail.reverse 1)%10)+0)%10+
        (9+(((S.tail.headD 0+0)%10+(S.tail.headD 0+exitCarry S.tail.tail.reverse 1)%10)+
          exitCarry (aligned S.tail.tail ((S.tail.headD 0+0)/10) 1).reverse 0)/10)=15 := by
      simpa only [List.headD_cons] using heA
    obtain ⟨hAHead,hJr⟩ := four_following_rows _ _ _ hrJ hqJDependent hRA hIA hEA
    have hJI : bounded (aligned S.tail.tail 0 1) := by
      simpa only [hAHead,Nat.reduceAdd,Nat.reduceDiv] using hJIDependent
    have hStateJ : Terminal16State (S.tail.tail++[10,13]) 1 := by
      have hs := state_normal_tail S.tail [10,13] 2 hANe hStateA
        (by simpa only [hAHead] using (by decide : (2:Nat)≤3))
        (by simpa only [hAHead] using (by decide : (3:Nat)≤2+9))
      simpa only [hAHead,Nat.reduceSub] using hs
    have hqJ := reverse_bit (aligned S.tail.tail 0 1) 0 hJI (by decide)
    have hMapJ : paddedScan (aligned S.tail.tail 0 1) 0 0
        (6+exitCarry (aligned S.tail.tail 0 1).reverse 0) 2=(8::Y)++[4] := by
      have ht := padded_aligned_tail S.tail (15::8::Y) [4] 0 1 0 0 9 2
        hANe (by intro hn; cases hn) hMapA
      simpa only [hAHead,hJr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        (padding_mods _ hqJ).2,List.tail_cons] using ht
    have hSWord : S=4::S.tail := by
      simpa only [hHead] using head_word S hNe
    have hAWord : S.tail=3::S.tail.tail := by
      simpa only [hAHead] using head_word S.tail hANe
    have hWord : S=4::3::S.tail.tail :=
      hSWord.trans (congrArg (fun W : List Nat => 4::W) hAWord)
    have hCanonical : S.tail.tail=S.drop 2 := by
      have hh := congrArg (fun W : List Nat => W.drop 2) hWord
      have hd : S.drop 2=S.tail.tail := by
        simpa only [List.drop_succ_cons,List.drop_zero] using hh
      exact hd.symm
    have hJf : exitCarry S.tail.tail 0=1 := by
      have hh : exitCarry (4::3::S.tail.tail) 1=1 :=
        Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=1) hWord) hSf
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
    have hJNe := one_inlet_zero_nonempty S.tail.tail hJr
    have hK := tail_bounded S.tail.tail hJ
    have hKIDependent := image_tail_bounded S.tail.tail 0 1 hJNe hJI
    have hrK := reverse_bit S.tail.tail.tail 1 hK (by decide)
    have hqK := reverse_bit
      (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 1) 0 hKIDependent (by decide)
    have hRJ : (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 1)/10=0 :=
      (reverse_head S.tail.tail 1 hJNe).symm.trans hJr
    have heJ := padded_aligned_head S.tail.tail (8::Y) [4] 0 1 0 0 6 2
      hJNe (by intro hn; cases hn) hMapJ
    have hEJ : (((S.tail.tail.headD 0+0)%10+
          (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 1)%10)+0)%10+
        (6+(((S.tail.tail.headD 0+0)%10+
          (S.tail.tail.headD 0+exitCarry S.tail.tail.tail.reverse 1)%10)+
          exitCarry (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 1).reverse 0)/10)=8 := by
      simpa only [List.headD_cons] using heJ
    have hJRows := remainder_rows _ _ _ hrK hqK hRJ hEJ
    exact ⟨S.tail.tail,⟨hS,hSI,hSr,hSf,hState,hMap,hWord,hCanonical,hJ,hJI,hJr,hJf,
      hJNe,hStateJ,hAr,hAIr,hStateA,hMapA0,hMapJ,hJRows⟩⟩
  · obtain ⟨hHead,hAr⟩ := hEight
    have hAI : bounded (aligned S.tail 0 1) := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIDependent
    have hStateA : Terminal16State (S.tail++[10,13]) 6 := by
      have hs := state_normal_tail S [10,13] 2 hNe hState
        (by simpa only [hHead] using (by decide : (2:Nat)≤8))
        (by simpa only [hHead] using (by decide : (8:Nat)≤2+9))
      simpa only [hHead,Nat.reduceSub] using hs
    have hqA := reverse_bit (aligned S.tail 0 1) 0 hAI (by decide)
    have hMapA : paddedScan (aligned S.tail 0 1) 1 0
        (8+exitCarry (aligned S.tail 0 1).reverse 0) 2=(15::8::Y)++[4] := by
      have ht := padded_aligned_tail S (12::15::8::Y) [4] 1 1 0 0 3 2
        hNe (by intro hn; cases hn) hMap
      simpa only [hHead,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        (padding_mods _ hqA).1,List.tail_cons] using ht
    exact False.elim (state_six_fifteen_eight_impossible S.tail Y hA hAI hAr hStateA hMapA)
  · obtain ⟨hHead,hAr,hAIrDependent⟩ := hNine
    have hAI : bounded (aligned S.tail 1 1) := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIDependent
    have hAIr : exitCarry (aligned S.tail 1 1).reverse 0=0 := by
      simpa only [hHead,Nat.reduceAdd,Nat.reduceDiv] using hAIrDependent
    have hStateA : Terminal16State (S.tail++[10,13]) 7 := by
      have hs := state_normal_tail S [10,13] 2 hNe hState
        (by simpa only [hHead] using (by decide : (2:Nat)≤9))
        (by simpa only [hHead] using (by decide : (9:Nat)≤2+9))
      simpa only [hHead,Nat.reduceSub] using hs
    have hMapA0 : paddedScan (aligned S.tail 1 1) 0 0 9 2=(15::8::Y)++[4] := by
      have ht := padded_aligned_tail S (12::15::8::Y) [4] 1 1 0 0 3 2
        hNe (by intro hn; cases hn) hMap
      simpa only [hHead,hAr,hAIr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        List.tail_cons] using ht
    have hMapA : paddedScan (aligned S.tail 1 1) 0 0
        (9+exitCarry (aligned S.tail 1 1).reverse 0) 2=(15::8::Y)++[4] := by
      simpa only [hAIr,Nat.add_zero] using hMapA0
    exact False.elim (state_seven_zero_image_fifteen_impossible S.tail (8::Y)
      hA hAI hAr hAIr hStateA hMapA)


private theorem terminal16_deficit_following_state
    (U : List Nat) (b : Nat) (hb : 0<b)
    (hState : Terminal16State ((b-1)::U) b) :
    Terminal16State U 10 := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hState
  have hNe : U++[16]≠[] := by
    intro hz
    have hh := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hMap : PhaseThirtyNinePrefixFilters.phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨A,_,hA,_,_,hReverse,hTail⟩ :=
    PhaseTwentySevenTenFiveDeficit.scan_deficit_one_step
      F (U++[16]) i p b hF hi hNe hb hs hMap
  exact ⟨A,1,9,hA,by decide,
    by simpa only [hReverse] using (by decide : (9:Nat)+1=10+0),hTail⟩

private theorem phase46_eleven_rows (x r q : Nat)
    (hl : 6≤x+1) (hr : r≤1) (hq : q≤1)
    (hR : (x+r)/10=0)
    (he : (((x+0)%10+(x+r)%10)+1)%10+
      (8+(((x+0)%10+(x+r)%10)+q)/10)=11) : x=5 ∧ r=1 := by
  have hxCases : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl
  all_goals rcases bit_cases r hr with rfl|rfl
  all_goals rcases bit_cases q hq with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at *
  all_goals (first | decide | omega)

theorem phase46_eleven_source_five (A Y : List Nat) (z : Nat)
    (hA : bounded A) (hG : bounded (aligned A 0 1++[z]))
    (hAr : exitCarry A.reverse 1=0)
    (hState : Terminal16State (A++[16,16]) 6)
    (hMap : paddedScan (aligned A 0 1++[z]) 1 1
      (8+exitCarry (aligned A 0 1++[z]).reverse 1) 4=(11::Y)++[10]) :
    A=5::A.tail ∧ bounded A.tail ∧ exitCarry A.tail.reverse 1=1 ∧
      Terminal16State (A.tail++[16,16]) 10 := by
  have hNe := one_inlet_zero_nonempty A hAr
  have hTail := tail_bounded A hA
  have hr := reverse_bit A.tail 1 hTail (by decide)
  let g := (A.headD 0+0)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10
  let G := aligned A.tail ((A.headD 0+0)/10) 1++[z]
  have hWordG : aligned A 0 1++[z]=g::G := by
    simpa only [List.cons_append,g,G] using
      congrArg (fun W : List Nat => W++[z]) (image_word A 0 1 hNe)
  have hGTail : bounded G := by
    intro x hx
    apply hG x
    rw [hWordG]
    exact List.mem_cons_of_mem _ hx
  have hq := reverse_bit G 1 hGTail (by decide)
  have hReverse : exitCarry (aligned A 0 1++[z]).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hWordG,List.reverse_cons,exit_append] <;> rfl
  have hCut := hMap
  rw [hReverse,hWordG,padded_scan_cons] at hCut
  have hh := congrArg (fun W : List Nat => W.headD 0) hCut
  have he : (((A.headD 0+0)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+1)%10+
      (8+(((A.headD 0+0)%10+(A.headD 0+exitCarry A.tail.reverse 1)%10)+
        exitCarry G.reverse 1)/10)=11 := by
    simpa only [List.headD_cons,List.cons_append,g] using hh
  have hR : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (reverse_head A 1 hNe).symm.trans hAr
  obtain ⟨hHead,hTailR⟩ := phase46_eleven_rows _ _ _
    (state_head_lower A [16,16] 6 hNe hState) hr hq hR he
  have hWord : A=5::A.tail := by simpa only [hHead] using head_word A hNe
  have hStateFive : Terminal16State (5::(A.tail++[16,16])) 6 := by
    have hs : Terminal16State ((5::A.tail)++[16,16]) 6 :=
      Eq.mp (congrArg (fun W : List Nat => Terminal16State (W++[16,16]) 6) hWord) hState
    simpa only [List.cons_append] using hs
  have hStateTen := terminal16_deficit_following_state
    (A.tail++[16,16]) 6 (by decide) hStateFive
  exact ⟨hWord,hTail,hTailR,hStateTen⟩

#print axioms phase48_twelve_fifteen_eight_preimage
#print axioms phase46_eleven_source_five
end PhaseFortyEightTwelveFifteenEightPreimage
end UniformCapLeftTailDynamics
