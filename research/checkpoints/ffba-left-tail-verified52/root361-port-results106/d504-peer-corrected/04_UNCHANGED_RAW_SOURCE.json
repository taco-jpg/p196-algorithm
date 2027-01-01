import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The complete phase50 remainder with target prefix7,10,9
and its original phase48-derived source state9 forces source15,8,5.
All source/image ports, literal [4,10] suffixes and the complete
remaining scan are kept. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftySevenTenNinePreimage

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

private theorem zero_inlet_one_nonempty (W : List Nat)
    (h : exitCarry W.reverse 0=1) : W≠[] := by
  intro hn
  have hh : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((0:Nat)=1)) hh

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

private theorem first_rows (s a q : Nat)
    (hs : s≤18) (ha : a≤1) (hq : q≤1)
    (hr : (s+a)/10=1)
    (he : ((s+1)%10+(s+a)%10)%10+
      (5+(((s+1)%10+(s+a)%10)+q)/10)=7) :
    (s=10 ∧ a=1) ∨ (s=15 ∧ a=0) := by
  by_cases hTen : s=10
  · refine Or.inl ⟨hTen,?_⟩
    subst s
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)
  · have hFifteen : s=15 := by
      have hCases : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨
          s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
      rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases bit_cases a ha with rfl|rfl <;>
        rcases bit_cases q hq with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)
    refine Or.inr ⟨hFifteen,?_⟩
    subst s
    rcases bit_cases a ha with rfl|rfl <;>
      rcases bit_cases q hq with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> (first | decide | omega)

private theorem ten_state_one_impossible (s a q : Nat)
    (hs : s≤11) (ha : a≤1) (hq : q≤1)
    (hr : (s+a)/10=1)
    (he : ((s+1)%10+(s+a)%10)%10+
      (2+(((s+1)%10+(s+a)%10)+q)/10)=10) : False := by
  have hCases : s=9 ∨ s=10 ∨ s=11 := by omega
  rcases hCases with rfl|rfl|rfl <;>
    rcases bit_cases a ha with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem fifteen_following_rows (s a q : Nat)
    (hlo : 6≤s+1) (hhi : s≤16) (ha : a≤1) (hq : q≤1)
    (hr : (s+a)/10=0)
    (he : (((s+1)%10+(s+a)%10)+1)%10+
      (1+(((s+1)%10+(s+a)%10)+q)/10)=10) : s=8 ∧ a=0 := by
  have hCases : s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 := by omega
  constructor <;>
    rcases hCases with rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_cases a ha with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem eight_following_rows (s a q : Nat)
    (hlo : 2≤s+1) (hhi : s≤12) (ha : a≤1) (hq : q≤1)
    (hr : (s+a)/10=0)
    (he : ((s%10+(s+a)%10)+1)%10+
      (7+((s%10+(s+a)%10)+q)/10)=9) : s=5 ∧ a=0 := by
  have hCases : s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨
      s=6 ∨ s=7 ∨ s=8 ∨ s=9 := by omega
  constructor <;>
    rcases hCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_cases a ha with rfl|rfl <;>
    rcases bit_cases q hq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> (first | decide | omega)

private theorem padding_mods (q : Nat) (hq : q≤1) :
    (2+q)%10=2+q ∧ (11+q)%10=1+q ∧
    (17+q)%10=7+q ∧ (10+q)%10=q := by
  refine ⟨?_,?_,?_,?_⟩ <;> (first | decide | omega)


structure SevenTenNinePreimageData (S Y V : List Nat) : Prop where
  source_bounded : bounded S
  image_bounded : bounded (aligned S 1 0)
  source_reverse : exitCarry S.reverse 0=1
  source_forward : exitCarry S 1=0
  source_state : Terminal16State (S++[4,10]) 9
  full_map : paddedScan (aligned S 1 0) 0 0
    (5+exitCarry (aligned S 1 0).reverse 0) 8=(7::10::9::Y)++[16]
  source_word : S=15::8::5::V
  canonical_remainder : V=S.drop 3
  remainder_bounded : bounded V
  remainder_image_bounded : bounded (aligned V 0 0)
  remainder_reverse : exitCarry V.reverse 0=0
  remainder_forward : exitCarry V 0=0
  remainder_state : Terminal16State (V++[4,10]) 3
  remainder_nonempty : V≠[]
  first_tail_reverse : exitCarry S.tail.reverse 0=0
  second_tail_reverse : exitCarry S.tail.tail.reverse 0=0
  first_tail_state : Terminal16State (S.tail++[4,10]) 6
  second_tail_state : Terminal16State (S.tail.tail++[4,10]) 2
  first_tail_map : paddedScan (aligned S.tail 1 0) 1 0
    (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=(10::9::Y)++[16]
  second_tail_map : paddedScan (aligned S.tail.tail 0 0) 1 0
    (7+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8=(9::Y)++[16]
  remainder_map : paddedScan (aligned V 0 0) 1 0
    (exitCarry (aligned V 0 0).reverse 0) 8=Y++[16]

theorem phase50_seven_ten_nine_preimage (S Y : List Nat)
    (hS : bounded S) (hI : bounded (aligned S 1 0))
    (hSr : exitCarry S.reverse 0=1) (hSf : exitCarry S 1=0)
    (hState : Terminal16State (S++[4,10]) 9)
    (hMap : paddedScan (aligned S 1 0) 0 0
      (5+exitCarry (aligned S 1 0).reverse 0) 8=(7::10::9::Y)++[16]) :
    ∃ V, SevenTenNinePreimageData S Y V := by
  have hSNe : S≠[] := zero_inlet_one_nonempty S hSr
  have hT : bounded S.tail := tail_bounded S hS
  have ha := reverse_bit S.tail 0 hT (by decide)
  have hIT := image_tail_bounded S 1 0 hSNe hI
  have hq := reverse_bit _ 0 hIT (by decide)
  have hSource := (reverse_head S 0 hSNe).symm.trans hSr
  have hHead := padded_aligned_head S (7::10::9::Y) [16]
    1 0 0 0 5 8 hSNe (by intro hn; cases hn) hMap
  have hFirst := first_rows (S.headD 0) (exitCarry S.tail.reverse 0)
    (exitCarry (aligned S.tail ((S.headD 0+1)/10) 0).reverse 0)
    (bounded_head S hS hSNe) ha hq hSource
    (by simpa only [List.headD_cons] using hHead)
  have hSelected : S.headD 0=15 ∧ exitCarry S.tail.reverse 0=0 := by
    rcases hFirst with hTen|hFifteen
    · obtain ⟨hTen,hTr⟩ := hTen
      have hTNe : S.tail≠[] := zero_inlet_one_nonempty S.tail hTr
      have hTI : bounded (aligned S.tail 1 0) := by
        simpa only [hTen,Nat.reduceAdd,Nat.reduceDiv] using hIT
      have hTq := reverse_bit (aligned S.tail 1 0) 0 hTI (by decide)
      have hTS : Terminal16State (S.tail++[4,10]) 1 := by
        have hh := state_normal_tail S [4,10] 9 hSNe hState
          (by omega) (by omega)
        simpa only [hTen,Nat.reduceSub] using hh
      have hCut := padded_aligned_tail S (7::10::9::Y) [16]
        1 0 0 0 5 8 hSNe (by intro hn; cases hn) hMap
      have hMapT : paddedScan (aligned S.tail 1 0) 0 0
          (2+exitCarry (aligned S.tail 1 0).reverse 0) 8=(10::9::Y)++[16] := by
        simpa only [hTen,hTr,List.tail_cons,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,(padding_mods _ hTq).1] using hCut
      have hTT : bounded S.tail.tail := tail_bounded S.tail hT
      have hTTI := image_tail_bounded S.tail 1 0 hTNe hTI
      have hTHead := padded_aligned_head S.tail (10::9::Y) [16]
        1 0 0 0 2 8 hTNe (by intro hn; cases hn) hMapT
      exact False.elim (ten_state_one_impossible (S.tail.headD 0)
        (exitCarry S.tail.tail.reverse 0)
        (exitCarry (aligned S.tail.tail ((S.tail.headD 0+1)/10) 0).reverse 0)
        (by simpa only [Nat.reduceAdd] using state_head_upper S.tail [4,10] 1 hTNe hTS)
        (reverse_bit S.tail.tail 0 hTT (by decide))
        (reverse_bit _ 0 hTTI (by decide))
        ((reverse_head S.tail 0 hTNe).symm.trans hTr)
        (by simpa only [List.headD_cons] using hTHead))
    · exact hFifteen
  have hTI : bounded (aligned S.tail 1 0) := by
    simpa only [hSelected.1,Nat.reduceAdd,Nat.reduceDiv] using hIT
  have hTq := reverse_bit (aligned S.tail 1 0) 0 hTI (by decide)
  have hTS : Terminal16State (S.tail++[4,10]) 6 := by
    have hh := state_normal_tail S [4,10] 9 hSNe hState
      (by omega) (by omega)
    simpa only [hSelected.1,Nat.reduceSub] using hh
  have hCutT := padded_aligned_tail S (7::10::9::Y) [16]
    1 0 0 0 5 8 hSNe (by intro hn; cases hn) hMap
  have hMapT : paddedScan (aligned S.tail 1 0) 1 0
      (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=(10::9::Y)++[16] := by
    simpa only [hSelected.1,hSelected.2,List.tail_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,(padding_mods _ hTq).2.1] using hCutT
  have hTNe : S.tail≠[] :=
    scan_source_nonempty S.tail (9::Y) 1 0 1 0 _ 8 10 16 hMapT
  have hU : bounded S.tail.tail := tail_bounded S.tail hT
  have hIUT := image_tail_bounded S.tail 1 0 hTNe hTI
  have hTHead := padded_aligned_head S.tail (10::9::Y) [16]
    1 0 1 0 1 8 hTNe (by intro hn; cases hn) hMapT
  have hEight : S.tail.headD 0=8 ∧ exitCarry S.tail.tail.reverse 0=0 :=
    fifteen_following_rows (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0)
      (exitCarry (aligned S.tail.tail ((S.tail.headD 0+1)/10) 0).reverse 0)
      (state_head_lower S.tail [4,10] 6 hTNe hTS)
      (by simpa only [Nat.reduceAdd] using state_head_upper S.tail [4,10] 6 hTNe hTS)
      (reverse_bit S.tail.tail 0 hU (by decide))
      (reverse_bit _ 0 hIUT (by decide))
      ((reverse_head S.tail 0 hTNe).symm.trans hSelected.2)
      (by simpa only [List.headD_cons] using hTHead)
  have hUI : bounded (aligned S.tail.tail 0 0) := by
    simpa only [hEight.1,Nat.reduceAdd,Nat.reduceDiv] using hIUT
  have hUq := reverse_bit (aligned S.tail.tail 0 0) 0 hUI (by decide)
  have hUS : Terminal16State (S.tail.tail++[4,10]) 2 := by
    have hh := state_normal_tail S.tail [4,10] 6 hTNe hTS
      (by omega) (by omega)
    simpa only [hEight.1,Nat.reduceSub] using hh
  have hCutU := padded_aligned_tail S.tail (10::9::Y) [16]
    1 0 1 0 1 8 hTNe (by intro hn; cases hn) hMapT
  have hMapU : paddedScan (aligned S.tail.tail 0 0) 1 0
      (7+exitCarry (aligned S.tail.tail 0 0).reverse 0) 8=(9::Y)++[16] := by
    simpa only [hEight.1,hEight.2,List.tail_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,(padding_mods _ hUq).2.2.1] using hCutU
  have hUNe : S.tail.tail≠[] :=
    scan_source_nonempty S.tail.tail Y 0 0 1 0 _ 8 9 16 hMapU
  have hVBound : bounded S.tail.tail.tail := tail_bounded S.tail.tail hU
  have hIVU := image_tail_bounded S.tail.tail 0 0 hUNe hUI
  have hUHead := padded_aligned_head S.tail.tail (9::Y) [16]
    0 0 1 0 7 8 hUNe (by intro hn; cases hn) hMapU
  have hFive : S.tail.tail.headD 0=5 ∧ exitCarry S.tail.tail.tail.reverse 0=0 :=
    eight_following_rows (S.tail.tail.headD 0)
      (exitCarry S.tail.tail.tail.reverse 0)
      (exitCarry (aligned S.tail.tail.tail ((S.tail.tail.headD 0+0)/10) 0).reverse 0)
      (state_head_lower S.tail.tail [4,10] 2 hUNe hUS)
      (by simpa only [Nat.reduceAdd] using state_head_upper S.tail.tail [4,10] 2 hUNe hUS)
      (reverse_bit S.tail.tail.tail 0 hVBound (by decide))
      (reverse_bit _ 0 hIVU (by decide))
      ((reverse_head S.tail.tail 0 hUNe).symm.trans hEight.2)
      (by simpa only [List.headD_cons] using hUHead)
  let V : List Nat := S.tail.tail.tail
  have hVI : bounded (aligned V 0 0) := by
    simpa only [V,hFive.1,Nat.reduceAdd,Nat.reduceDiv] using hIVU
  have hVq := reverse_bit (aligned V 0 0) 0 hVI (by decide)
  have hVS : Terminal16State (V++[4,10]) 3 := by
    have hh := state_normal_tail S.tail.tail [4,10] 2 hUNe hUS
      (by omega) (by omega)
    simpa only [V,hFive.1,Nat.reduceSub] using hh
  have hCutV := padded_aligned_tail S.tail.tail (9::Y) [16]
    0 0 1 0 7 8 hUNe (by intro hn; cases hn) hMapU
  have hMapV : paddedScan (aligned V 0 0) 1 0
      (exitCarry (aligned V 0 0).reverse 0) 8=Y++[16] := by
    simpa only [V,hFive.1,hFive.2,List.tail_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,(padding_mods _ hVq).2.2.2] using hCutV
  have hSWord : S=15::S.tail := by
    simpa only [hSelected.1] using head_word S hSNe
  have hTWord : S.tail=8::S.tail.tail := by
    simpa only [hEight.1] using head_word S.tail hTNe
  have hUWord : S.tail.tail=5::V := by
    simpa only [V,hFive.1] using head_word S.tail.tail hUNe
  have hWord : S=15::8::5::V :=
    hSWord.trans (congrArg (fun W : List Nat => 15::W)
      (hTWord.trans (congrArg (fun W : List Nat => 8::W) hUWord)))
  have hCanonical : V=S.drop 3 := by
    have hh := congrArg (fun W : List Nat => W.drop 3) hWord
    have hd : S.drop 3=V := by
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    exact hd.symm
  have hVForward : exitCarry V 0=0 := by
    have hh : exitCarry (15::8::5::V) 1=0 :=
      Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=0) hWord) hSf
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
  have hVNe : V≠[] := by
    intro hn
    have hEmpty : aligned V 0 0=[] := by
      rw [hn] <;> rfl
    have hh := hMapV
    rw [hEmpty] at hh
    change ([9] : List Nat)=Y++[16] at hh
    have hLast := congrArg (fun W : List Nat => W.getLastD 0) hh
    change (9:Nat)=(Y++[16]).getLastD 0 at hLast
    rw [List.getLastD_concat] at hLast
    exact (by decide : ¬((9:Nat)=16)) hLast
  exact ⟨V,{
    source_bounded := hS
    image_bounded := hI
    source_reverse := hSr
    source_forward := hSf
    source_state := hState
    full_map := hMap
    source_word := hWord
    canonical_remainder := hCanonical
    remainder_bounded := hVBound
    remainder_image_bounded := hVI
    remainder_reverse := hFive.2
    remainder_forward := hVForward
    remainder_state := hVS
    remainder_nonempty := hVNe
    first_tail_reverse := hSelected.2
    second_tail_reverse := hEight.2
    first_tail_state := hTS
    second_tail_state := hUS
    first_tail_map := hMapT
    second_tail_map := hMapU
    remainder_map := hMapV }⟩

#print axioms phase50_seven_ten_nine_preimage
end PhaseFiftySevenTenNinePreimage
end UniformCapLeftTailDynamics
