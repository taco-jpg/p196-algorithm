import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Exact local consequences of the original C14 phase50 remainder.
The state3 source and state1 target retain both complete words and ports.
The genuine head2 deficit remains; its following reverse outlet is forced
to1. A finite literal witness records the scope boundary.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseThirtyNinePrefixFilters
open PhaseTwentySevenTenFiveDeficit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyStateThreeRemainder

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

private theorem state_head_lower (W S : List Nat) (b : Nat)
    (hW : W≠[]) (h : Terminal16State (W++S) b) :
    b≤W.headD 0+1 := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simpa only [List.cons_append,List.headD_cons] using
      (terminal16_head_bounds ((x::X)++S) b h).1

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
  have hMap : phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨A,_,hA,_,_,hReverse,hTail⟩ :=
    scan_deficit_one_step F (U++[16]) i p b hF hi hNe hb hs hMap
  exact ⟨A,1,9,hA,by decide,by omega,hTail⟩

private theorem state_ten_four_ten_zero_impossible (W : List Nat)
    (hW : bounded W) (hR : exitCarry W.reverse 0=0)
    (hState : Terminal16State (W++[4,10]) 10) : False := by
  revert hW hR hState
  induction W with
  | nil =>
    intro hW hR hState
    have hh : (10:Nat)≤5 := by
      simpa only [List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds ([4,10] : List Nat) 10 hState).1
    exact (by decide : ¬((10:Nat)≤5)) hh
  | cons x X ih =>
    intro hW hR hState
    have hX : bounded X := fun y hy => hW y (List.mem_cons_of_mem x hy)
    have hr : (x+exitCarry X.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hR
    have hlo : 10≤x+1 := by
      simpa only [List.cons_append,List.headD_cons] using
        (terminal16_head_bounds ((x::X)++[4,10]) 10 hState).1
    have hx : x=9 := by omega
    have hXr : exitCarry X.reverse 0=0 := by omega
    have hs : Terminal16State ((10-1)::(X++[4,10])) 10 := by
      simpa only [List.cons_append,hx,Nat.reduceSub] using hState
    have hNext := terminal16_deficit_following_state (X++[4,10]) 10 (by decide) hs
    exact ih hX hXr hNext

private theorem remainder_head_upper (v a q w c : Nat)
    (ha : a≤1) (hq : q≤1) (hc : c≤1)
    (hSource : (v+a)/10=0) (hTarget : (w+c)/10=0)
    (hMap : ((v%10+(v+a)%10)+1)%10+
      ((v%10+(v+a)%10)+q)/10=w) : v≤8 := by
  by_cases hv : v≤8
  · exact hv
  · have hv9 : v=9 := by omega
    subst v
    have ha0 : a=0 := by omega
    subst a
    have hw : w=10 := by
      rcases bit_cases q hq with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap <;> omega
    omega

private theorem padding_five (q : Nat) (hq : q≤1) :
    (5+q)%10=5+q ∧ (5+q)/10=0 := by
  constructor <;> omega

structure StateThreeDeficitData (V W : List Nat) : Prop where
  source_word : V=2::V.tail
  target_word : W=6::W.tail
  source_tail_bounded : bounded V.tail
  image_tail_bounded : bounded (aligned V.tail 0 0)
  source_tail_nonempty : V.tail≠[]
  source_tail_reverse : exitCarry V.tail.reverse 0=1
  source_tail_forward : exitCarry V.tail 0=0
  source_tail_state : Terminal16State (V.tail++[4,10]) 10
  target_tail_nonempty : W.tail≠[]
  target_tail_forward : exitCarry W.tail 0=1
  target_tail_state : Terminal16State (W.tail++[16,16]) 5
  full_tail_map : paddedScan (aligned V.tail 0 0) 0 0
    (5+exitCarry (aligned V.tail 0 0).reverse 0) 8=W.tail++[16]

structure StateThreeRemainderData (V W : List Nat) : Prop where
  source_bounded : bounded V
  image_bounded : bounded (aligned V 0 0)
  source_nonempty : V≠[]
  source_reverse : exitCarry V.reverse 0=0
  source_forward : exitCarry V 0=0
  source_state : Terminal16State (V++[4,10]) 3
  target_bounded : bounded W
  target_nonempty : W≠[]
  target_reverse : exitCarry W.reverse 1=0
  target_forward : exitCarry W 1=1
  target_state : Terminal16State (W++[16,16]) 1
  full_map : paddedScan (aligned V 0 0) 1 0
    (exitCarry (aligned V 0 0).reverse 0) 8=W++[16]
  head_lower : 2≤V.headD 0
  head_upper : V.headD 0≤8
  deficit : V.headD 0=2 → StateThreeDeficitData V W

theorem state_three_remainder_heads (V W : List Nat)
    (hV : bounded V) (hI : bounded (aligned V 0 0))
    (hVn : V≠[]) (hVr : exitCarry V.reverse 0=0)
    (hVf : exitCarry V 0=0)
    (hVS : Terminal16State (V++[4,10]) 3)
    (hW : bounded W) (hWn : W≠[])
    (hWr : exitCarry W.reverse 1=0) (hWf : exitCarry W 1=1)
    (hWS : Terminal16State (W++[16,16]) 1)
    (hMap : paddedScan (aligned V 0 0) 1 0
      (exitCarry (aligned V 0 0).reverse 0) 8=W++[16]) :
    StateThreeRemainderData V W := by
  have hA := tail_bounded V hV
  have hB := tail_bounded W hW
  have ha := reverse_bit V.tail 0 hA (by decide)
  have hc := reverse_bit W.tail 1 hB (by decide)
  have hIT := image_tail_bounded V 0 0 hVn hI
  have hq := reverse_bit _ 0 hIT (by decide)
  have hSource := (reverse_head V 0 hVn).symm.trans hVr
  have hTarget := (reverse_head W 1 hWn).symm.trans hWr
  have hMap0 : paddedScan (aligned V 0 0) 1 0
      (0+exitCarry (aligned V 0 0).reverse 0) 8=W++[16] := by
    simpa only [Nat.zero_add] using hMap
  have hHead := padded_aligned_head V W [16] 0 0 1 0 0 8 hVn hWn hMap0
  have hUpper : V.headD 0≤8 :=
    remainder_head_upper (V.headD 0) (exitCarry V.tail.reverse 0)
      (exitCarry (aligned V.tail ((V.headD 0+0)/10) 0).reverse 0)
      (W.headD 0) (exitCarry W.tail.reverse 1) ha hq hc hSource hTarget
      (by simpa only [Nat.add_zero,Nat.zero_add] using hHead)
  have hLower : 2≤V.headD 0 := by
    have hh := state_head_lower V [4,10] 3 hVn hVS
    omega
  have hDeficit : V.headD 0=2 → StateThreeDeficitData V W := by
    intro hTwo
    have hVWord : V=2::V.tail := by simpa only [hTwo] using head_word V hVn
    have hDeficitState : Terminal16State ((3-1)::(V.tail++[4,10])) 3 := by
      have hh := Eq.mp
        (congrArg (fun A : List Nat => Terminal16State (A++[4,10]) 3) hVWord) hVS
      simpa only [List.cons_append,Nat.reduceSub] using hh
    have hAS : Terminal16State (V.tail++[4,10]) 10 :=
      terminal16_deficit_following_state (V.tail++[4,10]) 3 (by decide) hDeficitState
    have hAr : exitCarry V.tail.reverse 0=1 := by
      rcases bit_cases _ ha with hZero|hOne
      · exact False.elim (state_ten_four_ten_zero_impossible V.tail hA hZero hAS)
      · exact hOne
    have hAI : bounded (aligned V.tail 0 0) := by
      simpa only [hTwo,Nat.reduceAdd,Nat.reduceDiv] using hIT
    have hAq := reverse_bit (aligned V.tail 0 0) 0 hAI (by decide)
    have hImageWord : aligned V 0 0=5::aligned V.tail 0 0 := by
      have hh := image_word V 0 0 hVn
      simpa only [hTwo,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    have hWHead : W.headD 0=6 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hMap
      have hComputed : 6=W.headD 0 := by
        simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,
          padded_scan_cons,List.headD_cons,head_append W [16] hWn,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,(padding_five _ hAq).2] using hh
      exact hComputed.symm
    have hWWord : W=6::W.tail := by simpa only [hWHead] using head_word W hWn
    have hCut := padded_aligned_tail V W [16] 0 0 1 0 0 8 hVn hWn hMap0
    have hTailMap : paddedScan (aligned V.tail 0 0) 0 0
        (5+exitCarry (aligned V.tail 0 0).reverse 0) 8=W.tail++[16] := by
      simpa only [hTwo,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        (padding_five _ hAq).1] using hCut
    have hAf : exitCarry V.tail 0=0 := by
      have hh := Eq.mp (congrArg (fun A : List Nat => exitCarry A 0=0) hVWord) hVf
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
    have hBf : exitCarry W.tail 0=1 := by
      have hh := Eq.mp (congrArg (fun A : List Nat => exitCarry A 1=1) hWWord) hWf
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
    have hBn : W.tail≠[] := by
      intro hn
      have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
      exact (by decide : ¬((0:Nat)=1)) hh
    have hBS : Terminal16State (W.tail++[16,16]) 5 := by
      have hh := state_normal_tail W [16,16] 1 hWn hWS (by omega) (by omega)
      simpa only [hWHead,Nat.reduceSub] using hh
    exact ⟨hVWord,hWWord,hA,hAI,zero_inlet_one_nonempty V.tail hAr,
      hAr,hAf,hAS,hBn,hBf,hBS,hTailMap⟩
  exact ⟨hV,hI,hVn,hVr,hVf,hVS,hW,hWn,hWr,hWf,hWS,hMap,hLower,hUpper,hDeficit⟩

theorem local_remainder_witness :
    StateThreeRemainderData [2,16,8] [6,8,11] := by
  have hV : bounded ([2,16,8] : List Nat) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hI : bounded (aligned ([2,16,8] : List Nat) 0 0) := by
    change bounded ([5,12,17] : List Nat)
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hW : bounded ([6,8,11] : List Nat) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hVS : Terminal16State (([2,16,8] : List Nat)++[4,10]) 3 := by
    refine ⟨[9,6,2,2,8],1,2,?_,by decide,by decide,by decide⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
  have hWS : Terminal16State (([6,8,11] : List Nat)++[16,16]) 1 := by
    refine ⟨[5,3,8,8,8],0,1,?_,by decide,by decide,by decide⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
  exact state_three_remainder_heads [2,16,8] [6,8,11]
    hV hI (by decide) (by decide) (by decide) hVS
    hW (by decide) (by decide) (by decide) hWS (by decide)

#print axioms state_three_remainder_heads
#print axioms local_remainder_witness
end PhaseFiftyStateThreeRemainder
end UniformCapLeftTailDynamics
