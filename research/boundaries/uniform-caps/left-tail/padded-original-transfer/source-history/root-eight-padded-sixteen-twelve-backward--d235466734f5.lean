import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact backward50 coupling with full words and literal terminal10 states.
Both normal cells reuse the established aligned padded normal-step theorem.
The actual outer inlet at the following cell is retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedSixteenTwelveBackward

private theorem state_six_actual_zero_cell
    (m s q z g : Nat) (hm : 5≤m) (hs : s≤1) (hq : q≤1)
    (hr : m+s≤9) (hz : z=4 ∨ z=9)
    (hg : g=(m+1)%10+(m+s)%10)
    (he : g%10+4+(g+q)/10=z) :
    m=6 ∧ s=1 ∧ z=9 ∧ g=14 := by
  by_cases hn : m=9
  · have hs0 : s=0 := by omega
    have hg9 : g=9 := by
      simpa only [hn,hs0,Nat.reduceAdd,Nat.reduceMod] using hg
    have hc : (g+q)/10≤1 := by omega
    have hbad : 13+(g+q)/10=z := by
      simpa only [hg9,Nat.reduceMod,Nat.reduceAdd] using he
    rcases hz with h4|h9 <;> omega
  · have hm8 : m≤8 := by omega
    have hm1 : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    have hms : (m+s)%10=m+s := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hms] at hg
    have hlo : 11≤g := by omega
    have hhi : g≤18 := by omega
    have hdiv : g/10=1 := by omega
    have hcarry : (g+q)/10=1 := by omega
    have hmod := Nat.mod_add_div g 10
    rw [hdiv] at hmod
    rw [hcarry] at he
    rcases hz with h4|h9
    · omega
    · exact ⟨by omega,by omega,h9,by omega⟩

structure SixteenTwelveBackwardData
    (X Y : List Nat) (z a b r s : Nat) (T : List Nat) : Prop where
  source_bounded : bounded X
  image_bounded : bounded (aligned X 0 1)
  source_forward : exitCarry X 0=0
  source_reverse : exitCarry X.reverse 1=0
  source_state : Terminal16State (X++[10]) 2
  target_cases : z=4 ∨ z=9
  full_map : paddedScan (aligned X 0 1) 0 0
    (8+exitCarry (aligned X 0 1).reverse 0) 1=16::12::z::Y
  source_word : X=a::b::T
  middle_reverse : exitCarry (b::T).reverse 1=r
  tail_reverse : exitCarry T.reverse 1=s
  middle_state : Terminal16State ((b::T)++[10]) (a-2)
  tail_state : Terminal16State (T++[10]) (b-(a-2))
  first_step : AlignedPaddedState (b::T) (12::z::Y) 0 1 0 8 1 r
  second_step : AlignedPaddedState T (z::Y) r 1 0 4 1 s
  rows : (a=4 ∧ r=0 ∧ b=2 ∧ s=0) ∨
    (a=4 ∧ r=0 ∧ b=6 ∧ s=1) ∨
    (a=8 ∧ r=1 ∧ b=12 ∧ s=0)
  tail_forward : exitCarry T (b/10)=0
  tail_nonempty : T≠[]
  tail_length : T.length=Y.length

theorem complete_sixteen_twelve_backward
    (X Y : List Nat) (z : Nat)
    (hX : bounded X) (hI : bounded (aligned X 0 1))
    (hf : exitCarry X 0=0) (hr : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[10]) 2)
    (hz : z=4 ∨ z=9)
    (hMap : paddedScan (aligned X 0 1) 0 0
      (8+exitCarry (aligned X 0 1).reverse 0) 1=16::12::z::Y) :
    ∃ a b r s T, SixteenTwelveBackwardData X Y z a b r s T := by
  have hStart : AlignedPaddedState X ((8+8)::12::z::Y) 0 1 0 8 1 0 := by
    refine
      { source_bounded := hX
        image_bounded := hI
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hr
        source_reverse_bit := by decide
        scan := ?_ }
    exact ⟨0,8+exitCarry (aligned X 0 1).reverse 0,by decide,by omega,hMap⟩
  obtain ⟨a,M,r,k,hWord,ha,hrb,hkb,hEq,hFirst⟩ :=
    aligned_padded_normal_step X (12::z::Y) 0 1 0 8 1 0 8 hStart
      (by intro hn; cases hn) (by decide) (by decide)
  have hFirstRows : (a=4 ∧ r=0) ∨ (a=8 ∧ r=1) := by
    have hk : k=0 ∨ k=1 := by omega
    rcases hk with hk0|hk1
    · left
      omega
    · right
      omega
  have hMState : Terminal16State (M++[10]) (a-2) := by
    apply terminal16_normal_step (M++[10]) 2 a
    · simpa only [hWord,List.cons_append] using hState
    · rcases hFirstRows with h4|h8 <;> omega
    · rcases hFirstRows with h4|h8 <;> omega
  obtain ⟨b,T,s,l,hMWord,hb,hs,hl,hEq2,hSecond⟩ :=
    aligned_padded_normal_step M (z::Y) 0 1 0 8 1 r 4 hFirst
      (by intro hn; cases hn) (by decide) (by decide)
  have hRowsFour :
      (a=4 ∧ r=0 ∧ b=2 ∧ s=0) ∨
      (a=4 ∧ r=0 ∧ b=6 ∧ s=1) ∨
      (a=8 ∧ r=1 ∧ b=12 ∧ s=0) ∨
      (a=8 ∧ r=1 ∧ b=16 ∧ s=1) := by
    have hlCases : l=0 ∨ l=1 := by omega
    rcases hFirstRows with h4|h8
    · rcases hlCases with hl0|hl1
      · left
        omega
      · right
        left
        omega
    · rcases hlCases with hl0|hl1
      · right
        right
        left
        omega
      · right
        right
        right
        omega
  have hNoSixteen : ¬(a=8 ∧ r=1 ∧ b=16 ∧ s=1) := by
    intro hBad
    rcases hBad with ⟨ha8,hr1,hb16,hs1⟩
    have hTail : bounded (T++[10]) := by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact hSecond.source_bounded y hy
      · have he := List.mem_singleton.mp hy
        subst y
        decide
    have hReverse : exitCarry (T++[10]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,hs1]
        using hSecond.source_reverse
    have hExcess : Terminal16State ((6+10)::(T++[10])) 6 := by
      simpa only [hMWord,ha8,hb16,List.cons_append,Nat.reduceSub,Nat.reduceAdd]
        using hMState
    exact terminal16_excess_reverse_impossible (T++[10]) 6 hExcess hTail hReverse
  have hRows :
      (a=4 ∧ r=0 ∧ b=2 ∧ s=0) ∨
      (a=4 ∧ r=0 ∧ b=6 ∧ s=1) ∨
      (a=8 ∧ r=1 ∧ b=12 ∧ s=0) := by
    rcases hRowsFour with h2|h6|h12|h16
    · exact Or.inl h2
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr h12)
    · exact False.elim (hNoSixteen h16)
  have hTState : Terminal16State (T++[10]) (b-(a-2)) := by
    apply terminal16_normal_step (T++[10]) (a-2) b
    · simpa only [hMWord,List.cons_append] using hMState
    · rcases hRows with h2|h6|h12 <;> omega
    · rcases hRows with h2|h6|h12 <;> omega
  have hFullWord : X=a::b::T :=
    hWord.trans (congrArg (fun L : List Nat => a::L) hMWord)
  have hADiv : a/10=0 := by
    rcases hFirstRows with h4|h8 <;> omega
  have hForward : exitCarry T (b/10)=0 := by
    have hh := hf
    rw [hFullWord] at hh
    simpa only [exitCarry,Nat.add_zero,hADiv] using hh
  have hNonempty : T≠[] := by
    intro hn
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hSecond.scan
    have hEmpty : aligned T r 1=[] :=
      (congrArg (fun L : List Nat => aligned L r 1) hn).trans rfl
    rw [hEmpty] at hBalance hScan
    have hBal : p+i=4 := by
      simpa only [List.reverse_nil,exitCarry,Nat.add_zero] using hBalance
    have hHead := congrArg (fun L : List Nat => L.headD 0) hScan
    change (1+i)+p=z at hHead
    rcases hz with h4|h9 <;> omega
  have hLength : T.length=Y.length := by
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hSecond.scan
    have hh := congrArg List.length hScan
    rw [padded_scan_length,aligned_length] at hh
    simp only [List.length_cons] at hh
    omega
  exact ⟨a,b,r,s,T,{
    source_bounded := hX
    image_bounded := hI
    source_forward := hf
    source_reverse := hr
    source_state := hState
    target_cases := hz
    full_map := hMap
    source_word := hFullWord
    middle_reverse := by simpa only [hMWord] using hFirst.source_reverse
    tail_reverse := hSecond.source_reverse
    middle_state := by simpa only [hMWord] using hMState
    tail_state := hTState
    first_step := by simpa only [hMWord] using hFirst
    second_step := hSecond
    rows := hRows
    tail_forward := hForward
    tail_nonempty := hNonempty
    tail_length := hLength }⟩

structure EightTwelveSixBackwardData
    (X Y : List Nat) (z a b r s : Nat) (T B : List Nat) : Prop where
  earlier : SixteenTwelveBackwardData X Y z a b r s T
  first_eight : a=8
  second_twelve : b=12
  target_nine : z=9
  tail_word : T=6::B
  full_source_word : X=8::12::6::B
  bounded_tail : bounded B
  image_bounded : bounded (aligned B 0 1)
  tail_nonempty : B≠[]
  reverse_tail : exitCarry B.reverse 1=1
  forward_tail : exitCarry B 0=0
  terminal_state : Terminal16State (B++[10]) 0
  complete_image : aligned T 1 1=14::aligned B 0 1
  independent_image_bit : exitCarry (aligned B 0 1).reverse 0≤1
  complete_residual : paddedScan (aligned B 0 1) 1 0
    (4+exitCarry (aligned B 0 1).reverse 0) 1=Y
  length_relation : B.length+1=Y.length

theorem complete_eight_twelve_six_backward
    (X Y : List Nat) (z a b r s : Nat) (T : List Nat)
    (h : SixteenTwelveBackwardData X Y z a b r s T) (ha8 : a=8) :
    ∃ B, EightTwelveSixBackwardData X Y z a b r s T B := by
  have hRow : r=1 ∧ b=12 ∧ s=0 := by
    rcases h.rows with h2|h6|h12 <;> omega
  have hT : bounded T := h.second_step.source_bounded
  have hTI : bounded (aligned T 1 1) := by
    simpa only [hRow.1] using h.second_step.image_bounded
  have hTr : exitCarry T.reverse 1=0 := h.tail_reverse.trans hRow.2.2
  have hTf : exitCarry T 1=0 := by
    simpa only [hRow.2.1,Nat.reduceDiv] using h.tail_forward
  have hState : Terminal16State (T++[10]) 6 := by
    simpa only [ha8,hRow.2.1,Nat.reduceSub] using h.tail_state
  let G := aligned T 1 1
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hTI y (List.mem_reverse.mp hy))
  have hImage : aligned X 0 1=17::4::G := by
    dsimp only [G]
    simp only [h.source_word,aligned_cons,h.middle_reverse,h.tail_reverse,
      ha8,hRow.1,hRow.2.1,hRow.2.2,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv]
  have hInner : exitCarry (4::G).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,q] using
      (show (4+q)/10=0 from Nat.div_eq_of_lt (by omega))
  have hOuter : exitCarry (17::4::G).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (17+exitCarry (4::G).reverse 0)/10=1
    simpa only [hInner] using (show (17+0)/10=1 by decide)
  have hScanT : paddedScan G 0 0 (4+q) 1=z::Y := by
    have hh := h.full_map
    rw [hImage,hOuter] at hh
    change paddedScan (17::4::G) 0 0 9 1=16::12::z::Y at hh
    rw [padded_scan_cons,hInner] at hh
    change 16::paddedScan (4::G) 1 0 7 1=16::12::z::Y at hh
    have ht := (List.cons.inj hh).2
    rw [padded_scan_cons] at ht
    change 12::paddedScan G 0 0 ((4+q)%10) 1=12::z::Y at ht
    have hm : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using (List.cons.inj ht).2
  obtain ⟨m,B,hWord⟩ := List.exists_cons_of_ne_nil h.tail_nonempty
  have hB : bounded B :=
    fun y hy => hT y (by rw [hWord]; exact List.mem_cons_of_mem m hy)
  let v := exitCarry B.reverse 1
  have hv : v≤1 := exit_bound B.reverse 1 (by decide)
    (fun y hy => hB y (List.mem_reverse.mp hy))
  have hSourceQ : (m+v)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,v] using hTr
  have hSmall : m+v≤9 := by omega
  have hLower : 5≤m := by
    have hh := (terminal16_head_bounds (T++[10]) 6 hState).1
    simp only [hWord,List.cons_append,List.headD_cons] at hh
    omega
  let g := (m+1)%10+(m+v)%10
  let I := aligned B ((m+1)/10) 1
  have hIG : G=g::I := by
    dsimp only [G,g,I,v]
    simpa only [hWord] using aligned_cons m B 1 1
  have hI : bounded I :=
    fun y hy => hTI y (by change y∈G; rw [hIG]; exact List.mem_cons_of_mem g hy)
  let w := exitCarry I.reverse 0
  have hw : w≤1 := exit_bound I.reverse 0 (by decide)
    (fun y hy => hI y (List.mem_reverse.mp hy))
  have hqDef : q=(g+w)/10 := by
    change exitCarry G.reverse 0=(g+w)/10
    simp only [hIG,List.reverse_cons,exit_append,exitCarry,w]
  have hHead : g%10+4+(g+w)/10=z := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hScanT
    rw [hIG,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,hqDef,Nat.add_assoc] using hh
  have hFinal := state_six_actual_zero_cell m v w z g hLower hv hw hSmall
    h.target_cases rfl hHead
  have hWordSix : T=6::B := by simpa only [hFinal.1] using hWord
  have hBr : exitCarry B.reverse 1=1 := hFinal.2.1
  have hBf : exitCarry B 0=0 := by
    simpa only [hWordSix,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hBState : Terminal16State (B++[10]) 0 := by
    exact terminal16_normal_step (B++[10]) 6 6
      (by simpa only [hWordSix,List.cons_append] using hState)
      (by decide) (by decide)
  have hBNe : B≠[] := by
    intro hn
    have hEmptyState : Terminal16State ((0+10)::[]) 0 := by
      simpa only [hn,List.nil_append,Nat.reduceAdd] using hBState
    exact terminal16_excess_reverse_impossible [] 0 hEmptyState
      (by intro y hy; cases hy) (by rfl)
  have hImageSix : aligned T 1 1=14::aligned B 0 1 := by
    simp only [hWordSix,aligned_cons,hBr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hBI : bounded (aligned B 0 1) :=
    fun y hy => hTI y (by rw [hImageSix]; exact List.mem_cons_of_mem 14 hy)
  have hBit : exitCarry (aligned B 0 1).reverse 0≤1 :=
    exit_bound (aligned B 0 1).reverse 0 (by decide)
      (fun y hy => hBI y (List.mem_reverse.mp hy))
  have hQOne : q=1 := by
    rw [hqDef,hFinal.2.2.2]
    omega
  have hResidual : paddedScan (aligned B 0 1) 1 0
      (4+exitCarry (aligned B 0 1).reverse 0) 1=Y := by
    have hh := hScanT
    change paddedScan (aligned T 1 1) 0 0 (4+q) 1=z::Y at hh
    rw [hImageSix,hQOne,hFinal.2.2.1,padded_scan_cons] at hh
    change 9::paddedScan (aligned B 0 1) 1 0
      ((14+exitCarry (aligned B 0 1).reverse 0)%10) 1=9::Y at hh
    have hm : (14+exitCarry (aligned B 0 1).reverse 0)%10=
        4+exitCarry (aligned B 0 1).reverse 0 := by
      have hbCases : exitCarry (aligned B 0 1).reverse 0=0 ∨
          exitCarry (aligned B 0 1).reverse 0=1 := by omega
      rcases hbCases with h0|h1
      · simpa only [h0] using (show (14+0)%10=4+0 by decide)
      · simpa only [h1] using (show (14+1)%10=4+1 by decide)
    simpa only [hm] using (List.cons.inj hh).2
  have hLength : B.length+1=Y.length := by
    simpa only [hWordSix,List.length_cons] using h.tail_length
  exact ⟨B,{
    earlier := h
    first_eight := ha8
    second_twelve := hRow.2.1
    target_nine := hFinal.2.2.1
    tail_word := hWordSix
    full_source_word := by simpa only [ha8,hRow.2.1,hWordSix] using h.source_word
    bounded_tail := hB
    image_bounded := hBI
    tail_nonempty := hBNe
    reverse_tail := hBr
    forward_tail := hBf
    terminal_state := hBState
    complete_image := hImageSix
    independent_image_bit := hBit
    complete_residual := hResidual
    length_relation := hLength }⟩

#print axioms complete_sixteen_twelve_backward
#print axioms complete_eight_twelve_six_backward
end PaddedSixteenTwelveBackward
end UniformCapLeftTailDynamics
