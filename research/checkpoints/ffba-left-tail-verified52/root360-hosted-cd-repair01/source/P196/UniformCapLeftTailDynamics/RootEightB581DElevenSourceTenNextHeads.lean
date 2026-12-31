import P196.UniformCapLeftTailDynamics.RootEightB581DElevenSourceTenTailPort

/-! The same phase44/46/48 maps after source10 retain their complete tails.
The excess16 branch keeps its literal state6 marker. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581DElevenSourceTenTailPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DElevenSourceTenNextHeads

abbrev tenNextImageBit (P : List Nat) : Nat :=
  exitCarry (aligned P.tail 0 1).reverse 1

abbrev tenNextSourceBit (Z : List Nat) : Nat :=
  exitCarry Z.tail.reverse 1

structure DElevenSourceTenNextData (S P Z H : List Nat) : Prop where
  source_ten : S=10::S.tail
  source_tail_reverse : exitCarry S.tail.reverse 0=0
  middle_four : P=4::P.tail
  middle_tail_reverse : exitCarry P.tail.reverse 1=0
  target_word : Z=(15+tenNextImageBit P)::Z.tail
  later_word : H=(10+2*tenNextImageBit P+tenNextSourceBit Z)::H.tail
  image_bit : tenNextImageBit P≤1
  source_bit : tenNextSourceBit Z≤1
  source_tail_bound : bounded S.tail
  middle_tail_bound : bounded P.tail
  target_tail_bound : bounded Z.tail
  later_tail_bound : bounded H.tail
  image44_tail_bound : bounded (aligned S.tail 1 0)
  image46_tail_bound : bounded (aligned P.tail 0 1)
  image48_tail_bound : bounded (aligned Z.tail 1 1)
  source_tail_state : Terminal16State (S.tail++[4,10]) 2
  middle_tail_state : Terminal16State (P.tail++[16,16]) 1
  phase44_tail : paddedScan (aligned S.tail 1 0) 0 0
    (1+exitCarry (aligned S.tail 1 0).reverse 0) 8=P.tail++[16]
  phase46_tail : paddedScan (aligned P.tail 0 1) 0 1
    ((9+tenNextImageBit P)%10) 4=Z.tail
  phase48_tail : paddedScan (aligned Z.tail 1 1) 1 0
    (2*tenNextImageBit P+tenNextSourceBit Z+
      exitCarry (aligned Z.tail 1 1).reverse 0) 2=H.tail++[4]
  later_tail_state : Terminal16State (H.tail++[4,10])
    (1+2*tenNextImageBit P+tenNextSourceBit Z)
  correlated :
    (tenNextImageBit P=0 ∧ tenNextSourceBit Z=1) ∨
    (tenNextImageBit P=1 ∧ tenNextSourceBit Z=0)
  actual_heads :
    (Z=15::Z.tail ∧ H=11::H.tail) ∨
    (Z=16::Z.tail ∧ H=12::H.tail)
  zero_image_terminal : tenNextImageBit P=0 →
    Terminal16State (Z.tail++[13]) 9
  one_image_terminal : tenNextImageBit P=1 →
    Terminal16State (16::(Z.tail++[13])) 6
  original_states : Terminal16State (S++[4,10]) 8 ∧
    Terminal16State (P++[16,16]) 3 ∧ Terminal16State (Z++[13]) 6 ∧
    Terminal16State (H++[4,10]) 9
  original_phase44 : paddedScan (aligned S 1 0) 0 0
    (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16]
  original_phase46 : paddedScan (aligned P 1 1) 0 1
    (6+exitCarry (aligned P 1 1).reverse 1) 4=Z
  original_phase48 : paddedScan (aligned Z 0 1) 1 0
    (8+exitCarry (aligned Z 0 1).reverse 0) 2=H++[4]

private theorem terminal_one_low_zero_pad_nine_impossible
    (V K : List Nat)
    (hState : Terminal16State (V++[16,16]) 1)
    (hSource : exitCarry V.reverse 1=0)
    (hImage : exitCarry (aligned V 0 1).reverse 1=0)
    (hTarget : exitCarry K.reverse 1=0)
    (hMap : paddedScan (aligned V 0 1) 0 1 9 4=K) : False := by
  have hVNe : V≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hSource
    exact (by decide : ¬(1 : Nat)=0) hBad
  have hKNe : K≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hTarget
    exact (by decide : ¬(1 : Nat)=0) hBad
  obtain ⟨x,A,hVWord⟩ : ∃ x A, V=x::A := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨k,C,hKWord⟩ : ∃ k C, K=k::C := by
    cases K with
    | nil => exact False.elim (hKNe rfl)
    | cons k C => exact ⟨k,C,rfl⟩
  let r := exitCarry A.reverse 1
  let g := x%10+(x+r)%10
  let F := aligned A (x/10) 1
  let u := exitCarry F.reverse 1
  let v := exitCarry C.reverse 1
  have hSourceQuot : (x+r)/10=0 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry] using hSource
  have hForm : aligned V 0 1=g::F := by
    simp only [hVWord,aligned_cons,Nat.add_zero,g,F,r]
  have hImageQuot : (g+u)/10=0 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hImage
  have hTargetQuot : (k+v)/10=0 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry] using hTarget
  have hHead : g%10+9=k := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hForm,hKWord,padded_scan_cons,Nat.add_zero,List.headD_cons] using hh
  have hgZero : g=0 := by omega
  have hXR : x=0 ∧ r=0 := by
    dsimp only [g] at hgZero
    omega
  have hDeficit : Terminal16State ((1-1)::(A++[16,16])) 1 := by
    simpa only [hVWord,hXR.1,List.cons_append,Nat.reduceSub] using hState
  have hTailReverse : exitCarry (A++[16,16]).reverse 1=0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hXR.2
  exact terminal16_deficit_reverse_zero_impossible
    (A++[16,16]) 1 (by decide) hDeficit hTailReverse

private theorem phase46_four_positive_target
    (v d z e : Nat) (hv : v≤1) (hd : d≤1) (he : e≤1)
    (hCell : z=(9+v)%10+6+(9+v+d)/10)
    (hReverse : (z+e)/10=1) : v=0 ∧ z=15+d := by
  have hCases : v=0 ∨ v=1 := by omega
  rcases hCases with h0|h1
  · have hQuot : (9+d)/10=d := by omega
    refine ⟨h0,?_⟩
    omega
  · have hz : z=7 := by omega
    omega

private theorem phase48_fifteen_sixteen_arithmetic
    (d e u : Nat) (hd : d≤1) (he : e≤1) (hu : u≤1) :
    (15+d)/10=1 ∧
    (15+d)%10+(15+d+e)%10=10+2*d+e ∧
    (10+2*d+e+u)/10=1 ∧
    (10+2*d+e+1)/10=1 ∧
    (10+2*d+e+1)%10+9=10+2*d+e ∧
    (10+2*d+e+u)%10=2*d+e+u ∧
    9≤10+2*d+e ∧ 10+2*d+e≤18 ∧
    (10+2*d+e)-9=1+2*d+e := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem phase44_phase46_phase48_source_ten_next_heads
    (S P Z H : List Nat)
    (hS : bounded S) (hP : bounded P) (hZ : bounded Z) (hH : bounded H)
    (hImage44 : bounded (aligned S 1 0))
    (hImage46 : bounded (aligned P 1 1))
    (hImage48 : bounded (aligned Z 0 1))
    (hSState : Terminal16State (S++[4,10]) 8)
    (hPState : Terminal16State (P++[16,16]) 3)
    (hZState : Terminal16State (Z++[13]) 6)
    (hHState : Terminal16State (H++[4,10]) 9)
    (hTen : S.headD 0=10)
    (hZReverse : exitCarry Z.reverse 1=1)
    (h44 : paddedScan (aligned S 1 0) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16])
    (h46 : paddedScan (aligned P 1 1) 0 1
      (6+exitCarry (aligned P 1 1).reverse 1) 4=Z)
    (h48 : paddedScan (aligned Z 0 1) 1 0
      (8+exitCarry (aligned Z 0 1).reverse 0) 2=H++[4]) :
    DElevenSourceTenNextData S P Z H := by
  have hSourceTail := phase44_phase46_state_eight_head_ten_tail_reverse_zero
    S P Z hS hP hZ hImage44 hImage46 hSState hTen hZReverse h44 h46
  obtain ⟨A,hSWord⟩ : ∃ A, S=10::A := by
    cases S with
    | nil => exact False.elim ((by decide : ¬(0 : Nat)=10) hTen)
    | cons x A =>
      have hx : x=10 := hTen
      exact ⟨A,congrArg (fun v : Nat => v::A) hx⟩
  have hA : bounded A := fun x hx => hS x
    (by rw [hSWord]; exact List.mem_cons_of_mem 10 hx)
  have hAReverse : exitCarry A.reverse 0=0 := by
    simpa only [hSWord,List.tail_cons] using hSourceTail
  let G := aligned A 1 0
  have h44Word : aligned S 1 0=1::G := by
    simp only [hSWord,aligned_cons,hAReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,G]
  have hG : bounded G := fun x hx => hImage44 x
    (by rw [h44Word]; exact List.mem_cons_of_mem 1 hx)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have h44Zero : exitCarry (aligned S 1 0).reverse 0=0 := by
    simp only [h44Word,List.reverse_cons,exit_append,exitCarry]
    change (1+q)/10=0
    omega
  have hPHead : (P++[16]).headD 0=4 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h44
    rw [h44Zero] at hh
    simpa only [h44Word,padded_scan_cons,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,List.headD_cons] using hh.symm
  obtain ⟨V,hPWord⟩ : ∃ V, P=4::V := by
    cases P with
    | nil => exact False.elim ((by decide : ¬(16 : Nat)=4) hPHead)
    | cons p V =>
      have hp : p=4 := by
        simpa only [List.cons_append,List.headD_cons] using hPHead
      exact ⟨V,congrArg (fun x : Nat => x::V) hp⟩
  have hV : bounded V := fun x hx => hP x
    (by rw [hPWord]; exact List.mem_cons_of_mem 4 hx)
  let v := exitCarry V.reverse 1
  have hv : v≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  let D := aligned V 0 1
  have hFourMod : (4+v)%10=4+v := Nat.mod_eq_of_lt (by omega)
  have h46Word : aligned P 1 1=(9+v)::D := by
    simp only [hPWord,aligned_cons,hFourMod,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,D,v,←Nat.add_assoc]
  have hD : bounded D := fun x hx => hImage46 x
    (by rw [h46Word]; exact List.mem_cons_of_mem (9+v) hx)
  let d := exitCarry D.reverse 1
  have hd : d≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hZLength : Z.length=P.length+1 := by
    have hh := congrArg List.length h46
    simpa only [padded_scan_length,aligned_length] using hh.symm
  have hZNe : Z≠[] := by
    intro hNil
    have hh := hZLength
    simp only [hNil,List.length_nil] at hh
    omega
  obtain ⟨z,K,hZWord⟩ : ∃ z K, Z=z::K := by
    cases Z with
    | nil => exact False.elim (hZNe rfl)
    | cons z K => exact ⟨z,K,rfl⟩
  have hK : bounded K := fun x hx => hZ x
    (by rw [hZWord]; exact List.mem_cons_of_mem z hx)
  let e := exitCarry K.reverse 1
  have he : e≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hZQuot : (z+e)/10=1 := by
    simpa only [hZWord,List.reverse_cons,exit_append,exitCarry] using hZReverse
  have h46Cell : z=(9+v)%10+6+(9+v+d)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h46
    simp only [h46Word,hZWord,padded_scan_cons,List.headD_cons,Nat.add_zero,
      List.reverse_cons,exit_append,exitCarry] at hh
    simpa only [Nat.add_assoc] using hh.symm
  obtain ⟨hv0,hzEq⟩ := phase46_four_positive_target v d z e hv hd he h46Cell hZQuot
  have hZForm : Z=(15+d)::K := hZWord.trans (congrArg (fun x : Nat => x::K) hzEq)
  have hAState : Terminal16State (A++[4,10]) 2 := by
    have hh : Terminal16State (10::(A++[4,10])) 8 := by
      simpa only [hSWord,List.cons_append] using hSState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (A++[4,10]) 8 10 hh (by decide) (by decide)
  have hVState : Terminal16State (V++[16,16]) 1 := by
    have hh : Terminal16State (4::(V++[16,16])) 3 := by
      simpa only [hPWord,List.cons_append] using hPState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (V++[16,16]) 3 4 hh (by decide) (by decide)
  have h44Tail : paddedScan G 0 0 (1+q) 8=V++[16] := by
    have hh := congrArg List.tail h44
    simp only [h44Word,hPWord,padded_scan_cons,List.cons_append,List.tail_cons,
      Nat.add_zero,Nat.reduceDiv] at hh
    change paddedScan G 0 0 ((1+q)%10) 8=V++[16] at hh
    have hm : (1+q)%10=1+q := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using hh
  have h46Tail : paddedScan D 0 1 ((9+d)%10) 4=K := by
    have hh := congrArg List.tail h46
    simpa only [h46Word,hZWord,padded_scan_cons,List.tail_cons,hv0,
      Nat.add_zero,Nat.reduceDiv] using hh
  have hDE : (d=0 ∧ e=1) ∨ (d=1 ∧ e=0) := by
    have hdCases : d=0 ∨ d=1 := by omega
    rcases hdCases with hd0|hd1
    · have heNe : e≠0 := by
        intro he0
        have hMap : paddedScan (aligned V 0 1) 0 1 9 4=K := by
          simpa only [hd0,Nat.add_zero,Nat.reduceMod] using h46Tail
        exact terminal_one_low_zero_pad_nine_impossible V K hVState hv0 hd0 he0 hMap
      exact Or.inl ⟨hd0,by omega⟩
    · have heNe : e≠1 := by
        intro he1
        have hKBound : bounded (K++[13]) := by
          intro x hx
          rcases List.mem_append.mp hx with hOld|hLast
          · exact hK x hOld
          · have hx13 : x=13 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hLast
            simpa only [hx13] using (by decide : (13 : Nat)≤18)
        have hExcess : Terminal16State ((6+10)::(K++[13])) 6 := by
          simpa only [hZForm,hd1,Nat.reduceAdd,List.cons_append] using hZState
        have hReverse : exitCarry (K++[13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using he1
        exact terminal16_excess_reverse_impossible (K++[13]) 6 hExcess hKBound hReverse
      exact Or.inr ⟨hd1,by omega⟩
  let F := aligned K 1 1
  let n := 10+2*d+e
  have hInitialArithmetic := phase48_fifteen_sixteen_arithmetic d e 0 hd he (by decide)
  have hZDiv : (15+d)/10=1 := hInitialArithmetic.1
  have hZCell : (15+d)%10+(15+d+e)%10=n := hInitialArithmetic.2.1
  have h48Word : aligned Z 0 1=n::F := by
    simp only [hZForm,aligned_cons,Nat.add_zero,hZDiv,hZCell,F,e]
  have hF : bounded F := fun x hx => hImage48 x
    (by rw [h48Word]; exact List.mem_cons_of_mem n hx)
  let u := exitCarry F.reverse 0
  have hu : u≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  obtain ⟨hDiv,hCell,hImageOne,hForwardOne,hNHead,hNPad,hNLower,hNUpper,hNSub⟩ :=
    phase48_fifteen_sixteen_arithmetic d e u hd he hu
  have hNForward : (n+1)/10=1 := hForwardOne
  have hNHeadSame : (n+1)%10+9=n := hNHead
  have hNPadSame : (n+u)%10=2*d+e+u := hNPad
  have hNSubSame : n-9=1+2*d+e := hNSub
  have h48One : exitCarry (aligned Z 0 1).reverse 0=1 := by
    simpa only [h48Word,List.reverse_cons,exit_append,exitCarry] using hImageOne
  have hHHead : (H++[4]).headD 0=n := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h48
    rw [h48One] at hh
    simpa only [h48Word,padded_scan_cons,List.headD_cons,Nat.reduceAdd,
      hNHeadSame] using hh.symm
  obtain ⟨W,hHWord⟩ : ∃ W, H=n::W := by
    cases H with
    | nil =>
      have hn : (4 : Nat)=n := hHHead
      have hLow : 9≤n := hNLower
      omega
    | cons x W =>
      have hx : x=n := by simpa only [List.cons_append,List.headD_cons] using hHHead
      exact ⟨W,congrArg (fun y : Nat => y::W) hx⟩
  have hW : bounded W := fun x hx => hH x
    (by rw [hHWord]; exact List.mem_cons_of_mem n hx)
  have h48Tail : paddedScan F 1 0 (2*d+e+u) 2=W++[4] := by
    have hh := congrArg List.tail h48
    simp only [h48Word,hHWord,padded_scan_cons,List.cons_append,List.tail_cons] at hh
    change paddedScan F ((n+1)/10) 0 ((n+u)%10) 2=W++[4] at hh
    simpa only [hNForward,hNPadSame] using hh
  have hWState : Terminal16State (W++[4,10]) (1+2*d+e) := by
    have hh : Terminal16State (n::(W++[4,10])) 9 := by
      simpa only [hHWord,List.cons_append] using hHState
    simpa only [hNSubSame] using
      terminal16_normal_step (W++[4,10]) 9 n hh hNLower hNUpper
  have hHeads : (Z=15::K ∧ H=11::W) ∨ (Z=16::K ∧ H=12::W) := by
    rcases hDE with h0|h1
    · exact Or.inl ⟨by simpa only [h0.1,Nat.add_zero] using hZForm,
        by simpa only [n,h0.1,h0.2,Nat.reduceMul,Nat.reduceAdd] using hHWord⟩
    · exact Or.inr ⟨by simpa only [h1.1,Nat.reduceAdd] using hZForm,
        by simpa only [n,h1.1,h1.2,Nat.reduceMul,Nat.reduceAdd] using hHWord⟩
  have hZeroState : d=0 → Terminal16State (K++[13]) 9 := by
    intro hd0
    have hh : Terminal16State (15::(K++[13])) 6 := by
      simpa only [hZForm,hd0,Nat.add_zero,List.cons_append] using hZState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (K++[13]) 6 15 hh (by decide) (by decide)
  have hOneState : d=1 → Terminal16State (16::(K++[13])) 6 := by
    intro hd1
    simpa only [hZForm,hd1,Nat.reduceAdd,List.cons_append] using hZState
  have hSTail : S.tail=A := by simp only [hSWord,List.tail_cons]
  have hPTail : P.tail=V := by simp only [hPWord,List.tail_cons]
  have hZTail : Z.tail=K := by simp only [hZWord,List.tail_cons]
  have hHTail : H.tail=W := by simp only [hHWord,List.tail_cons]
  have hDelta : tenNextImageBit P=d := by simp only [tenNextImageBit,hPTail,D,d]
  have hEpsilon : tenNextSourceBit Z=e := by simp only [tenNextSourceBit,hZTail,e]
  refine {
    source_ten := ?_
    source_tail_reverse := hSourceTail
    middle_four := ?_
    middle_tail_reverse := ?_
    target_word := ?_
    later_word := ?_
    image_bit := ?_
    source_bit := ?_
    source_tail_bound := ?_
    middle_tail_bound := ?_
    target_tail_bound := ?_
    later_tail_bound := ?_
    image44_tail_bound := ?_
    image46_tail_bound := ?_
    image48_tail_bound := ?_
    source_tail_state := ?_
    middle_tail_state := ?_
    phase44_tail := ?_
    phase46_tail := ?_
    phase48_tail := ?_
    later_tail_state := ?_
    correlated := ?_
    actual_heads := ?_
    zero_image_terminal := ?_
    one_image_terminal := ?_
    original_states := ⟨hSState,hPState,hZState,hHState⟩
    original_phase44 := h44
    original_phase46 := h46
    original_phase48 := h48 }
  · simpa only [hSTail] using hSWord
  · simpa only [hPTail] using hPWord
  · simpa only [hPTail] using hv0
  · simpa only [hDelta,hZTail] using hZForm
  · simpa only [hDelta,hEpsilon,hHTail] using hHWord
  · simpa only [hDelta] using hd
  · simpa only [hEpsilon] using he
  · simpa only [hSTail] using hA
  · simpa only [hPTail] using hV
  · simpa only [hZTail] using hK
  · simpa only [hHTail] using hW
  · simpa only [hSTail] using hG
  · simpa only [hPTail] using hD
  · simpa only [hZTail] using hF
  · simpa only [hSTail] using hAState
  · simpa only [hPTail] using hVState
  · simpa only [hSTail,hPTail] using h44Tail
  · simpa only [hPTail,hZTail,hDelta] using h46Tail
  · simpa only [hZTail,hHTail,hDelta,hEpsilon] using h48Tail
  · simpa only [hHTail,hDelta,hEpsilon] using hWState
  · simpa only [hDelta,hEpsilon] using hDE
  · simpa only [hZTail,hHTail] using hHeads
  · simpa only [hZTail,hDelta] using hZeroState
  · simpa only [hZTail,hDelta] using hOneState

#print axioms phase44_phase46_phase48_source_ten_next_heads
end B581DElevenSourceTenNextHeads
end UniformCapLeftTailDynamics
