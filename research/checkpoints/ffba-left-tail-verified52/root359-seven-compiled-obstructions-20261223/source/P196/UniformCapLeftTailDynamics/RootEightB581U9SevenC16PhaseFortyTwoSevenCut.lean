import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A complete phase40/42 contraction at the original C16 prefix.
The literal phase40 terminal10, phase42 terminal4 and terminal-state
[10,13] remain explicit. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenC16PhaseFortyTwoSevenCut

structure C16FortyTwoSevenData (H T R : List Nat) (a s : Nat) : Prop where
  phase40_cell_zero : a=0
  phase41_cell_three : s=3
  source_nine : H=9::H.tail
  target_ten : T=10::T.tail
  source_reverse : exitCarry H.reverse 1=1
  source_tail_reverse : exitCarry H.tail.reverse 1=1
  target_tail_reverse : exitCarry T.tail.reverse 1=0
  source_tail_bounded : bounded H.tail
  target_tail_bounded : bounded T.tail
  image_tail_bounded : bounded (aligned T.tail 1 1)
  target_state : Terminal16State (T++[10,13]) 0
  phase40_tail_map : paddedScan H.tail 0 1 0 4=T.tail++[10]
  phase42_tail_map :
    paddedScan (aligned T.tail 1 1) 0 0
      (exitCarry (aligned T.tail 1 1).reverse 0) 2=R++[4]
  original_state : Terminal16State ((4::s::T)++[10,13]) 1
  original_reverse : exitCarry (s::T).reverse 1=0
  original_phase40 :
    paddedScan H ((a+1)/10) 1
      ((a+exitCarry H.reverse 1)%10) 4=T++[10]
  original_phase42 :
    paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=
        (15::7::R)++[4]

private theorem first_image_rows (s q m u : Nat)
    (hq : q≤1) (hu : u≤1) (hm : m≤18) (hCell : m=2*s+q)
    (hHead : m%10+8+(m+u)/10=15) :
    (s=3 ∧ q=1 ∧ m=7) ∨ (s=8 ∧ q=0 ∧ m=16) := by
  have hRows : m=7 ∨ m=16 := by
    by_cases hd : m+u<10
    · have hq0 : (m+u)/10=0 := Nat.div_eq_of_lt hd
      have hm0 : m%10=m := Nat.mod_eq_of_lt (by omega)
      rw [hq0,hm0] at hHead
      exact Or.inl (by omega)
    · have hq1 : (m+u)/10=1 := by omega
      by_cases hm9 : m≤9
      · have hmEq : m=9 := by omega
        have huEq : u=1 := by omega
        simp only [hmEq,huEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hHead
        omega
      · have hm1 : m%10=m-10 := by omega
        rw [hq1,hm1] at hHead
        exact Or.inr (by omega)
  clear hHead hu hm
  omega

private theorem eight_image_source_cases (x z g b u : Nat)
    (hx : x≤18) (hz : z≤1) (hg : g≤18) (hb : b≤1) (hu : u≤1)
    (hSource : (x+z)/10=0) (hImage : g=x%10+(x+z)%10)
    (hReverse : u=(g+b)/10)
    (hHead : (g+1)%10+(16+u)%10=7) : x=0 ∨ x=4 := by
  have hLinear : g=2*x+z := by omega
  have hCases : u=0 ∨ u=1 := by omega
  rcases hCases with h0|h1
  · have hg0 : g=0 := by omega
    exact Or.inl (by omega)
  · have hg9 : g=9 := by omega
    exact Or.inr (by omega)

private theorem three_image_source_cases (x z g b u : Nat)
    (hx : x≤18) (hz : z≤1) (hg : g≤18) (hb : b≤1) (hu : u≤1)
    (hSource : (x+z)/10=1) (hImage : g=x%10+(x+z)%10)
    (hReverse : u=(g+b)/10)
    (hHead : g%10+(7+u)%10=7) :
    u=0 ∧ g=0 ∧ x=10 ∧ z=0 := by
  have hu0 : u=0 := by omega
  have hg0 : g=0 := by omega
  exact ⟨hu0,hg0,by omega,by omega⟩

private theorem phase40_eight_source (a h : Nat) (ha : a≤12) (hh : h≤1)
    (hHead : 8=(a+1)%10+2+(a+h)/10) : a=5 := by
  by_cases hl : a≤8
  · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hq : (a+h)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq] at hHead
    omega
  · by_cases he : a=9
    · have hb : h=0 ∨ h=1 := by omega
      rcases hb with hz|ho
      · simp only [he,hz,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
        omega
      · simp only [he,ho,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
        omega
    · have hm : (a+1)%10=a-9 := by omega
      have hq : (a+h)/10=1 := by omega
      rw [hm,hq] at hHead
      omega

private theorem phase40_three_sources (a h : Nat) (ha : a≤12) (hh : h≤1)
    (hHead : 3=(a+1)%10+2+(a+h)/10) :
    a=0 ∨ (a=9 ∧ h=1) := by
  by_cases hl : a≤8
  · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hq : (a+h)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq] at hHead
    exact Or.inl (by omega)
  · by_cases he : a=9
    · have hb : h=0 ∨ h=1 := by omega
      rcases hb with hz|ho
      · simp only [he,hz,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead
        omega
      · exact Or.inr ⟨he,ho⟩
    · have hm : (a+1)%10=a-9 := by omega
      have hq : (a+h)/10=1 := by omega
      rw [hm,hq] at hHead
      omega

private theorem phase40_zero_head_source (y h w : Nat)
    (hy : y≤18) (hh : h≤1) (hw : w≤1)
    (hHead : y%10+h=10) (hReverse : h=(y+w)/10) :
    h=1 ∧ y=9 ∧ w=1 := by
  have hm := Nat.mod_lt y (show 0<10 by decide)
  have hh1 : h=1 := by omega
  have hy9 : y=9 := by omega
  exact ⟨hh1,hy9,by omega⟩

theorem phase40_phase42_c16_fifteen_seven_cut
    (H T R : List Nat) (a s : Nat)
    (hH : bounded H) (hT : bounded T)
    (hImage : bounded (aligned (s::T) 0 1))
    (ha : a≤12)
    (hSourceReverse : exitCarry (s::T).reverse 1=0)
    (hState : Terminal16State ((4::s::T)++[10,13]) 1)
    (hFifth : s=(a+1)%10+2+(a+exitCarry H.reverse 1)/10)
    (h40 : paddedScan H ((a+1)/10) 1
      ((a+exitCarry H.reverse 1)%10) 4=T++[10])
    (h42 : paddedScan (aligned (s::T) 0 1) 0 0
      (8+exitCarry (aligned (s::T) 0 1).reverse 0) 2=
        (15::7::R)++[4]) :
    C16FortyTwoSevenData H T R a s := by
  let q := exitCarry T.reverse 1
  let h := exitCarry H.reverse 1
  have hq : q≤1 := exit_bound T.reverse 1 (by decide)
    (fun y hy => hT y (List.mem_reverse.mp hy))
  have hh : h≤1 := exit_bound H.reverse 1 (by decide)
    (fun y hy => hH y (List.mem_reverse.mp hy))
  have hSourceQuot : (s+q)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSourceReverse
  have hsLow : s≤9 := by omega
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
  have hmBound : m≤18 := hImage m
    (by rw [hImageWord]; exact List.mem_cons_self)
  have hG : bounded G := fun y hy => hImage y
    (by rw [hImageWord]; exact List.mem_cons_of_mem m hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hLength : T.length=R.length+1 := by
    have hl := congrArg List.length h42
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hl
    omega
  have hHL : H.length=T.length := by
    have hl := congrArg List.length h40
    simp only [padded_scan_length,List.length_append,
      List.length_cons,List.length_nil] at hl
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
  obtain ⟨y,B,hHw⟩ : ∃ y B, H=y::B := by
    cases H with
    | nil => exact False.elim (hHNe rfl)
    | cons y B => exact ⟨y,B,rfl⟩
  have hx : x≤18 := hT x (by rw [hTw]; exact List.mem_cons_self)
  have hy : y≤18 := hH y (by rw [hHw]; exact List.mem_cons_self)
  have hA : bounded A := fun v hv => hT v
    (by rw [hTw]; exact List.mem_cons_of_mem x hv)
  have hB : bounded B := fun v hv => hH v
    (by rw [hHw]; exact List.mem_cons_of_mem y hv)
  let z := exitCarry A.reverse 1
  let w := exitCarry B.reverse 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun v hv => hA v (List.mem_reverse.mp hv))
  have hw : w≤1 := exit_bound B.reverse 1 (by decide)
    (fun v hv => hB v (List.mem_reverse.mp hv))
  have hqEq : q=(x+z)/10 := by
    simp only [q,hTw,List.reverse_cons,exit_append,exitCarry,z]
  have hhEq : h=(y+w)/10 := by
    simp only [h,hHw,List.reverse_cons,exit_append,exitCarry,w]
  let g := x%10+(x+z)%10
  let F := aligned A (x/10) 1
  have hGWord : G=g::F := by
    simp only [G,hTw,aligned_cons,Nat.add_zero,g,F,z]
  have hg : g≤18 := hG g
    (by rw [hGWord]; exact List.mem_cons_self)
  have hF : bounded F := fun v hv => hG v
    (by rw [hGWord]; exact List.mem_cons_of_mem g hv)
  let b := exitCarry F.reverse 0
  have hb : b≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => hF v (List.mem_reverse.mp hv))
  have huEq : u=(g+b)/10 := by
    simp only [u,hGWord,List.reverse_cons,exit_append,exitCarry,b]
  have hHead15 : m%10+8+(m+u)/10=15 := by
    have ht := congrArg (fun W : List Nat => W.headD 0) h42
    simp only [hImageWord,padded_scan_cons,List.cons_append,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry] at ht
    change m%10+(8+(m+u)/10)=15 at ht
    simpa only [Nat.add_assoc] using ht
  have hAfter15 :
      paddedScan G (m/10) 0 ((m+u)%10) 2=(7::R)++[4] := by
    have ht := congrArg List.tail h42
    simpa only [hImageWord,padded_scan_cons,Nat.add_zero,
      List.cons_append,List.tail_cons] using ht
  have hHead7 : (g+m/10)%10+(m+u)%10=7 := by
    have ht := congrArg (fun W : List Nat => W.headD 0) hAfter15
    simpa only [hGWord,padded_scan_cons,List.cons_append,List.headD_cons] using ht
  have hState3 : Terminal16State ((s::T)++[10,13]) 3 := by
    have ht : Terminal16State (4::((s::T)++[10,13])) 1 := by
      simpa only [List.cons_append] using hState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step ((s::T)++[10,13]) 1 4 ht (by decide) (by decide)
  have hRows : (s=3 ∧ q=1 ∧ m=7) ∨ (s=8 ∧ q=0 ∧ m=16) :=
    first_image_rows s q m u hq hu hmBound rfl hHead15
  have hFifthEq : s=(a+1)%10+2+(a+h)/10 := hFifth
  have h40Eq : paddedScan H ((a+1)/10) 1 ((a+h)%10) 4=T++[10] := h40
  have hThree : s=3 ∧ q=1 ∧ m=7 := by
    rcases hRows with h3|h8
    · exact h3
    · obtain ⟨hs8,hq0,hm16⟩ := h8
      have hTState5 : Terminal16State (T++[10,13]) 5 := by
        have ht : Terminal16State (8::(T++[10,13])) 3 := by
          simpa only [hs8,List.cons_append] using hState3
        simpa only [Nat.reduceSub] using
          terminal16_normal_step (T++[10,13]) 3 8 ht (by decide) (by decide)
      have hLower : 5≤x+1 := by
        have ht := (terminal16_head_bounds (T++[10,13]) 5 hTState5).1
        simpa only [hTw,List.cons_append,List.headD_cons] using ht
      have hSource0 : (x+z)/10=0 := by
        simpa only [hq0] using hqEq.symm
      have hHead8 : (g+1)%10+(16+u)%10=7 := by
        simpa only [hm16,Nat.reduceDiv] using hHead7
      have hxCases := eight_image_source_cases x z g b u
        hx hz hg hb hu hSource0 rfl huEq hHead8
      rcases hxCases with hx0|hx4
      · have hFalse : 5≤1 := by
          simpa only [hx0,Nat.reduceAdd] using hLower
        exact False.elim ((by decide : ¬5≤1) hFalse)
      · have hFifth8 : 8=(a+1)%10+2+(a+h)/10 := by
          simpa only [hs8] using hFifthEq
        have ha5 : a=5 := phase40_eight_source a h ha hh hFifth8
        have hmod : (5+h)%10=5+h :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hh 5) (by decide))
        have h40Low : paddedScan H 0 1 (5+h) 4=T++[10] := by
          simpa only [ha5,Nat.reduceAdd,Nat.reduceDiv,hmod] using h40Eq
        have hLower40 := (scan4_head_bounds H 0 1 (5+h) (by decide)).1
        rw [h40Low] at hLower40
        simp only [hTw,hx4,List.cons_append,List.headD_cons] at hLower40
        have hFalse : 5≤4 := Nat.le_trans (Nat.le_add_right 5 h) hLower40
        exact False.elim ((by decide : ¬5≤4) hFalse)
  obtain ⟨hs3,hq1,hm7⟩ := hThree
  have hSource1 : (x+z)/10=1 := by
    simpa only [hq1] using hqEq.symm
  have hHead3 : g%10+(7+u)%10=7 := by
    simpa only [hm7,Nat.reduceDiv,Nat.add_zero] using hHead7
  obtain ⟨hu0,hg0,hx10,hz0⟩ :=
    three_image_source_cases x z g b u hx hz hg hb hu hSource1 rfl huEq hHead3
  have hFifth3 : 3=(a+1)%10+2+(a+h)/10 := by
    simpa only [hs3] using hFifthEq
  have haCases : a=0 ∨ (a=9 ∧ h=1) :=
    phase40_three_sources a h ha hh hFifth3
  have ha0 : a=0 := by
    rcases haCases with ha0|h9
    · exact ha0
    · obtain ⟨ha9,hh1⟩ := h9
      have h40High : paddedScan H 1 1 0 4=T++[10] := by
        simpa only [ha9,hh1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h40Eq
      have hUpper40 := (scan4_head_bounds H 1 1 0 (by decide)).2
      rw [h40High] at hUpper40
      simp only [hTw,hx10,List.cons_append,List.headD_cons] at hUpper40
      exact False.elim ((by decide : ¬10≤9) hUpper40)
  have hHead40 : y%10+h=10 := by
    have ht := congrArg (fun W : List Nat => W.headD 0) h40Eq
    have hMod : h%10=h :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hh (by decide))
    simpa only [ha0,hHw,hTw,padded_scan_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hMod,List.cons_append,
      List.headD_cons,hx10] using ht
  obtain ⟨hh1,hy9,hw1⟩ :=
    phase40_zero_head_source y h w hy hh hw hHead40 hhEq
  have hTState0 : Terminal16State (T++[10,13]) 0 := by
    have ht : Terminal16State (3::(T++[10,13])) 3 := by
      simpa only [hs3,List.cons_append] using hState3
    simpa only [Nat.sub_self] using
      terminal16_normal_step (T++[10,13]) 3 3 ht (by decide) (by decide)
  have h40Tail : paddedScan B 0 1 0 4=A++[10] := by
    have ht := congrArg List.tail h40Eq
    simp only [hHw,hTw,padded_scan_cons,List.cons_append,List.tail_cons] at ht
    have hBReverse : exitCarry B.reverse 1=1 := hw1
    simpa only [ha0,hy9,hBReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using ht
  have hFWord : F=aligned A 1 1 := by
    simp only [F,hx10,Nat.reduceDiv]
  have h42Tail : paddedScan (aligned A 1 1) 0 0
      (exitCarry (aligned A 1 1).reverse 0) 2=R++[4] := by
    have ht := congrArg List.tail hAfter15
    simp only [hGWord,padded_scan_cons,List.cons_append,List.tail_cons] at ht
    have hbMod : b%10=b :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide))
    have hFReverse : exitCarry F.reverse 0=b := rfl
    have ht0 : paddedScan F 0 0 b 2=R++[4] := by
      simpa only [hg0,hm7,Nat.reduceDiv,Nat.zero_add,hFReverse,hbMod] using ht
    have hSameB : b=exitCarry (aligned A 1 1).reverse 0 := by
      change exitCarry F.reverse 0=exitCarry (aligned A 1 1).reverse 0
      rw [hFWord]
    simpa only [hFWord,hSameB] using ht0
  have hHTail : H.tail=B := by simp only [hHw,List.tail_cons]
  have hTTail : T.tail=A := by simp only [hTw,List.tail_cons]
  refine {
    phase40_cell_zero := ha0
    phase41_cell_three := hs3
    source_nine := ?_
    target_ten := ?_
    source_reverse := hh1
    source_tail_reverse := ?_
    target_tail_reverse := ?_
    source_tail_bounded := ?_
    target_tail_bounded := ?_
    image_tail_bounded := ?_
    target_state := hTState0
    phase40_tail_map := ?_
    phase42_tail_map := ?_
    original_state := hState
    original_reverse := hSourceReverse
    original_phase40 := h40
    original_phase42 := h42 }
  · simpa only [hHTail,hy9] using hHw
  · simpa only [hTTail,hx10] using hTw
  · simpa only [hHTail] using hw1
  · simpa only [hTTail] using hz0
  · simpa only [hHTail] using hB
  · simpa only [hTTail] using hA
  · simpa only [hTTail,hFWord] using hF
  · simpa only [hHTail,hTTail] using h40Tail
  · simpa only [hTTail] using h42Tail

#print axioms phase40_phase42_c16_fifteen_seven_cut
end B581U9SevenC16PhaseFortyTwoSevenCut
end UniformCapLeftTailDynamics
