import P196.UniformCapLeftTailDynamics.RootEightReflectedFortyNineFourPredecessor

/-! SAME full44/46/48 exclusion for reflected Q43 head8, reflected phase45
head12 and reflected Q49 second2. The complete original carrier remains
an input. All following source and aligned-image carries belong to those
same words; the literal [13], [8,13] and terminal8/6/1 borders are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyOneFortyFiveComplete PaddedScanReflection
open ReflectedFortyNineFourPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ReflectedFortyThreeEightFortyNineTwoExclusion

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem exit_mono (W : List Nat) (c d : Nat) (h : c≤d) :
    exitCarry W c≤exitCarry W d := by
  induction W generalizing c d with
  | nil => exact h
  | cons x W ih =>
    change exitCarry W ((x+c)/10)≤exitCarry W ((x+d)/10)
    exact ih _ _ (by omega)

private theorem reverse_zero_one (W : List Nat) (hW : bounded W)
    (hZero : exitCarry W.reverse 0=1) : exitCarry W.reverse 1=1 := by
  have hm := exit_mono W.reverse 0 1 (by decide)
  have hb := reverse_bit W 1 hW (by decide)
  omega

private theorem append_thirteen_bounded (W : List Nat) (hW : bounded W) :
    bounded (W++[13]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hW x hx
  · have he : x=13 := List.mem_singleton.mp hx
    subst x
    decide

private theorem head_word (W : List Nat) (n : Nat)
    (hW : W≠[]) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem twelve_tail_scalar (x s q y : Nat)
    (hx0 : 3≤x) (hx9 : x≤9) (hs : s≤1) (hq : q≤1)
    (hPort : (x+s)/10=0) (hy : y=10 ∨ y=15)
    (hHead : ((x+1)%10+(x+s)%10)%10+5+
      ((x+1)%10+(x+s)%10+q)/10=y) :
    (x=4 ∧ s=0) ∨ (x=6 ∧ s=1) ∨ (x=9 ∧ s=0) := by
  have hxs : x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    rcases hy with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;> omega

private theorem twelve_tail_rows
    (R Y M : List Nat)
    (hR : bounded R) (hI : bounded (aligned R 1 0))
    (hRReverse : exitCarry R.reverse 0=0)
    (hState : Terminal16State (R++[8,13]) 4)
    (hMap : paddedScan (aligned R 1 0) 0 1
      (5+exitCarry (aligned R 1 0).reverse 1) 6=Y)
    (hY : bounded Y) (hYI : bounded (aligned Y 1 1))
    (hYReverse : exitCarry Y.reverse 1=1)
    (hYMap : paddedScan (aligned Y 1 1) 0 1
      (2+exitCarry (aligned Y 1 1).reverse 1) 1=4::2::M) :
    R≠[] ∧
      ((R.headD 0=4 ∧ exitCarry R.tail.reverse 0=0) ∨
       (R.headD 0=6 ∧ exitCarry R.tail.reverse 0=1) ∨
       (R.headD 0=9 ∧ exitCarry R.tail.reverse 0=0)) ∧
      ((Y.headD 0=10 ∧ exitCarry Y.tail.reverse 1=1) ∨
       (Y.headD 0=15 ∧ exitCarry Y.tail.reverse 1=0)) := by
  have hYP : AlignedPaddedState Y (4::2::M) 1 1 1 2 1 1 :=
    { source_bounded := hY
      image_bounded := hYI
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hYReverse
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry (aligned Y 1 1).reverse 1,by decide,by omega,hYMap⟩ }
  obtain ⟨y,Z,t,k,hYWord,hy,ht,hk,hEq,hRest⟩ :=
    aligned_padded_normal_step Y (2::M) 1 1 1 2 1 1 2 hYP
      (by intro hn; cases hn) (by decide) (by decide)
  have hYRows : y=10 ∨ y=15 := by omega
  have hYCorrelated : (y=10 ∧ t=1) ∨ (y=15 ∧ t=0) := by omega
  have hYData : (Y.headD 0=10 ∧ exitCarry Y.tail.reverse 1=1) ∨
      (Y.headD 0=15 ∧ exitCarry Y.tail.reverse 1=0) := by
    simpa only [hYWord,List.headD_cons,List.tail_cons,hRest.source_reverse] using hYCorrelated
  cases R with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hYWord] at hh
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
      paddedScan,List.reverse_nil,exitCarry,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons] at hh
    omega
  | cons x S =>
    have hS : bounded S := fun a ha => hR a (List.mem_cons_of_mem x ha)
    have hs := reverse_bit S 0 hS (by decide)
    have hPort : (x+exitCarry S.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hRReverse
    have hx0 : 3≤x := by
      have hh := (terminal16_head_bounds ((x::S)++[8,13]) 4 hState).1
      simp only [List.cons_append,List.headD_cons] at hh
      omega
    have hx9 : x≤9 := by omega
    let g := (x+1)%10+(x+exitCarry S.reverse 0)%10
    let G := aligned S ((x+1)/10) 0
    have hImage : aligned (x::S) 1 0=g::G := aligned_cons x S 1 0
    have hG : bounded G := fun a ha =>
      hI a (by rw [hImage]; exact List.mem_cons_of_mem g ha)
    have hq := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::S) 1 0).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hHead : g%10+5+(g+exitCarry G.reverse 1)/10=y := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons,hYWord] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hr := twelve_tail_scalar x (exitCarry S.reverse 0)
      (exitCarry G.reverse 1) y hx0 hx9 hs hq hPort hYRows hHead
    exact ⟨by intro hn; cases hn,
      by simpa only [List.headD_cons,List.tail_cons] using hr,hYData⟩

private theorem phase44_reflected_twelve
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::R) X Y) :
    bounded (Q 43).reverse ∧ bounded (aligned (Q 43).reverse 0 0) ∧
      exitCarry ((Q 43).reverse).reverse 0=0 ∧
      Terminal16State ((Q 43).reverse++[13]) 2 ∧
      paddedScan (aligned (Q 43).reverse 0 0) 0 1
        (8+exitCarry (aligned (Q 43).reverse 0 0).reverse 1) 4=
          16::((12::R)++[8]) := by
  obtain ⟨hOld,U,hB42,hB43,hB44,hB45,h41f,h42Word,hM42,
    h43f,h43r,h44Word,hM44,h45Map,h45Word,hU,hUne,hUr,h45r,h46Word⟩ := h.complete41_45
  let B := (Q 43).reverse
  have hB : bounded B := fun x hx => hB43 x (List.mem_reverse.mp hx)
  have hBr : exitCarry B.reverse 0=0 := by
    simpa only [B,List.reverse_reverse] using h43f
  have hImage44 : (Q 44).reverse=aligned B 0 0 := by
    simpa only [h44Word,B] using aligned_reverse_exact (Q 43) 0 0
  have hI : bounded (aligned B 0 0) := by
    intro x hx
    apply hB44 x
    exact List.mem_reverse.mp (by rw [hImage44]; exact hx)
  have hQ44Forward : exitCarry (Q 44) 1=exitCarry (aligned B 0 0).reverse 1 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 1) hImage44
    simpa only [List.reverse_reverse] using hh
  have hUReverse : 12::R=U.reverse := by
    simpa only [h45Word,List.tail_cons] using h.canonical45
  have hQ45Reverse : (Q 45).reverse=(12::R)++[8] := by
    simp only [h45Word,List.reverse_cons,←hUReverse]
  have hMap44 : paddedScan (Q 44) 1 0
      (4+exitCarry (Q 44).reverse 0) 8=Q 45++[16] := hM44
  have hFull : paddedScan (aligned B 0 0) 0 1
      (8+exitCarry (aligned B 0 0).reverse 1) 4=16::((12::R)++[8]) := by
    have hh := congrArg List.reverse hMap44
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [hImage44,hQ44Forward,hQ45Reverse,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] using hh
  have hMap42 : paddedScan (Q 42) 0 0
      (5+exitCarry (Q 42).reverse 0) 2=Q 43++[4] := hM42
  have hRefState := padded_scan_reflected_terminal_state
    (Q 42) (Q 43++[4]) 0 0 5 2 hB42
      (by decide) (by decide) (by decide) hMap42
  have hStateFour : Terminal16State (4::(B++[13])) 2 := by
    simpa only [B,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.append_assoc,Nat.reduceAdd] using hRefState
  have hStateB : Terminal16State (B++[13]) 2 :=
    terminal16_normal_step (B++[13]) 2 4 hStateFour (by decide) (by decide)
  exact ⟨hB,hI,hBr,hStateB,hFull⟩

private theorem phase44_eight_twelve
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::R) X Y)
    (hEight : ((Q 43).reverse).headD 0=8) :
    ∃ P, bounded P ∧ bounded (aligned P 1 0) ∧
      exitCarry P.reverse 0=0 ∧ Terminal16State (P++[13]) 6 ∧
      (Q 43).reverse=8::12::P ∧
      paddedScan (aligned P 1 0) 0 1
        (4+exitCarry (aligned P 1 0).reverse 1) 4=R++[8] := by
  let B := (Q 43).reverse
  obtain ⟨hB,hI,hBr,hStateB,hFull⟩ :=
    phase44_reflected_twelve Q M R X Y h
  have hBne : B≠[] := by
    intro hn
    have hh : B.headD 0=8 := hEight
    simp only [hn,List.headD_nil] at hh
    omega
  let P0 := B.tail
  have hBWord : B=8::P0 := head_word B 8 hBne hEight
  have hP0 : bounded P0 := fun x hx =>
    hB x (by rw [hBWord]; exact List.mem_cons_of_mem 8 hx)
  have hs := reverse_bit P0 0 hP0 (by decide)
  have hm : (8+exitCarry P0.reverse 0)%10=8+exitCarry P0.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hImage : aligned B 0 0=(16+exitCarry P0.reverse 0)::aligned P0 0 0 := by
    rw [hBWord,aligned_cons]
    simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hm]
    have he : 8+(8+exitCarry P0.reverse 0)=16+exitCarry P0.reverse 0 := by omega
    simpa only [he]
  have hI0 : bounded (aligned P0 0 0) := fun x hx =>
    hI x (by rw [hImage]; exact List.mem_cons_of_mem (16+exitCarry P0.reverse 0) hx)
  have hq := reverse_bit (aligned P0 0 0) 1 hI0 (by decide)
  have hWholeOne : exitCarry (aligned B 0 0).reverse 1=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (16+exitCarry P0.reverse 0+exitCarry (aligned P0 0 0).reverse 1)/10=1
    omega
  have hP0Reverse : exitCarry P0.reverse 0=1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hFull
    rw [hWholeOne,hImage,padded_scan_cons] at hh
    have hmod : (16+exitCarry P0.reverse 0)%10=6+exitCarry P0.reverse 0 := by omega
    simp only [Nat.add_zero,Nat.reduceAdd,hmod,List.headD_cons] at hh
    omega
  have hStateP0 : Terminal16State (P0++[13]) 6 := by
    have hh : Terminal16State (8::(P0++[13])) 2 := by
      have hh := hStateB
      rw [hBWord,List.cons_append] at hh
      exact hh
    exact terminal16_normal_step (P0++[13]) 2 8 hh (by decide) (by decide)
  have hMapP0 : paddedScan (aligned P0 0 0) 1 1
      (7+exitCarry (aligned P0 0 0).reverse 1) 4=(12::R)++[8] := by
    have hh := hFull
    rw [hWholeOne,hImage,hP0Reverse,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hmod : (17+exitCarry (aligned P0 0 0).reverse 1)%10=
        7+exitCarry (aligned P0 0 0).reverse 1 := by omega
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hmod] using ht
  have hNormal : AlignedPaddedState P0 (12::(R++[8])) 0 0 1 8 4 1 :=
    { source_bounded := hP0
      image_bounded := hI0
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hP0Reverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry (aligned P0 0 0).reverse 1,by decide,by omega,
        by simpa only [List.cons_append] using hMapP0⟩ }
  obtain ⟨p,P,s,k,hPWord,hp,hs,hk,hEq,hRest⟩ :=
    aligned_padded_normal_step P0 (R++[8]) 0 0 1 8 4 1 4 hNormal
      (by
        intro hn
        have hl := congrArg List.length hn
        simp only [List.length_append,List.length_cons,List.length_nil] at hl
        omega) (by decide) (by decide)
  have hPP : bounded P := fun x hx => hP0 x (by rw [hPWord]; exact List.mem_cons_of_mem p hx)
  have hp16 : p≤16 := by
    have hh := (terminal16_head_bounds (P0++[13]) 6 hStateP0).2
    simpa only [hPWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hRows : (p=12 ∧ s=0) ∨ (p=16 ∧ s=1) := by omega
  rcases hRows with ⟨hp12,hs0⟩|⟨hp16,hs1⟩
  · subst p
    have hPReverse : exitCarry P.reverse 0=0 := by
      simpa only [hs0] using hRest.source_reverse
    have hStateP : Terminal16State (P++[13]) 6 :=
      terminal16_normal_step (P++[13]) 6 12
        (by simpa only [hPWord,List.cons_append] using hStateP0) (by decide) (by decide)
    have hPImage : aligned P0 0 0=4::aligned P 1 0 := by
      simp only [hPWord,aligned_cons,hPReverse,Nat.add_zero,
        Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
    have hIP : bounded (aligned P 1 0) := fun x hx =>
      hI0 x (by rw [hPImage]; exact List.mem_cons_of_mem 4 hx)
    have hqP := reverse_bit (aligned P 1 0) 1 hIP (by decide)
    have hPWhole : exitCarry (aligned P0 0 0).reverse 1=0 := by
      rw [hPImage,List.reverse_cons,exit_append] <;> simp only [exitCarry] <;> omega
    have hTail : paddedScan (aligned P 1 0) 0 1
        (4+exitCarry (aligned P 1 0).reverse 1) 4=R++[8] := by
      have hh := hMapP0
      rw [hPWhole,hPImage,padded_scan_cons,List.cons_append] at hh
      have ht := (List.cons.inj hh).2
      have hm : (4+exitCarry (aligned P 1 0).reverse 1)%10=
          4+exitCarry (aligned P 1 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
    refine ⟨P,hPP,hIP,hPReverse,hStateP,?_,hTail⟩
    exact hBWord.trans (congrArg (fun W : List Nat => 8::W) hPWord)
  · subst p
    have hPReverse : exitCarry P.reverse 0=1 := by
      simpa only [hs1] using hRest.source_reverse
    have hPReverseOne := reverse_zero_one P hPP hPReverse
    have hSuffix : exitCarry (P++[13]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPReverseOne
    exact False.elim (terminal16_excess_reverse_impossible (P++[13]) 6
      (by simpa only [hPWord,List.cons_append,Nat.reduceAdd] using hStateP0)
      (append_thirteen_bounded P hPP) hSuffix)

private theorem phase44_following_scalar (p s q x : Nat)
    (hp5 : 5≤p) (hp9 : p≤9) (hs : s≤1) (hq : q≤1)
    (hPort : (p+s)/10=0)
    (hx : x=4 ∨ x=6 ∨ x=9)
    (hHead : ((p+1)%10+(p+s)%10)%10+4+
      ((p+1)%10+(p+s)%10+q)/10=x) :
    (p=5 ∧ s=0 ∧ x=6) ∨ (p=6 ∧ s=1 ∧ x=9) := by
  have hps : p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hps with rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    rcases hx with rfl|rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hHead ⊢ <;> omega

private theorem state_zero_positive_head_bound
    (T S : List Nat) (hT : bounded T)
    (hI : bounded (aligned T 0 0))
    (hReverse : exitCarry T.reverse 0=1)
    (hState : Terminal16State (T++[13]) 0)
    (hMap : paddedScan (aligned T 0 0) 1 1
      (4+exitCarry (aligned T 0 0).reverse 1) 4=S++[8]) :
    S≠[] ∧ 4≤S.headD 0 ∧ S.headD 0≤5 := by
  have hTne : T≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hReverse
    omega
  have hSne : S≠[] := by
    intro hn
    have hl := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,hn] at hl
    have ht : T=[] := List.length_eq_zero.mp (by omega)
    exact hTne ht
  obtain ⟨s,S0,hSWord⟩ : ∃ s S0, S=s::S0 := by
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons s S0 => exact ⟨s,S0,rfl⟩
  cases T with
  | nil => exact False.elim (hTne rfl)
  | cons x U =>
    have hU : bounded U := fun y hy => hT y (List.mem_cons_of_mem x hy)
    have hr := reverse_bit U 0 hU (by decide)
    have hx10 : x≤10 := by
      have hh := (terminal16_head_bounds ((x::U)++[13]) 0 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using hh
    have hPort : (x+exitCarry U.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    have hx : x=9 ∨ x=10 := by omega
    have hExcess : x=10 → exitCarry U.reverse 0=0 := by
      intro hx10
      by_cases hz : exitCarry U.reverse 0=0
      · exact hz
      · have ho : exitCarry U.reverse 0=1 := by omega
        have hUOne := reverse_zero_one U hU ho
        have hSuffix : exitCarry (U++[13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUOne
        exact False.elim (terminal16_excess_reverse_impossible (U++[13]) 0
          (by simpa only [hx10,List.cons_append,Nat.zero_add] using hState)
          (append_thirteen_bounded U hU) hSuffix)
    let g := x%10+(x+exitCarry U.reverse 0)%10
    let G := aligned U (x/10) 0
    have hImage : aligned (x::U) 0 0=g::G := by
      simpa only [Nat.add_zero] using aligned_cons x U 0 0
    have hG : bounded G := fun y hy =>
      hI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::U) 0 0).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hHead : (g+1)%10+4+(g+exitCarry G.reverse 1)/10=s := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons,hSWord,List.cons_append] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    have hBounds : 4≤s ∧ s≤5 := by
      rcases hx with hx9|hx10
      · have hu : exitCarry U.reverse 0=1 := by omega
        have hqCases : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
        rcases hqCases with hq0|hq1
        · have hh : (4:Nat)=s := by
            simpa only [g,hx9,hu,hq0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hHead
          omega
        · have hh : (5:Nat)=s := by
            simpa only [g,hx9,hu,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hHead
          omega
      · have hu := hExcess hx10
        have hg : g=0 := by simp only [g,hx10,hu,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
        have hDiv : (g+exitCarry G.reverse 1)/10=0 := by omega
        have hh : (5:Nat)=s := by
          simpa only [hg,hDiv,Nat.reduceAdd,Nat.reduceMod] using hHead
        omega
    exact ⟨hSne,by simpa only [hSWord,List.headD_cons] using hBounds⟩

private theorem positive_eleven_scan_upper
    (S Z : List Nat) (hS : bounded S)
    (hI : bounded (aligned S 0 0))
    (hHead : S.headD 0≤11) (hReverse : exitCarry S.reverse 0=1)
    (hMap : paddedScan (aligned S 0 0) 1 1
      (4+exitCarry (aligned S 0 0).reverse 1) 6=Z) :
    Z.headD 0≤8 := by
  cases S with
  | nil =>
    change (0:Nat)=1 at hReverse
    omega
  | cons x U =>
    have hU : bounded U := fun y hy => hS y (List.mem_cons_of_mem x hy)
    have hr := reverse_bit U 0 hU (by decide)
    have hx11 : x≤11 := by simpa only [List.headD_cons] using hHead
    have hPort : (x+exitCarry U.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
    let g := x%10+(x+exitCarry U.reverse 0)%10
    let G := aligned U (x/10) 0
    have hImage : aligned (x::U) 0 0=g::G := by
      simpa only [Nat.add_zero] using aligned_cons x U 0 0
    have hG : bounded G := fun y hy =>
      hI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 1 hG (by decide)
    have hWhole : exitCarry (aligned (x::U) 0 0).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hOut : (g+1)%10+4+(g+exitCarry G.reverse 1)/10=Z.headD 0 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      rw [hWhole,hImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    have hx : x=9 ∨ x=10 ∨ x=11 := by omega
    have hrCases : exitCarry U.reverse 0=0 ∨ exitCarry U.reverse 0=1 := by omega
    have hqCases : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    rcases hx with hx|hx|hx <;> rcases hrCases with hr'|hr' <;>
      rcases hqCases with hq'|hq' <;>
      simp only [g,hx,hr',hq',Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hPort hOut <;> omega

private theorem small_source_two_scalar (x s t q : Nat)
    (hx : x=4 ∨ x=5) (hs : s≤1) (ht : t≤1) (hq : q≤1)
    (hHead :
      (((((x+1)%10+(x+s)%10)%10+1)%10+
        (((x+1)%10+(x+s)%10)%10+t)%10)+1)%10+1+
      ((((x+1)%10+(x+s)%10)%10+1)%10+
        (((x+1)%10+(x+s)%10)%10+t)%10+q)/10=2) :
    x=4 ∧ s=0 := by
  have hss : s=0 ∨ s=1 := by omega
  have htt : t=0 ∨ t=1 := by omega
  have hqq : q=0 ∨ q=1 := by omega
  rcases hx with rfl|rfl <;> rcases hss with rfl|rfl <;>
    rcases htt with rfl|rfl <;> rcases hqq with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead ⊢ <;> omega

private theorem state_five_small_source_two_impossible
    (S Z M : List Nat) (hS : bounded S)
    (hI : bounded (aligned S 1 0))
    (hSBounds : 4≤S.headD 0 ∧ S.headD 0≤5)
    (hState : Terminal16State (S++[8,13]) 5)
    (hMap : paddedScan (aligned S 1 0) 0 1 0 6=Z)
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 1))
    (hZMap : paddedScan (aligned Z 1 1) 1 1
      (1+exitCarry (aligned Z 1 1).reverse 1) 1=2::M) : False := by
  have hSne : S≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hSBounds
    omega
  cases S with
  | nil => exact False.elim (hSne rfl)
  | cons x U =>
    have hU : bounded U := fun y hy => hS y (List.mem_cons_of_mem x hy)
    have hs := reverse_bit U 0 hU (by decide)
    have hx : x=4 ∨ x=5 := by
      simp only [List.headD_cons] at hSBounds
      omega
    let g := (x+1)%10+(x+exitCarry U.reverse 0)%10
    let G := aligned U ((x+1)/10) 0
    have hImage : aligned (x::U) 1 0=g::G := aligned_cons x U 1 0
    let V := paddedScan G (g/10) 1 ((g+exitCarry G.reverse 1)%10) 6
    have hZWord : Z=(g%10)::V := by
      have hh := hMap
      rw [hImage,padded_scan_cons] at hh
      simpa only [Nat.add_zero,V] using hh.symm
    have hV : bounded V := fun y hy =>
      hZ y (by rw [hZWord]; exact List.mem_cons_of_mem (g%10) hy)
    have ht := reverse_bit V 1 hV (by decide)
    let z := g%10
    let j := (z+1)%10+(z+exitCarry V.reverse 1)%10
    let J := aligned V ((z+1)/10) 1
    have hZImage : aligned Z 1 1=j::J := by
      rw [hZWord]
      exact aligned_cons z V 1 1
    have hJ : bounded J := fun y hy =>
      hZI y (by rw [hZImage]; exact List.mem_cons_of_mem j hy)
    have hq := reverse_bit J 1 hJ (by decide)
    have hWhole : exitCarry (aligned Z 1 1).reverse 1=
        (j+exitCarry J.reverse 1)/10 := by
      rw [hZImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hHead : (j+1)%10+1+(j+exitCarry J.reverse 1)/10=2 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hZMap
      rw [hWhole,hZImage,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    obtain ⟨hx4,hs0⟩ := small_source_two_scalar x (exitCarry U.reverse 0)
      (exitCarry V.reverse 1) (exitCarry J.reverse 1) hx hs ht hq hHead
    have hSuffix : exitCarry (U++[8,13]).reverse 1=0 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hs0
    exact terminal16_deficit_reverse_zero_impossible (U++[8,13]) 5
      (by decide) (by simpa only [hx4,List.cons_append,Nat.reduceSub] using hState) hSuffix

private theorem nonempty_append_head (W L : List Nat) (hn : W≠[]) :
    (W++L).headD 0=W.headD 0 := by
  cases W with
  | nil => exact False.elim (hn rfl)
  | cons x X => rfl

theorem reflected43_eight_reflected45_twelve_reflected49_two_impossible
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::R) X Y)
    (hEight : ((Q 43).reverse).headD 0=8) : False := by
  have hR : bounded R := fun x hx => h.bounded45 x (List.mem_cons_of_mem 12 hx)
  have hRI : bounded (aligned R 1 0) := by
    simpa only [List.tail_cons] using h.bounded46_tail_image
  have hEarlier :
      exitCarry R.reverse 0=0 ∧ Terminal16State (R++[8,13]) 4 ∧
      paddedScan (aligned R 1 0) 0 1
        (5+exitCarry (aligned R 1 0).reverse 1) 6=Y := by
    rcases h.predecessor_rows with hTwelve|hSixteen
    · simpa only [List.tail_cons] using hTwelve.2
    · have hh : (12:Nat)=16 :=
        congrArg (fun W : List Nat => W.headD 0) hSixteen.1
      exact False.elim ((by decide : ¬((12:Nat)=16)) hh)
  obtain ⟨hRReverse,hRState,hMapR⟩ := hEarlier
  obtain ⟨hRne,hRRows,hYRows⟩ := twelve_tail_rows R Y M
    hR hRI hRReverse hRState hMapR h.bounded47_tail h.bounded48_tail_image
    h.reverse47_tail_one h.residual48
  obtain ⟨P,hP,hPI,hPReverse,hPState,h43Word,hMapP⟩ :=
    phase44_eight_twelve Q M R X Y h hEight
  have hLength : P.length=R.length := by
    have hh := congrArg List.length hMapP
    simp only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  have hPne : P≠[] := by
    intro hn
    have hz : R.length=0 := by
      simpa only [hn,List.length_nil] using hLength.symm
    exact hRne (List.length_eq_zero.mp hz)
  obtain ⟨p,T,hPWord⟩ := List.exists_cons_of_ne_nil hPne
  obtain ⟨x,S,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hT : bounded T := fun y hy =>
    hP y (by rw [hPWord]; exact List.mem_cons_of_mem p hy)
  have hS : bounded S := fun y hy =>
    hR y (by rw [hRWord]; exact List.mem_cons_of_mem x hy)
  have ht := reverse_bit T 0 hT (by decide)
  have hs := reverse_bit S 0 hS (by decide)
  have hPPort : (p+exitCarry T.reverse 0)/10=0 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry] using hPReverse
  have hp5 : 5≤p := by
    have hh := (terminal16_head_bounds (P++[13]) 6 hPState).1
    simp only [hPWord,List.cons_append,List.headD_cons] at hh
    omega
  have hp9 : p≤9 := by omega
  have hRData :
      (x=4 ∧ exitCarry S.reverse 0=0) ∨
      (x=6 ∧ exitCarry S.reverse 0=1) ∨
      (x=9 ∧ exitCarry S.reverse 0=0) := by
    simpa only [hRWord,List.headD_cons,List.tail_cons] using hRRows
  have hx : x=4 ∨ x=6 ∨ x=9 := by
    rcases hRData with h4|h6|h9
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h6.1)
    · exact Or.inr (Or.inr h9.1)
  let g := (p+1)%10+(p+exitCarry T.reverse 0)%10
  let G := aligned T ((p+1)/10) 0
  have hImage : aligned P 1 0=g::G := by
    rw [hPWord]
    exact aligned_cons p T 1 0
  have hG : bounded G := fun y hy =>
    hPI y (by rw [hImage]; exact List.mem_cons_of_mem g hy)
  have hq := reverse_bit G 1 hG (by decide)
  have hWhole : exitCarry (aligned P 1 0).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hHead : g%10+4+(g+exitCarry G.reverse 1)/10=x := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMapP
    rw [hWhole,hImage,padded_scan_cons,hRWord,List.cons_append] at hh
    simpa only [Nat.add_zero,Nat.add_assoc,List.headD_cons] using hh
  have hRows := phase44_following_scalar p (exitCarry T.reverse 0)
    (exitCarry G.reverse 1) x hp5 hp9 ht hq hPPort hx hHead
  rcases hRows with ⟨hpFive,hTZero,hRSix⟩|⟨hpSix,hTOne,hRNine⟩
  · have hPImage : aligned P 1 0=11::aligned T 0 0 := by
      rw [hPWord,aligned_cons,hpFive,hTZero] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hTI : bounded (aligned T 0 0) := fun y hy =>
      hPI y (by rw [hPImage]; exact List.mem_cons_of_mem 11 hy)
    have hTq := reverse_bit (aligned T 0 0) 1 hTI (by decide)
    have hPWhole : exitCarry (aligned P 1 0).reverse 1=1 := by
      rw [hPImage,List.reverse_cons,exit_append]
      change (11+exitCarry (aligned T 0 0).reverse 1)/10=1
      omega
    have hModT : (11+exitCarry (aligned T 0 0).reverse 1)%10=
        1+exitCarry (aligned T 0 0).reverse 1 := by omega
    have h44S : paddedScan (aligned T 0 0) 1 1
        (1+exitCarry (aligned T 0 0).reverse 1) 4=S++[8] := by
      have hh := hMapP
      rw [hPWhole,hPImage,padded_scan_cons,hRWord,List.cons_append] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hModT] using hhTail
    have hSReverse : exitCarry S.reverse 0=1 := by
      rcases hRData with h4|h6|h9 <;> omega
    have hSne : S≠[] := by
      intro hn
      have hh : (0:Nat)=1 := by
        simpa only [hn,List.reverse_nil,exitCarry] using hSReverse
      exact (by decide : ¬((0:Nat)=1)) hh
    have hSHead : S.headD 0≤11 := by
      have hb := (scan4_head_bounds (aligned T 0 0) 1 1
        (1+exitCarry (aligned T 0 0).reverse 1) (by decide)).2
      rw [h44S,nonempty_append_head S [8] hSne] at hb
      omega
    have hRImage : aligned R 1 0=14::aligned S 0 0 := by
      rw [hRWord,aligned_cons,hRSix,hSReverse] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hSI : bounded (aligned S 0 0) := fun y hy =>
      hRI y (by rw [hRImage]; exact List.mem_cons_of_mem 14 hy)
    have hSq := reverse_bit (aligned S 0 0) 1 hSI (by decide)
    have hRWhole : exitCarry (aligned R 1 0).reverse 1=1 := by
      rw [hRImage,List.reverse_cons,exit_append]
      change (14+exitCarry (aligned S 0 0).reverse 1)/10=1
      omega
    have hYHead : Y.headD 0=10 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMapR
      rw [hRWhole,hRImage,padded_scan_cons] at hh
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,List.headD_cons] using hh.symm
    let Z := Y.tail
    have hZReverse : exitCarry Z.reverse 1=1 := by
      rcases hYRows with hTen|hFifteen
      · exact hTen.2
      · have hh : (10:Nat)=15 := hYHead.symm.trans hFifteen.1
        exact False.elim ((by decide : ¬((10:Nat)=15)) hh)
    have hYWord : Y=10::Z :=
      head_word Y 10 h.nonempty47_tail hYHead
    have hZ : bounded Z := fun y hy =>
      h.bounded47_tail y (by rw [hYWord]; exact List.mem_cons_of_mem 10 hy)
    have hModS : (14+exitCarry (aligned S 0 0).reverse 1)%10=
        4+exitCarry (aligned S 0 0).reverse 1 := by omega
    have h46Z : paddedScan (aligned S 0 0) 1 1
        (4+exitCarry (aligned S 0 0).reverse 1) 6=Z := by
      have hh := hMapR
      rw [hRWhole,hRImage,padded_scan_cons,hYWord] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hModS] using hhTail
    have hYImage : aligned Y 1 1=2::aligned Z 1 1 := by
      rw [hYWord,aligned_cons,hZReverse] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hZI : bounded (aligned Z 1 1) := fun y hy =>
      h.bounded48_tail_image y (by rw [hYImage]; exact List.mem_cons_of_mem 2 hy)
    have hZq := reverse_bit (aligned Z 1 1) 1 hZI (by decide)
    have hYWhole : exitCarry (aligned Y 1 1).reverse 1=0 := by
      rw [hYImage,List.reverse_cons,exit_append]
      change (2+exitCarry (aligned Z 1 1).reverse 1)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hModZ : (2+exitCarry (aligned Z 1 1).reverse 1)%10=
        2+exitCarry (aligned Z 1 1).reverse 1 := Nat.mod_eq_of_lt (by omega)
    have h48Z : paddedScan (aligned Z 1 1) 0 1
        (2+exitCarry (aligned Z 1 1).reverse 1) 1=2::M := by
      have hh := h.residual48
      rw [hYWhole,hYImage,padded_scan_cons] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,hModZ] using hhTail
    have hZne : Z≠[] := by
      intro hn
      have hh : ([4]:List Nat)=2::M := by
        simpa only [hn] using h48Z
      have hhHead : (4:Nat)=2 := congrArg (fun W : List Nat => W.headD 0) hh
      exact (by decide : ¬((4:Nat)=2)) hhHead
    have hZHead := positive_eleven_scan_upper S Z hS hSI hSHead hSReverse h46Z
    obtain ⟨z,Z0,hZWord⟩ := List.exists_cons_of_ne_nil hZne
    have hZ0 : bounded Z0 := fun y hy =>
      hZ y (by rw [hZWord]; exact List.mem_cons_of_mem z hy)
    have hZ0r := reverse_bit Z0 1 hZ0 (by decide)
    have hz8 : z≤8 := by simpa only [hZWord,List.headD_cons] using hZHead
    have hzDiv : (z+exitCarry Z0.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hBad : (0:Nat)=1 := by
      simpa only [hZWord,List.reverse_cons,exit_append,exitCarry,hzDiv] using hZReverse
    exact (by decide : ¬((0:Nat)=1)) hBad

  · have hPImage : aligned P 1 0=14::aligned T 0 0 := by
      rw [hPWord,aligned_cons,hpSix,hTOne] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hTI : bounded (aligned T 0 0) := fun y hy =>
      hPI y (by rw [hPImage]; exact List.mem_cons_of_mem 14 hy)
    have hTq := reverse_bit (aligned T 0 0) 1 hTI (by decide)
    have hPWhole : exitCarry (aligned P 1 0).reverse 1=1 := by
      rw [hPImage,List.reverse_cons,exit_append]
      change (14+exitCarry (aligned T 0 0).reverse 1)/10=1
      omega
    have hModT : (14+exitCarry (aligned T 0 0).reverse 1)%10=
        4+exitCarry (aligned T 0 0).reverse 1 := by omega
    have h44S : paddedScan (aligned T 0 0) 1 1
        (4+exitCarry (aligned T 0 0).reverse 1) 4=S++[8] := by
      have hh := hMapP
      rw [hPWhole,hPImage,padded_scan_cons,hRWord,List.cons_append] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hModT] using hhTail
    have hTState : Terminal16State (T++[13]) 0 := by
      have htState := terminal16_normal_step (T++[13]) 6 6
        (by simpa only [hPWord,hpSix,List.cons_append] using hPState)
        (by decide) (by decide)
      simpa only [Nat.reduceSub] using htState
    obtain ⟨hSne,hSBounds⟩ := state_zero_positive_head_bound T S
      hT hTI hTOne hTState h44S
    have hSReverse : exitCarry S.reverse 0=0 := by
      rcases hRData with h4|h6|h9 <;> omega
    have hSState : Terminal16State (S++[8,13]) 5 := by
      have hsState := terminal16_normal_step (S++[8,13]) 4 9
        (by simpa only [hRWord,hRNine,List.cons_append] using hRState)
        (by decide) (by decide)
      simpa only [Nat.reduceSub] using hsState
    have hRImage : aligned R 1 0=9::aligned S 1 0 := by
      rw [hRWord,aligned_cons,hRNine,hSReverse] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hSI : bounded (aligned S 1 0) := fun y hy =>
      hRI y (by rw [hRImage]; exact List.mem_cons_of_mem 9 hy)
    have hSq := reverse_bit (aligned S 1 0) 1 hSI (by decide)
    have hRWhole : exitCarry (aligned R 1 0).reverse 1=
        (9+exitCarry (aligned S 1 0).reverse 1)/10 := by
      rw [hRImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hOut : 9+(5+(9+exitCarry (aligned S 1 0).reverse 1)/10)=Y.headD 0 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMapR
      rw [hRWhole,hRImage,padded_scan_cons] at hh
      simpa only [Nat.add_zero,Nat.reduceMod,List.headD_cons] using hh
    have hYData : Y.headD 0=15 ∧ exitCarry Y.tail.reverse 1=0 := by
      rcases hYRows with hTen|hFifteen
      · have hh : Y.headD 0=10 := hTen.1
        omega
      · exact hFifteen
    have hSImageOne : exitCarry (aligned S 1 0).reverse 1=1 := by
      have hh := hYData.1
      omega
    have hRWholeOne : exitCarry (aligned R 1 0).reverse 1=1 := by
      simpa only [hSImageOne,Nat.reduceAdd,Nat.reduceDiv] using hRWhole
    let Z := Y.tail
    have hZReverse : exitCarry Z.reverse 1=0 := hYData.2
    have hYWord : Y=15::Z :=
      head_word Y 15 h.nonempty47_tail hYData.1
    have hZ : bounded Z := fun y hy =>
      h.bounded47_tail y (by rw [hYWord]; exact List.mem_cons_of_mem 15 hy)
    have h46Z : paddedScan (aligned S 1 0) 0 1 0 6=Z := by
      have hh := hMapR
      rw [hRWholeOne,hRImage,padded_scan_cons,hYWord] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.add_zero,hSImageOne,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv] using hhTail
    have hYImage : aligned Y 1 1=11::aligned Z 1 1 := by
      rw [hYWord,aligned_cons,hZReverse] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hZI : bounded (aligned Z 1 1) := fun y hy =>
      h.bounded48_tail_image y (by rw [hYImage]; exact List.mem_cons_of_mem 11 hy)
    have hZq := reverse_bit (aligned Z 1 1) 1 hZI (by decide)
    have hYWhole : exitCarry (aligned Y 1 1).reverse 1=1 := by
      rw [hYImage,List.reverse_cons,exit_append]
      change (11+exitCarry (aligned Z 1 1).reverse 1)/10=1
      omega
    have hModZ : (11+exitCarry (aligned Z 1 1).reverse 1)%10=
        1+exitCarry (aligned Z 1 1).reverse 1 := by omega
    have h48Z : paddedScan (aligned Z 1 1) 1 1
        (1+exitCarry (aligned Z 1 1).reverse 1) 1=2::M := by
      have hh := h.residual48
      rw [hYWhole,hYImage,padded_scan_cons] at hh
      have hhTail := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hModZ] using hhTail
    exact state_five_small_source_two_impossible S Z M hS hSI hSBounds
      hSState h46Z hZ hZI h48Z


structure ReflectedFortyThreeFourData
    (Q : Nat → List Nat) (M R X Y P43 : List Nat) : Prop where
  earlier : ReflectedFourPredecessorData Q 2 M (12::R) X Y
  word43 : (Q 43).reverse=4::P43
  bounded43_tail : bounded P43
  bounded44_tail_image : bounded (aligned P43 0 0)
  reverse43_tail : exitCarry P43.reverse 0=0
  state43_tail : Terminal16State (P43++[13]) 2
  residual44 : paddedScan (aligned P43 0 0) 0 1
    (8+exitCarry (aligned P43 0 0).reverse 1) 4=(12::R)++[8]

theorem reflected45_twelve_reflected49_two_forces_reflected43_four
    (Q : Nat → List Nat) (M R X Y : List Nat)
    (h : ReflectedFourPredecessorData Q 2 M (12::R) X Y) :
    ∃ P43, ReflectedFortyThreeFourData Q M R X Y P43 := by
  let B := (Q 43).reverse
  obtain ⟨hB,hBI,hBr,hBState,hFull⟩ :=
    phase44_reflected_twelve Q M R X Y h
  have hNormal : AlignedPaddedState B (16::((12::R)++[8])) 0 0 1 8 4 0 :=
    { source_bounded := hB
      image_bounded := hBI
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hBr
      source_reverse_bit := by decide
      scan := ⟨0,8+exitCarry (aligned B 0 0).reverse 1,
        by decide,by simp only [Nat.add_zero],hFull⟩ }
  have hTargetNe : (12::R)++[8]≠[] := by
    intro hn
    cases hn
  obtain ⟨b,P43,s,k,hBWord,hb,hs,hk,hEq,hRest⟩ :=
    aligned_padded_normal_step B ((12::R)++[8]) 0 0 1 8 4 0 8
      hNormal hTargetNe (by decide) (by decide)
  have hRows : (b=4 ∧ s=0) ∨ (b=8 ∧ s=1) := by omega
  rcases hRows with ⟨hb4,hs0⟩|⟨hb8,hs1⟩
  · have hWord : B=4::P43 := by simpa only [hb4] using hBWord
    have hP : bounded P43 := hRest.source_bounded
    have hPI : bounded (aligned P43 0 0) := hRest.image_bounded
    have hPr : exitCarry P43.reverse 0=0 := by
      simpa only [hs0] using hRest.source_reverse
    have hStateInput : Terminal16State (4::(P43++[13])) 2 := by
      have hh : Terminal16State (B++[13]) 2 := hBState
      rw [hWord,List.cons_append] at hh
      exact hh
    have hState : Terminal16State (P43++[13]) 2 :=
      terminal16_normal_step (P43++[13]) 2 4 hStateInput (by decide) (by decide)
    have hImage : aligned B 0 0=8::aligned P43 0 0 := by
      rw [hWord,aligned_cons,hPr] <;>
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hq := reverse_bit (aligned P43 0 0) 1 hPI (by decide)
    have hWhole : exitCarry (aligned B 0 0).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append]
      change (8+exitCarry (aligned P43 0 0).reverse 1)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have hMod : (8+exitCarry (aligned P43 0 0).reverse 1)%10=
        8+exitCarry (aligned P43 0 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
    have hTail : paddedScan (aligned P43 0 0) 0 1
        (8+exitCarry (aligned P43 0 0).reverse 1) 4=(12::R)++[8] := by
      have hh := hFull
      change paddedScan (aligned B 0 0) 0 1
        (8+exitCarry (aligned B 0 0).reverse 1) 4=16::((12::R)++[8]) at hh
      rw [hWhole,hImage,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceDiv,hMod] using ht
    exact ⟨P43,{
      earlier := h
      word43 := hWord
      bounded43_tail := hP
      bounded44_tail_image := hPI
      reverse43_tail := hPr
      state43_tail := hState
      residual44 := hTail }⟩
  · have hEight : ((Q 43).reverse).headD 0=8 := by
      change B.headD 0=8
      simp only [hBWord,hb8,List.headD_cons]
    exact False.elim
      (reflected43_eight_reflected45_twelve_reflected49_two_impossible Q M R X Y h hEight)

#print axioms reflected43_eight_reflected45_twelve_reflected49_two_impossible
#print axioms reflected45_twelve_reflected49_two_forces_reflected43_four
end ReflectedFortyThreeEightFortyNineTwoExclusion
end UniformCapLeftTailDynamics
