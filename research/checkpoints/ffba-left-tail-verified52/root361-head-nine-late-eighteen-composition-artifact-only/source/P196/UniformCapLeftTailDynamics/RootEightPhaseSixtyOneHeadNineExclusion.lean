import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The actual phase61--65 frames exclude a leading nine at phase61.
All complete collar maps and the actual phase63/65 reverse guards remain
literal. No tail nonemptiness or independently selected carry is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneHeadNineExclusion

private theorem phase61_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 61) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 0=0 ∧ exitCarry A.reverse 0=1 ∧
      Z=aligned A 0 0 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (4+exitCarry A 0)/10=0 := by omega
  have hfm : (4+exitCarry A 0)%10=4+exitCarry A 0 := by omega
  have hlo : digits (A++[4,4]) 0=
      digits A 0++[4+exitCarry A 0,4] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 61).prefix0=false := rfl
  have hp1 : (tableFrame 61).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 0=0 then false
      else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 0=1 := by
    by_cases hz : exitCarry A.reverse 0=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 61).lowIn=0 := rfl
  have hH0 : (tableFrame 61).highLeft0=[] := rfl
  have hH1 : (tableFrame 61).highLeft1=[] := rfl
  have hR : (tableFrame 61).highRight0.length=1 := rfl
  have hTL : (tableFrame 61).targetLeft=[] := rfl
  have hTR : (tableFrame 61).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 0,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : (4+exitCarry A 0)+4=8+exitCarry A 0 := by omega
  have hraw : window (A++[4,4]) 0 0 [4] [] [4]=
      aligned A 0 0++[8+exitCarry A 0,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 0 0++[8+exitCarry A 0])++[8,8]=
      (Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 0=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 0 0++[8]=Z++[8] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase62_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 62) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    paddedScan D 1 0 (1+exitCarry D.reverse 0) 8=Z++[16] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (8+exitCarry D 1)/10=0 := by omega
  have hfm : (8+exitCarry D 1)%10=8+exitCarry D 1 := by omega
  have hlo : digits (D++[8,8]) 1=
      digits D 1++[8+exitCarry D 1,8] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 62).lowIn=1 := rfl
  have hH0 : (tableFrame 62).highLeft0=[1] := rfl
  have hH1 : (tableFrame 62).highLeft1=[2] := rfl
  have hR : (tableFrame 62).highRight0=[] := rfl
  have hTL : (tableFrame 62).targetLeft=[] := rfl
  have hTR : (tableFrame 62).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 62).highLeft0 else (tableFrame 62).highLeft1)=
      [1+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 0=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[8,8]) 1 0 [8]
      [1+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[8+exitCarry D 1]).length=
      ((1+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 1 0 [8]
      [1+exitCarry D.reverse 0] []=
      paddedScan D 1 0 (1+exitCarry D.reverse 0) 8++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 1 0 (1+exitCarry D.reverse 0) 8)++[16,16]=
      (Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

private theorem phase63_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 63) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 ∧
      Z=aligned A 1 1 := by
  have hA : bounded A := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (16+exitCarry A 1)/10=1 := by omega
  have hfm : (16+exitCarry A 1)%10=6+exitCarry A 1 := by omega
  have hlo : digits (A++[16,16]) 1=
      digits A 1++[6+exitCarry A 1,7] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[16,16]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[7,7] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 63).prefix0=true := rfl
  have hp1 : (tableFrame 63).prefix1=false := rfl
  have hg : (if exitCarry A.reverse 1=0 then true
      else false)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=0 := by
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · have hOne : exitCarry A.reverse 1=1 := by omega
      simp [hOne] at hg
  have hl : (tableFrame 63).lowIn=1 := rfl
  have hH0 : (tableFrame 63).highLeft0=[] := rfl
  have hH1 : (tableFrame 63).highLeft1=[] := rfl
  have hR : (tableFrame 63).highRight0.length=1 := rfl
  have hTL : (tableFrame 63).targetLeft=[] := rfl
  have hTR : (tableFrame 63).targetRight.length=1 := rfl
  have hwnd : window (A++[16,16]) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [6+exitCarry A 1,7,7]) (l₂' := [7,7,7]) hlen
  have hsum : (6+exitCarry A 1)+7=13+exitCarry A 1 := by omega
  have hraw : window (A++[16,16]) 1 1 [7] [] [7]=
      aligned A 1 1++[13+exitCarry A 1,14,14] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he : (aligned A 1 1++[13+exitCarry A 1])++[14,14]=
      (Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 1=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : aligned A 1 1++[14]=Z++[14] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

private theorem phase64_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 64) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    paddedScan D 0 1 (3+exitCarry D.reverse 1) 4=Z++[10] := by
  have hD : bounded D := fun x hx => h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (14+exitCarry D 0)/10=1 := by omega
  have hfm : (14+exitCarry D 0)%10=4+exitCarry D 0 := by omega
  have hlo : digits (D++[14,14]) 0=
      digits D 0++[4+exitCarry D 0,5] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 64).lowIn=0 := rfl
  have hH0 : (tableFrame 64).highLeft0=[3] := rfl
  have hH1 : (tableFrame 64).highLeft1=[4] := rfl
  have hR : (tableFrame 64).highRight0=[] := rfl
  have hTL : (tableFrame 64).targetLeft=[] := rfl
  have hTR : (tableFrame 64).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 64).highLeft0 else (tableFrame 64).highLeft1)=
      [3+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have ho : exitCarry D.reverse 1=1 := by omega
      simp [ho,hH1]
  have hwnd : window (D++[14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[4+exitCarry D 0]).length=
      ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=
      paddedScan D 0 1 (3+exitCarry D.reverse 1) 4++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [paddedScan,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (paddedScan D 0 1 (3+exitCarry D.reverse 1) 4)++[10,10]=
      (Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase61_head_nine_impossible
    (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q)
    (hHead : (Q 61).headD 0=9) : False := by
  have he61 := h 61 (by decide)
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8]) at he61
  have he62 := h 62 (by decide)
  change Accept (leftFrame (tableFrame 62) 0 8 16)
    (Q 62++[8,8]) (Q 63++[16,16]) at he62
  have he63 := h 63 (by decide)
  change Accept (leftFrame (tableFrame 63) 1 7 14)
    (Q 63++[16,16]) (Q 64++[14,14]) at he63
  have he64 := h 64 (by decide)
  change Accept (leftFrame (tableFrame 64) 1 5 10)
    (Q 64++[14,14]) (Q 65++[10,10]) at he64
  have he65 := h 65 (by decide)
  change Accept (leftFrame (tableFrame 65) 1 1 2)
    (Q 65++[10,10]) (Q 66++[2,2]) at he65
  have h61 : bounded (Q 61) := fun x hx => he61.1 x (List.mem_append_left _ hx)
  have h62 : bounded (Q 62) := fun x hx => he62.1 x (List.mem_append_left _ hx)
  have h63 : bounded (Q 63) := fun x hx => he63.1 x (List.mem_append_left _ hx)
  have h64 : bounded (Q 64) := fun x hx => he64.1 x (List.mem_append_left _ hx)
  have h65 : bounded (Q 65) := fun x hx => he65.1 x (List.mem_append_left _ hx)
  have h61ne : Q 61≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hHead
    omega
  obtain ⟨x,A,hxWord⟩ := List.exists_cons_of_ne_nil h61ne
  have hx : x=9 := by simpa only [hxWord,List.headD_cons] using hHead
  have h61Word : Q 61=9::A := by simpa only [hx] using hxWord
  have hA : bounded A := fun y hy => h61 y
    (by rw [h61Word]; exact List.mem_cons_of_mem 9 hy)
  have hAbit : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have h61Data := phase61_aligned (Q 61) (Q 62) he61
  have hAr : exitCarry A.reverse 0=1 := by
    have hh := h61Data.2.1
    simp only [h61Word,List.reverse_cons,exit_append,exitCarry] at hh
    change (9+exitCarry A.reverse 0)/10=1 at hh
    omega
  have hAne : A≠[] := by
    intro hn
    simp [hn,exitCarry] at hAr
  obtain ⟨b,K,hAWord⟩ := List.exists_cons_of_ne_nil hAne
  have hb18 : b≤18 := hA b (by rw [hAWord]; exact List.mem_cons_self)
  have hK : bounded K := fun y hy => hA y
    (by rw [hAWord]; exact List.mem_cons_of_mem b hy)
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hbq : (b+k)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry] using hAr
  have hb9 : 9≤b := by omega
  have hBK : exitCarry (b::K).reverse 0=1 := by
    simpa only [hAWord] using hAr
  let g := b%10+(b+k)%10
  let J := aligned K (b/10) 0
  have hg17 : g≤17 := by
    by_cases hbNine : b=9
    · have hkOne : k=1 := by omega
      have hgNine : g=9 := by
        simp only [g,hbNine,hkOne,Nat.reduceMod,Nat.reduceAdd]
      omega
    · dsimp only [g]
      omega
  have h62Word : Q 62=9::g::J := by
    have h61Shape : Q 61=9::b::K := by simpa only [hAWord] using h61Word
    have hs : aligned (9::b::K) 0 0=9::g::J := by
      rw [aligned_cons,aligned_cons]
      simp only [hBK,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,g,J,k]
    exact h61Data.2.2.trans
      ((congrArg (fun W : List Nat => aligned W 0 0) h61Shape).trans hs)
  have hJ : bounded J := fun y hy => h62 y
    (by rw [h62Word]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem g hy))
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun y hy => hJ y (List.mem_reverse.mp hy))
  let a := (g+j)/10
  have haBit : a≤1 := by dsimp only [a]; omega
  have hGExit : exitCarry (g::J).reverse 0=a := by
    simp only [List.reverse_cons,exit_append,exitCarry,a,j]
  have h62Reverse : exitCarry (Q 62).reverse 0=a := by
    rw [h62Word,List.reverse_cons,exit_append]
    change (9+exitCarry (g::J).reverse 0)/10=a
    rw [hGExit]
    omega
  have hm62 := phase62_complete (Q 62) (Q 63) he62
  have h63Length : 2≤(Q 63).length := by
    have hh := congrArg List.length hm62
    simp only [padded_scan_length,h62Word,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  have h63ne : Q 63≠[] := by
    intro hn
    simp only [hn,List.length_nil] at h63Length
    omega
  obtain ⟨u,U,huWord⟩ := List.exists_cons_of_ne_nil h63ne
  have hUne : U≠[] := by
    intro hn
    simp only [huWord,hn,List.length_cons,List.length_nil] at h63Length
    omega
  obtain ⟨v,H,hvWord⟩ := List.exists_cons_of_ne_nil hUne
  let s := (g+1)%10+(9+a)%10
  have hTwo : (1+a)::s::paddedScan J ((g+1)/10) 0 ((g+j)%10) 8=
      u::v::(H++[16]) := by
    have hh := hm62
    rw [h62Reverse,h62Word,padded_scan_cons,padded_scan_cons] at hh
    simpa only [hGExit,huWord,hvWord,List.cons_append,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,s,j] using hh
  have hu : u=1+a := (List.cons.inj hTwo).1.symm
  have hv : v=s := (List.cons.inj (List.cons.inj hTwo).2).1.symm
  have h63Word : Q 63=(1+a)::s::H := by
    simpa only [hvWord,hu,hv] using huWord
  have hH : bounded H := fun y hy => h63 y
    (by rw [h63Word]; exact List.mem_cons_of_mem (1+a) (List.mem_cons_of_mem s hy))
  have hHbit : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun y hy => hH y (List.mem_reverse.mp hy))
  let V := s::H
  have hV : bounded V := fun y hy => h63 y
    (by rw [h63Word]; exact List.mem_cons_of_mem (1+a) hy)
  let beta := exitCarry V.reverse 1
  have hBeta : beta≤1 := exit_bound V.reverse 1 (by decide)
    (fun y hy => hV y (List.mem_reverse.mp hy))
  have hBetaOne : a=1 → beta=0 := by
    intro haOne
    have hg9 : 9≤g := by
      dsimp only [a] at haOne
      omega
    have hs8 : s≤8 := by
      dsimp only [s]
      rw [haOne]
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
      omega
    dsimp only [beta,V]
    rw [List.reverse_cons,exit_append]
    change (s+exitCarry H.reverse 1)/10=0
    omega
  have hCoeff : (1+a+1)%10+(1+a+beta)%10=3+2*a+beta := by
    have hLeft : (1+a+1)%10=1+a+1 :=
      Nat.mod_eq_of_lt (by omega)
    have hRight : (1+a+beta)%10=1+a+beta :=
      Nat.mod_eq_of_lt (by omega)
    rw [hLeft,hRight]
    omega
  have hForward : (1+a+1)/10=0 := by omega
  have hImage : aligned (Q 63) 1 1=(3+2*a+beta)::aligned V 0 1 := by
    have hSource : Q 63=(1+a)::V := h63Word
    have hs : aligned ((1+a)::V) 1 1=(3+2*a+beta)::aligned V 0 1 := by
      rw [aligned_cons]
      change ((1+a+1)%10+(1+a+beta)%10)::aligned V ((1+a+1)/10) 1=
        (3+2*a+beta)::aligned V 0 1
      rw [hCoeff,hForward]
    exact (congrArg (fun W : List Nat => aligned W 1 1) hSource).trans hs
  have h63Data := phase63_aligned (Q 63) (Q 64) he63
  let c := 3+2*a+beta
  let R := aligned V 0 1
  have h64Word : Q 64=c::R := h63Data.2.2.trans hImage
  have hc3 : 3≤c := by dsimp only [c]; omega
  have hc5 : c≤5 := by
    by_cases haZero : a=0
    · dsimp only [c]; omega
    · have haOne : a=1 := by omega
      have hb0 := hBetaOne haOne
      dsimp only [c]; omega
  have hR : bounded R := fun y hy => h64 y
    (by rw [h64Word]; exact List.mem_cons_of_mem c hy)
  have hRbit : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun y hy => hR y (List.mem_reverse.mp hy))
  have h64Reverse : exitCarry (Q 64).reverse 1=0 := by
    simp only [h64Word,List.reverse_cons,exit_append,exitCarry]
    change (c+exitCarry R.reverse 1)/10=0
    omega
  have hm64 := phase64_complete (Q 64) (Q 65) he64
  simp only [h64Reverse,Nat.add_zero] at hm64
  have h65ne : Q 65≠[] := by
    intro hn
    have hh := congrArg List.length hm64
    simp only [padded_scan_length,h64Word,hn,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  obtain ⟨e,E,h65Word⟩ := List.exists_cons_of_ne_nil h65ne
  have hE : bounded E := fun y hy => h65 y
    (by rw [h65Word]; exact List.mem_cons_of_mem e hy)
  have hEbit : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun y hy => hE y (List.mem_reverse.mp hy))
  have he8 : e≤8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hm64
    rw [h64Word,padded_scan_cons] at hh
    simp only [h65Word,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    change c%10+3=e at hh
    rw [Nat.mod_eq_of_lt (show c<10 by omega)] at hh
    omega
  have h65Zero : exitCarry (Q 65).reverse 1=0 := by
    simp only [h65Word,List.reverse_cons,exit_append,exitCarry]
    change (e+exitCarry E.reverse 1)/10=0
    omega
  have hExit65 : exitCarry (Q 65++[10,10]).reverse 1=exitCarry (Q 65).reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 65).prefix0=false := rfl
  have hp1 : (tableFrame 65).prefix1=true := rfl
  have hGuard : (if exitCarry (Q 65).reverse 1=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hExit65] using he65.2.1
  simp [h65Zero] at hGuard

#print axioms phase61_head_nine_impossible
end PhaseSixtyOneHeadNineExclusion
end UniformCapLeftTailDynamics
