import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Two SAME-word earlier couplings exclude the remaining small phase59
head rows. All three complete54/56/58 maps and the literal state7 border
are retained. Positive inlet1 outlets are not nonemptiness premises.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeFourteenFifteenTailCoupling

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem tail_bounded (W : List Nat) (hW : bounded W) :
    bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem cancel_length (a b : Nat) (h : a+1=b+1) : a=b := by omega

private theorem same_length
    (X Y : List Nat) (l h i j p t u : Nat)
    (hm : paddedScan (aligned X l h) i j p t=Y++[u]) :
    X.length=Y.length := by
  have hh := congrArg List.length hm
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
  exact cancel_length X.length Y.length hh

private theorem tail_same_length (X Y : List Nat)
    (hX : X≠[]) (hY : Y≠[]) (h : X.length=Y.length) :
    X.tail.length=Y.tail.length := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X =>
    cases Y with
    | nil => exact False.elim (hY rfl)
    | cons y Y =>
      have hh : X.length+1=Y.length+1 := by
        simpa only [List.length_cons] using h
      simpa only [List.tail_cons] using cancel_length X.length Y.length hh

private theorem right_nonempty (X Y : List Nat)
    (hX : X≠[]) (hLen : X.length=Y.length) : Y≠[] := by
  intro hn
  have hh : X.length=0 := by simpa only [hn,List.length_nil] using hLen
  exact hX (List.eq_nil_of_length_eq_zero hh)

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem small_reverse_zero (x s : Nat)
    (hx : x≤8) (hs : s≤1) : (x+s)/10=0 := by omega

private theorem small_head_reverse_zero (W : List Nat)
    (hW : bounded W) (hne : W≠[]) (hh : W.headD 0≤8) :
    exitCarry W.reverse 1=0 := by
  obtain ⟨x,T,hWord⟩ := List.exists_cons_of_ne_nil hne
  have hT : bounded T := fun y hy => hW y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  have hx : x≤8 := by simpa only [hWord,List.headD_cons] using hh
  have hs := reverse_bit T 1 hT (by decide)
  rw [hWord,List.reverse_cons,exit_append] <;>
    simpa only [exitCarry] using small_reverse_zero x (exitCarry T.reverse 1) hx hs

private theorem fourteen_five_first (s u : Nat)
    (hs : s≤1) (hu : u≤1)
    (he : (((14+1)%10+(14+s)%10)+1)%10+5+
      (((14+1)%10+(14+s)%10+u)/10)=5) : s=0 ∧ u=0 := by
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> omega

private theorem seven_image_zero_cell (x s u : Nat)
    (hx6 : 6≤x) (hx18 : x≤18) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=0)
    (hi : ((x+1)%10+(x+s)%10+u)/10=0) :
    x=9 ∧ s=0 ∧ u=0 := by
  have hxc : x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hxc with rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hi <;> omega

private theorem nine_positive (s : Nat) (hs : s≤1)
    (hr : (9+s)/10=1) : s=1 := by omega

private theorem bit_mod_eleven (u : Nat) (hu : u≤1) :
    (11+u)%10=1+u := by omega

private theorem bit_mod_sixteen (u : Nat) (hu : u≤1) :
    (16+u)%10=6+u := by omega

private theorem bit_small (u : Nat) (hu : u≤1) :
    (1+u)/10=0 ∧ (1+u)%10=1+u := by omega

private theorem small_aligned_upper (x s : Nat)
    (hx : x≤2) (hs : s≤1) :
    (x+1)%10+(x+s)%10≤6 := by omega

private theorem small_padded_upper (g u y : Nat)
    (hg : g≤6) (hu : u≤1) (he : g%10+(1+u)=y) : y≤8 := by omega

private theorem one_plus_bit_upper (u y : Nat)
    (hu : u≤1) (he : 1+u=y) : y≤2 := by omega

private theorem eight_phase54_heads (x s u y v : Nat)
    (hx7 : 7≤x) (hx18 : x≤18) (hs : s≤1)
    (hu : u≤1) (hv : v≤1)
    (hr : (x+s)/10=0) (hy : (y+v)/10=0)
    (he : (((x+1)%10+(x+s)%10)+1)%10+1+
      (((x+1)%10+(x+s)%10+u)/10)=y) :
    y=1 ∨ y=2 ∨ y=8 ∨ y=9 := by
  have hxc : x=7 ∨ x=8 ∨ x=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hxc with rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem small_phase56_zero (x s u y v : Nat)
    (hx : x=1 ∨ x=2 ∨ x=8 ∨ x=9)
    (hs : s≤1) (hu : u≤1) (hv : v≤1)
    (hr : (x+s)/10=0) (hy : (y+v)/10=0)
    (he : ((x%10+(x+s)%10)+1)%10+6+
      ((x%10+(x+s)%10+u)/10)=y) :
    x=1 ∧ s=0 ∧ y=9 ∧ v=0 := by
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hx with rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem cons_word_ne (W T : List Nat) (a : Nat)
    (hW : W=a::T) : W≠[] := by
  intro hn
  rw [hn] at hW
  cases hW

private theorem lower_six (x : Nat) (h : 7≤x+1) : 6≤x := by omega
private theorem lower_seven (x : Nat) (h : 8≤x+1) : 7≤x := by omega
private theorem bit_quot_eleven (u : Nat) (hu : u≤1) : (11+u)/10=1 := by omega
private theorem bit_quot_sixteen (u : Nat) (hu : u≤1) : (16+u)/10=1 := by omega

theorem phase54_fourteen_five_following_impossible
    (C D E F : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E) (hF : bounded F)
    (hIC : bounded (aligned C 1 1))
    (hID : bounded (aligned D 0 0))
    (hIE : bounded (aligned E 1 1))
    (hState : Terminal16State (C++[10,13]) 7)
    (hChead : C.headD 0=14) (hDhead : D.headD 0=5)
    (hDport : exitCarry D.tail.reverse 0=1)
    (hFport : exitCarry F.tail.reverse 1=1)
    (h54 : paddedScan (aligned C 1 1) 1 0
      (5+exitCarry (aligned C 1 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10]) : False := by
  let T := C.tail
  let U := D.tail
  have hCword : C=14::T := head_word C 14 (by decide) hChead
  have hDword : D=5::U := head_word D 5 (by decide) hDhead
  have hDne := cons_word_ne D U 5 hDword
  have hT : bounded T := tail_bounded C hC
  have hU : bounded U := tail_bounded D hD
  have hs := reverse_bit T 1 hT (by decide)
  let g := (14+1)%10+(14+exitCarry T.reverse 1)%10
  let G := aligned T 1 1
  have hICword : aligned C 1 1=g::G := by
    simp only [hCword,aligned_cons,Nat.reduceAdd,Nat.reduceDiv,g,G]
  have hG : bounded G := fun x hx => hIC x
    (by rw [hICword]; exact List.mem_cons_of_mem g hx)
  have hu := reverse_bit G 0 hG (by decide)
  have hICport : exitCarry (aligned C 1 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hICword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : (g+1)%10+5+(g+exitCarry G.reverse 0)/10=5 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h54
    rw [hICport,hICword,padded_scan_cons,hDword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  obtain ⟨hTr,hGr⟩ := fourteen_five_first
    (exitCarry T.reverse 1) (exitCarry G.reverse 0) hs hu
    (by simpa only [g] using hFirst)
  have hICnine : aligned C 1 1=9::G := by
    simpa only [g,hTr,Nat.reduceAdd,Nat.reduceMod] using hICword
  have hTState : Terminal16State (T++[10,13]) 7 :=
    terminal16_normal_step (T++[10,13]) 7 14
      (by simpa only [hCword,List.cons_append] using hState) (by decide) (by decide)
  have hTne : T≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hTr
    exact (by decide : ¬((1:Nat)=0)) hh
  obtain ⟨y,Z,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hy : y≤18 := hT y (by rw [hTword]; exact List.mem_cons_self)
  have hZ : bounded Z := fun x hx => hT x
    (by rw [hTword]; exact List.mem_cons_of_mem y hx)
  have hz := reverse_bit Z 1 hZ (by decide)
  have hy6 : 6≤y := lower_six y
    (by simpa only [hTword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (T++[10,13]) 7 hTState).1)
  have hTq : (y+exitCarry Z.reverse 1)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let gy := (y+1)%10+(y+exitCarry Z.reverse 1)%10
  let J := aligned Z ((y+1)/10) 1
  have hGword : G=gy::J := by simp only [G,hTword,aligned_cons,gy,J]
  have hJ : bounded J := fun x hx => hG x
    (by rw [hGword]; exact List.mem_cons_of_mem gy hx)
  have hj := reverse_bit J 0 hJ (by decide)
  have hGq : (gy+exitCarry J.reverse 0)/10=0 := by
    simpa only [hGword,List.reverse_cons,exit_append,exitCarry] using hGr
  obtain ⟨hy9,hZr,_⟩ := seven_image_zero_cell y (exitCarry Z.reverse 1)
    (exitCarry J.reverse 0) hy6 hy hz hj hTq (by simpa only [gy] using hGq)
  have hGnine : G=9::aligned Z 1 1 := by
    simp only [G,hTword,aligned_cons,hy9,hZr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hTail54 : paddedScan G 1 0 9 2=U := by
    have hh := h54
    rw [hICnine,padded_scan_cons,hDword] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan G 1 0 ((9+exitCarry G.reverse 0)%10) 2=U at ht
    simpa only [hGr,Nat.reduceAdd,Nat.reduceMod] using ht
  have hUhead : U.headD 0=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail54
    rw [hGnine,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hUne : U≠[] := cons_word_ne U U.tail 9 (head_word U 9 (by decide) hUhead)
  obtain ⟨u,Vd,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hu9 : u=9 := by simpa only [hUshape,List.headD_cons] using hUhead
  have hUword : U=9::Vd := by simpa only [hu9] using hUshape
  have hVd : bounded Vd := fun x hx => hU x
    (by rw [hUword]; exact List.mem_cons_of_mem 9 hx)
  have hvd := reverse_bit Vd 0 hVd (by decide)
  have hUr : exitCarry U.reverse 0=1 := hDport
  have hVdr : exitCarry Vd.reverse 0=1 := nine_positive
    (exitCarry Vd.reverse 0) hvd
    (by simpa only [hUword,List.reverse_cons,exit_append,exitCarry] using hUr)
  let H := aligned U 0 0
  have hIDeleven : aligned D 0 0=11::H := by
    simp only [hDword,aligned_cons,hUr,H,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hH : bounded H := fun x hx => hID x
    (by rw [hIDeleven]; exact List.mem_cons_of_mem 11 hx)
  have hhbit := reverse_bit H 0 hH (by decide)
  have hIDone : exitCarry (aligned D 0 0).reverse 0=1 := by
    rw [hIDeleven,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using bit_quot_eleven (exitCarry H.reverse 0) hhbit
  have hLenDE := same_length D E 0 0 1 0
    (7+exitCarry (aligned D 0 0).reverse 0) 8 16 h56
  have hEne := right_nonempty D E hDne hLenDE
  have hEhead : E.headD 0=10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    rw [hIDone,hIDeleven,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head E [16] hEne,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨e,V,hEshape⟩ := List.exists_cons_of_ne_nil hEne
  have he10 : e=10 := by simpa only [hEshape,List.headD_cons] using hEhead
  have hEword : E=10::V := by simpa only [he10] using hEshape
  have hV : bounded V := fun x hx => hE x
    (by rw [hEword]; exact List.mem_cons_of_mem 10 hx)
  have hUVlen : U.length=V.length := by
    simpa only [hDword,hEword,List.tail_cons] using
      tail_same_length D E hDne hEne hLenDE
  have hVne := right_nonempty U V hUne hUVlen
  have hTail56 : paddedScan H 1 0 (1+exitCarry H.reverse 0) 8=V++[16] := by
    have hh := h56
    rw [hIDeleven,padded_scan_cons,hEword,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan H 1 0 ((11+exitCarry H.reverse 0)%10) 8=V++[16] at ht
    simpa only [bit_mod_eleven (exitCarry H.reverse 0) hhbit] using ht
  have hHnine : H=9::aligned Vd 0 0 := by
    simp only [H,hUword,aligned_cons,hVdr,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hVhead : V.headD 0≤2 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [hHnine,padded_scan_cons] at hh
    have he : 1+exitCarry H.reverse 0=V.headD 0 := by
      simpa only [hHnine,List.headD_cons,appended_head V [16] hVne,
        Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hh
    exact one_plus_bit_upper (exitCarry H.reverse 0) (V.headD 0) hhbit he
  have hVr : exitCarry V.reverse 1=0 :=
    small_head_reverse_zero V hV hVne (Nat.le_trans hVhead (by decide))
  let M := aligned V 1 1
  have hIEone : aligned E 1 1=1::M := by
    simp only [hEword,aligned_cons,hVr,M,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hM : bounded M := fun x hx => hIE x
    (by rw [hIEone]; exact List.mem_cons_of_mem 1 hx)
  have hmbit := reverse_bit M 1 hM (by decide)
  have hIEzero : exitCarry (aligned E 1 1).reverse 1=0 := by
    rw [hIEone,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using (bit_small (exitCarry M.reverse 1) hmbit).1
  have hLenEF := same_length E F 1 1 0 1
    (3+exitCarry (aligned E 1 1).reverse 1) 4 10 h58
  have hFne := right_nonempty E F hEne hLenEF
  have hFhead : F.headD 0=4 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    rw [hIEzero,hIEone,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head F [10] hFne,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨f,W,hFshape⟩ := List.exists_cons_of_ne_nil hFne
  have hf4 : f=4 := by simpa only [hFshape,List.headD_cons] using hFhead
  have hFword : F=4::W := by simpa only [hf4] using hFshape
  have hW : bounded W := fun x hx => hF x
    (by rw [hFword]; exact List.mem_cons_of_mem 4 hx)
  have hVWlen : V.length=W.length := by
    simpa only [hEword,hFword,List.tail_cons] using
      tail_same_length E F hEne hFne hLenEF
  have hWne := right_nonempty V W hVne hVWlen
  have hWr : exitCarry W.reverse 1=1 := by
    simpa only [hFword,List.tail_cons] using hFport
  have hTail58 : paddedScan M 0 1 (1+exitCarry M.reverse 1) 4=W++[10] := by
    have hh := h58
    rw [hIEone,padded_scan_cons,hFword,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan M 0 1 ((1+exitCarry M.reverse 1)%10) 4=W++[10] at ht
    simpa only [(bit_small (exitCarry M.reverse 1) hmbit).2] using ht
  obtain ⟨v,Vt,hVword⟩ := List.exists_cons_of_ne_nil hVne
  have hv2 : v≤2 := by simpa only [hVword,List.headD_cons] using hVhead
  have hVt : bounded Vt := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem v hx)
  have hvt := reverse_bit Vt 1 hVt (by decide)
  let gv := (v+1)%10+(v+exitCarry Vt.reverse 1)%10
  let N := aligned Vt ((v+1)/10) 1
  have hMword : M=gv::N := by simp only [M,hVword,aligned_cons,gv,N]
  have hgv : gv≤6 := small_aligned_upper v (exitCarry Vt.reverse 1) hv2 hvt
  have hWhead : W.headD 0≤8 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail58
    rw [hMword,padded_scan_cons] at hh
    have he : gv%10+(1+exitCarry M.reverse 1)=W.headD 0 := by
      simpa only [hMword,List.headD_cons,appended_head W [10] hWne,
        Nat.add_zero] using hh
    exact small_padded_upper gv (exitCarry M.reverse 1) (W.headD 0) hgv hmbit he
  have hWzero := small_head_reverse_zero W hW hWne hWhead
  exact (by decide : ¬((1:Nat)=0)) (hWr.symm.trans hWzero)

private theorem fifteen_eight_first (s u : Nat)
    (hs : s≤1) (hu : u≤1)
    (he : (((15+1)%10+(15+s)%10)+1)%10+5+
      (((15+1)%10+(15+s)%10+u)/10)=8) : s=0 := by
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> omega

private theorem positive_length (n : Nat) : n+1≠0 := by omega

private theorem padded_target_nonempty
    (G Y : List Nat) (i j p t : Nat) (hm : paddedScan G i j p t=Y) :
    Y≠[] := by
  intro hn
  have hh := congrArg List.length hm
  rw [padded_scan_length,hn,List.length_nil] at hh
  exact positive_length G.length hh

theorem phase54_fifteen_eight_following_impossible
    (C D E F : List Nat)
    (hC : bounded C) (hD : bounded D) (hE : bounded E) (hF : bounded F)
    (hIC : bounded (aligned C 1 1))
    (hID : bounded (aligned D 0 0))
    (hIE : bounded (aligned E 1 1))
    (hState : Terminal16State (C++[10,13]) 7)
    (hChead : C.headD 0=15) (hDhead : D.headD 0=8)
    (hDport : exitCarry D.tail.reverse 0=0)
    (hEport : exitCarry E.tail.reverse 1=0)
    (hFport : exitCarry F.tail.reverse 1=1)
    (h54 : paddedScan (aligned C 1 1) 1 0
      (5+exitCarry (aligned C 1 1).reverse 0) 2=D)
    (h56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10]) : False := by
  let T := C.tail
  let U := D.tail
  have hCword : C=15::T := head_word C 15 (by decide) hChead
  have hDword : D=8::U := head_word D 8 (by decide) hDhead
  have hDne := cons_word_ne D U 8 hDword
  have hT : bounded T := tail_bounded C hC
  have hU : bounded U := tail_bounded D hD
  have hs := reverse_bit T 1 hT (by decide)
  let g := (15+1)%10+(15+exitCarry T.reverse 1)%10
  let G := aligned T 1 1
  have hICword : aligned C 1 1=g::G := by
    simp only [hCword,aligned_cons,Nat.reduceAdd,Nat.reduceDiv,g,G]
  have hG : bounded G := fun x hx => hIC x
    (by rw [hICword]; exact List.mem_cons_of_mem g hx)
  have hgbit := reverse_bit G 0 hG (by decide)
  have hICport : exitCarry (aligned C 1 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hICword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : (g+1)%10+5+(g+exitCarry G.reverse 0)/10=8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h54
    rw [hICport,hICword,padded_scan_cons,hDword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hTr := fifteen_eight_first
    (exitCarry T.reverse 1) (exitCarry G.reverse 0) hs hgbit
    (by simpa only [g] using hFirst)
  have hICeleven : aligned C 1 1=11::G := by
    simpa only [g,hTr,Nat.reduceAdd,Nat.reduceMod] using hICword
  have hTState : Terminal16State (T++[10,13]) 8 :=
    terminal16_normal_step (T++[10,13]) 7 15
      (by simpa only [hCword,List.cons_append] using hState) (by decide) (by decide)
  have hTne : T≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hTr
    exact (by decide : ¬((1:Nat)=0)) hh
  have hTail54 : paddedScan G 1 0 (1+exitCarry G.reverse 0) 2=U := by
    have hh := h54
    rw [hICeleven,padded_scan_cons,hDword] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan G 1 0 ((11+exitCarry G.reverse 0)%10) 2=U at ht
    simpa only [bit_mod_eleven (exitCarry G.reverse 0) hgbit] using ht
  have hUne := padded_target_nonempty G U 1 0 (1+exitCarry G.reverse 0) 2 hTail54
  obtain ⟨x,Z,hTword⟩ := List.exists_cons_of_ne_nil hTne
  obtain ⟨u,Vd,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hx : x≤18 := hT x (by rw [hTword]; exact List.mem_cons_self)
  have hZ : bounded Z := fun y hy => hT y
    (by rw [hTword]; exact List.mem_cons_of_mem x hy)
  have hVd : bounded Vd := fun y hy => hU y
    (by rw [hUword]; exact List.mem_cons_of_mem u hy)
  have hz := reverse_bit Z 1 hZ (by decide)
  have hvd := reverse_bit Vd 0 hVd (by decide)
  have hx7 : 7≤x := lower_seven x
    (by simpa only [hTword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (T++[10,13]) 8 hTState).1)
  have hTq : (x+exitCarry Z.reverse 1)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  have hUr : exitCarry U.reverse 0=0 := hDport
  have hUq : (u+exitCarry Vd.reverse 0)/10=0 := by
    simpa only [hUword,List.reverse_cons,exit_append,exitCarry] using hUr
  let gx := (x+1)%10+(x+exitCarry Z.reverse 1)%10
  let J := aligned Z ((x+1)/10) 1
  have hGword : G=gx::J := by simp only [G,hTword,aligned_cons,gx,J]
  have hJ : bounded J := fun y hy => hG y
    (by rw [hGword]; exact List.mem_cons_of_mem gx hy)
  have hj := reverse_bit J 0 hJ (by decide)
  have hGport : exitCarry G.reverse 0=(gx+exitCarry J.reverse 0)/10 := by
    rw [hGword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCell54 : (gx+1)%10+1+(gx+exitCarry J.reverse 0)/10=u := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail54
    rw [hGport,hGword,padded_scan_cons,hUword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hUCases := eight_phase54_heads x (exitCarry Z.reverse 1)
    (exitCarry J.reverse 0) u (exitCarry Vd.reverse 0)
    hx7 hx hz hj hvd hTq hUq (by simpa only [gx] using hCell54)
  let H := aligned U 0 0
  have hIDsixteen : aligned D 0 0=16::H := by
    simp only [hDword,aligned_cons,hUr,H,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hH : bounded H := fun y hy => hID y
    (by rw [hIDsixteen]; exact List.mem_cons_of_mem 16 hy)
  have hhbit := reverse_bit H 0 hH (by decide)
  have hIDone : exitCarry (aligned D 0 0).reverse 0=1 := by
    rw [hIDsixteen,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using bit_quot_sixteen (exitCarry H.reverse 0) hhbit
  have hLenDE := same_length D E 0 0 1 0
    (7+exitCarry (aligned D 0 0).reverse 0) 8 16 h56
  have hEne := right_nonempty D E hDne hLenDE
  have hEhead : E.headD 0=15 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    rw [hIDone,hIDsixteen,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head E [16] hEne,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨e,V,hEshape⟩ := List.exists_cons_of_ne_nil hEne
  have he15 : e=15 := by simpa only [hEshape,List.headD_cons] using hEhead
  have hEword : E=15::V := by simpa only [he15] using hEshape
  have hV : bounded V := fun y hy => hE y
    (by rw [hEword]; exact List.mem_cons_of_mem 15 hy)
  have hVr : exitCarry V.reverse 1=0 := by
    simpa only [hEword,List.tail_cons] using hEport
  have hVne : V≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hVr
    exact (by decide : ¬((1:Nat)=0)) hh
  have hTail56 : paddedScan H 1 0 (6+exitCarry H.reverse 0) 8=V++[16] := by
    have hh := h56
    rw [hIDsixteen,padded_scan_cons,hEword,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan H 1 0 ((16+exitCarry H.reverse 0)%10) 8=V++[16] at ht
    simpa only [bit_mod_sixteen (exitCarry H.reverse 0) hhbit] using ht
  let gu := u%10+(u+exitCarry Vd.reverse 0)%10
  let L := aligned Vd (u/10) 0
  have hHword : H=gu::L := by simp only [H,hUword,aligned_cons,Nat.add_zero,gu,L]
  have hL : bounded L := fun y hy => hH y
    (by rw [hHword]; exact List.mem_cons_of_mem gu hy)
  have hl := reverse_bit L 0 hL (by decide)
  have hHport : exitCarry H.reverse 0=(gu+exitCarry L.reverse 0)/10 := by
    rw [hHword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  obtain ⟨v,Vt,hVshape⟩ := List.exists_cons_of_ne_nil hVne
  have hVt : bounded Vt := fun y hy => hV y
    (by rw [hVshape]; exact List.mem_cons_of_mem v hy)
  have hvt := reverse_bit Vt 1 hVt (by decide)
  have hVq : (v+exitCarry Vt.reverse 1)/10=0 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry] using hVr
  have hCell56 : (gu+1)%10+6+(gu+exitCarry L.reverse 0)/10=v := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [hHport,hHword,padded_scan_cons,hVshape] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_assoc] using hh
  obtain ⟨_,_,hv9,hVtr⟩ := small_phase56_zero u (exitCarry Vd.reverse 0)
    (exitCarry L.reverse 0) v (exitCarry Vt.reverse 1)
    hUCases hvd hl hvt hUq hVq (by simpa only [gu] using hCell56)
  have hVword : V=9::Vt := by simpa only [hv9] using hVshape
  let M := aligned V 1 1
  have hIEeleven : aligned E 1 1=11::M := by
    simp only [hEword,aligned_cons,hVr,M,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hM : bounded M := fun y hy => hIE y
    (by rw [hIEeleven]; exact List.mem_cons_of_mem 11 hy)
  have hm := reverse_bit M 1 hM (by decide)
  have hIEone : exitCarry (aligned E 1 1).reverse 1=1 := by
    rw [hIEeleven,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using bit_quot_eleven (exitCarry M.reverse 1) hm
  have hLenEF := same_length E F 1 1 0 1
    (3+exitCarry (aligned E 1 1).reverse 1) 4 10 h58
  have hFne := right_nonempty E F hEne hLenEF
  have hFhead : F.headD 0=5 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    rw [hIEone,hIEeleven,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head F [10] hFne,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨f,W,hFshape⟩ := List.exists_cons_of_ne_nil hFne
  have hf5 : f=5 := by simpa only [hFshape,List.headD_cons] using hFhead
  have hFword : F=5::W := by simpa only [hf5] using hFshape
  have hW : bounded W := fun y hy => hF y
    (by rw [hFword]; exact List.mem_cons_of_mem 5 hy)
  have hVWlen : V.length=W.length := by
    simpa only [hEword,hFword,List.tail_cons] using
      tail_same_length E F hEne hFne hLenEF
  have hWne := right_nonempty V W hVne hVWlen
  have hWr : exitCarry W.reverse 1=1 := by
    simpa only [hFword,List.tail_cons] using hFport
  have hTail58 : paddedScan M 1 1 (1+exitCarry M.reverse 1) 4=W++[10] := by
    have hh := h58
    rw [hIEeleven,padded_scan_cons,hFword,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan M 1 1 ((11+exitCarry M.reverse 1)%10) 4=W++[10] at ht
    simpa only [bit_mod_eleven (exitCarry M.reverse 1) hm] using ht
  have hMnine : M=9::aligned Vt 1 1 := by
    simp only [M,hVword,aligned_cons,hVtr,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hWhead : W.headD 0≤2 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail58
    rw [hMnine,padded_scan_cons] at hh
    have he : 1+exitCarry M.reverse 1=W.headD 0 := by
      simpa only [hMnine,List.headD_cons,appended_head W [10] hWne,
        Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hh
    exact one_plus_bit_upper (exitCarry M.reverse 1) (W.headD 0) hm he
  have hWzero := small_head_reverse_zero W hW hWne (Nat.le_trans hWhead (by decide))
  exact (by decide : ¬((1:Nat)=0)) (hWr.symm.trans hWzero)

#print axioms phase54_fourteen_five_following_impossible
#print axioms phase54_fifteen_eight_following_impossible
end PhaseFiftyThreeFourteenFifteenTailCoupling
end UniformCapLeftTailDynamics
