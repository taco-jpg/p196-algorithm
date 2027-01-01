import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Two complete-map restrictions for the earlier third17 / head13 join.
The first keeps the literal state5 source and the phase52 terminal10.
The second excludes the correlated phase56/58 row 7,14,4 with its actual
following ports. Empty tails are resolved from states and full lengths.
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
namespace PhaseFiftyThreeTenTailCoupling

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

private theorem state_five_ten_cell (x s u : Nat)
    (hx : x≤18) (hs : s≤1) (hu : u≤1) (hLower : 5≤x+1)
    (hr : (x+s)/10=0)
    (he : ((x+1)%10+(x+s)%10)%10+7+
      (((x+1)%10+(x+s)%10+u)/10)=10) : x=5 ∧ s=1 := by
  have hxCases : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hxCases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr he <;> omega

private theorem zero_state_following_cell (x s u : Nat)
    (hx : x≤10) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=1) :
    ((x%10+(x+s)%10)+1)%10+2+
      ((x%10+(x+s)%10+u)/10)≤4 := by
  have hxCases : x=9 ∨ x=10 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hxCases with rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr ⊢ <;> omega

private theorem source_one_eleven_cell (x s u : Nat)
    (hx : x≤11) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=1) :
    ((x%10+(x+s)%10)+1)%10+5+
      ((x%10+(x+s)%10+u)/10)≤9 := by
  have hxCases : x=9 ∨ x=10 ∨ x=11 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hxCases with rfl|rfl|rfl <;>
    rcases hsCases with rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hr ⊢ <;> omega

private theorem small_positive_nine (x t : Nat)
    (hx : x≤9) (ht : t≤1) (hr : (x+t)/10=1) : x=9 ∧ t=1 := by omega

private theorem small_reverse_zero (x t : Nat)
    (hx : x≤4) (ht : t≤1) : (x+t)/10=0 := by omega

private theorem bit_mod_twelve (u : Nat) (hu : u≤1) :
    (12+u)%10=2+u := by omega

private theorem bit_mod_fifteen (u : Nat) (hu : u≤1) :
    (15+u)%10=5+u := by omega

private theorem bit_mod_ten (u : Nat) (hu : u≤1) :
    (10+u)%10=u := by omega

private theorem bit_quot_zero (u : Nat) (hu : u≤1) : (0+u)/10=0 := by omega

theorem state_five_phase52_ten_following_zero
    (A C : List Nat) (hA : bounded A) (hC : bounded C)
    (hImage : bounded (aligned A 1 1))
    (hState : Terminal16State (A++[16,16]) 5)
    (hReverse : exitCarry A.reverse 1=0)
    (hMap : paddedScan (aligned A 1 1) 0 1
      (7+exitCarry (aligned A 1 1).reverse 1) 4=C++[10])
    (hHead : C.headD 0=10) : exitCarry C.tail.reverse 1=0 := by
  have hAne : A≠[] := by
    intro hn
    have hh : (16:Nat)≤15 := by
      simpa only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds (A++[16,16]) 5 hState).2
    exact (by decide : ¬((16:Nat)≤15)) hh
  obtain ⟨a,T,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤18 := hA a (by rw [hAword]; exact List.mem_cons_self)
  have hT : bounded T := fun x hx => hA x
    (by rw [hAword]; exact List.mem_cons_of_mem a hx)
  have ht := reverse_bit T 1 hT (by decide)
  have hLower : 5≤a+1 := by
    simpa only [hAword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (A++[16,16]) 5 hState).1
  have hPort : (a+exitCarry T.reverse 1)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hReverse
  let g := (a+1)%10+(a+exitCarry T.reverse 1)%10
  let G := aligned T ((a+1)/10) 1
  have hImageWord : aligned A 1 1=g::G := by
    simp only [hAword,aligned_cons,g,G]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hx)
  have hu := reverse_bit G 1 hG (by decide)
  have hImagePort : exitCarry (aligned A 1 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hImageWord,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hCword : C=10::C.tail := head_word C 10 (by decide) hHead
  have he : g%10+7+(g+exitCarry G.reverse 1)/10=10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    rw [hImagePort,hImageWord,padded_scan_cons,hCword] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hCell := state_five_ten_cell a (exitCarry T.reverse 1)
    (exitCarry G.reverse 1) ha ht hu hLower hPort (by simpa only [g] using he)
  have ha5 := hCell.1
  have hTr := hCell.2
  have hTState : Terminal16State (T++[16,16]) 0 := by
    exact terminal16_normal_step (T++[16,16]) 5 5
      (by simpa only [hAword,ha5,List.cons_append] using hState)
      (by decide) (by decide)
  have hTne : T≠[] := by
    intro hn
    have hh : (16:Nat)≤10 := by
      simpa only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds (T++[16,16]) 0 hTState).2
    exact (by decide : ¬((16:Nat)≤10)) hh
  have hImage12 : aligned A 1 1=12::aligned T 0 1 := by
    rw [hAword,aligned_cons]
    simp only [ha5,hTr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hImageT : bounded (aligned T 0 1) := fun x hx => hImage x
    (by rw [hImage12]; exact List.mem_cons_of_mem 12 hx)
  have hImageTBit := reverse_bit (aligned T 0 1) 1 hImageT (by decide)
  have hCut : paddedScan (aligned T 0 1) 1 1
      (2+exitCarry (aligned T 0 1).reverse 1) 4=C.tail++[10] := by
    have hh := congrArg List.tail hMap
    rw [hImage12,padded_scan_cons,hCword] at hh
    have hm := bit_mod_twelve (exitCarry (aligned T 0 1).reverse 1) hImageTBit
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hm] using hh
  have hLen := same_length T C.tail 0 1 1 1
    (2+exitCarry (aligned T 0 1).reverse 1) 4 10 hCut
  have hCtne : C.tail≠[] := right_nonempty T C.tail hTne hLen
  obtain ⟨x,V,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hV : bounded V := fun y hy => hT y
    (by rw [hTword]; exact List.mem_cons_of_mem x hy)
  have hs := reverse_bit V 1 hV (by decide)
  have hx : x≤10 := by
    simpa only [hTword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (T++[16,16]) 0 hTState).2
  have hxr : (x+exitCarry V.reverse 1)/10=1 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let v := x%10+(x+exitCarry V.reverse 1)%10
  let M := aligned V (x/10) 1
  have hMword : aligned T 0 1=v::M := by
    simp only [hTword,aligned_cons,Nat.add_zero,v,M]
  have hM : bounded M := fun y hy => hImageT y
    (by rw [hMword]; exact List.mem_cons_of_mem v hy)
  have hMbit := reverse_bit M 1 hM (by decide)
  have hMport : exitCarry (aligned T 0 1).reverse 1=
      (v+exitCarry M.reverse 1)/10 := by
    rw [hMword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hOutput : (v+1)%10+2+(v+exitCarry M.reverse 1)/10=C.tail.headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut
    rw [hMport,hMword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head C.tail [10] hCtne,Nat.add_assoc] using hh
  have hBound : C.tail.headD 0≤4 := by
    rw [←hOutput]
    exact zero_state_following_cell x (exitCarry V.reverse 1)
      (exitCarry M.reverse 1) hx hs hMbit hxr
  obtain ⟨c,Z,hCtword⟩ := List.exists_cons_of_ne_nil hCtne
  have hCt : bounded C.tail := tail_bounded C hC
  have hZ : bounded Z := fun y hy => hCt y
    (by rw [hCtword]; exact List.mem_cons_of_mem c hy)
  have hZbit := reverse_bit Z 1 hZ (by decide)
  have hc : c≤4 := by simpa only [hCtword,List.headD_cons] using hBound
  have hz := small_reverse_zero c (exitCarry Z.reverse 1) hc hZbit
  simpa only [hCtword,List.reverse_cons,exit_append,exitCarry] using hz

theorem phase56_seven_phase58_four_impossible
    (D E F : List Nat)
    (hD : bounded D) (hE : bounded E) (hF : bounded F)
    (hImageD : bounded (aligned D 0 0))
    (hImageE : bounded (aligned E 1 1))
    (hStateD : Terminal16State (D++[10]) 6)
    (hDhead : D.headD 0=7) (hDport : exitCarry D.tail.reverse 0=1)
    (hEhead : E.headD 0=14) (hEport : exitCarry E.tail.reverse 1=1)
    (hFhead : F.headD 0=4) (hFport : exitCarry F.tail.reverse 1=1)
    (hMap56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16])
    (hMap58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10]) : False := by
  have hDword : D=7::D.tail := head_word D 7 (by decide) hDhead
  have hEword : E=14::E.tail := head_word E 14 (by decide) hEhead
  have hFword : F=4::F.tail := head_word F 4 (by decide) hFhead
  have hDt : bounded D.tail := tail_bounded D hD
  have hEt : bounded E.tail := tail_bounded E hE
  have hFt : bounded F.tail := tail_bounded F hF
  have hDtne : D.tail≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hDport
    exact (by decide : ¬((0:Nat)=1)) hh
  have hDtState : Terminal16State (D.tail++[10]) 1 := by
    exact terminal16_normal_step (D.tail++[10]) 6 7
      (by
        have hTransport : Terminal16State (D++[10]) 6=
            Terminal16State (7::(D.tail++[10])) 6 :=
          congrArg (fun W : List Nat => Terminal16State (W++[10]) 6) hDword
        exact Eq.mp hTransport hStateD)
      (by decide) (by decide)
  have hImage15 : aligned D 0 0=15::aligned D.tail 0 0 := by
    rw [hDword,aligned_cons]
    simp only [List.tail_cons,hDport,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded (aligned D.tail 0 0) := fun x hx => hImageD x
    (by rw [hImage15]; exact List.mem_cons_of_mem 15 hx)
  have hGbit := reverse_bit (aligned D.tail 0 0) 0 hG (by decide)
  have hCut56 : paddedScan (aligned D.tail 0 0) 1 0
      (5+exitCarry (aligned D.tail 0 0).reverse 0) 8=E.tail++[16] := by
    have hh := congrArg List.tail hMap56
    rw [hImage15,padded_scan_cons,hEword] at hh
    have hm := bit_mod_fifteen (exitCarry (aligned D.tail 0 0).reverse 0) hGbit
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hm] using hh
  have hLenDE := same_length D.tail E.tail 0 0 1 0
    (5+exitCarry (aligned D.tail 0 0).reverse 0) 8 16 hCut56
  have hEtne : E.tail≠[] := right_nonempty D.tail E.tail hDtne hLenDE
  obtain ⟨x,V,hDtword⟩ := List.exists_cons_of_ne_nil hDtne
  have hV : bounded V := fun a ha => hDt a
    (by rw [hDtword]; exact List.mem_cons_of_mem x ha)
  have hs := reverse_bit V 0 hV (by decide)
  have hx : x≤11 := by
    simpa only [hDtword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (D.tail++[10]) 1 hDtState).2
  have hxr : (x+exitCarry V.reverse 0)/10=1 := by
    simpa only [hDtword,List.reverse_cons,exit_append,exitCarry] using hDport
  let v := x%10+(x+exitCarry V.reverse 0)%10
  let M := aligned V (x/10) 0
  have hMword : aligned D.tail 0 0=v::M := by
    simp only [hDtword,aligned_cons,Nat.add_zero,v,M]
  have hM : bounded M := fun a ha => hG a
    (by rw [hMword]; exact List.mem_cons_of_mem v ha)
  have hMbit := reverse_bit M 0 hM (by decide)
  have hMport : exitCarry (aligned D.tail 0 0).reverse 0=
      (v+exitCarry M.reverse 0)/10 := by
    rw [hMword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hOutput : (v+1)%10+5+(v+exitCarry M.reverse 0)/10=E.tail.headD 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut56
    rw [hMport,hMword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head E.tail [16] hEtne,Nat.add_assoc] using hh
  have hBoundE : E.tail.headD 0≤9 := by
    rw [←hOutput]
    exact source_one_eleven_cell x (exitCarry V.reverse 0)
      (exitCarry M.reverse 0) hx hs hMbit hxr
  obtain ⟨e,Z,hEtword⟩ := List.exists_cons_of_ne_nil hEtne
  have hZ : bounded Z := fun a ha => hEt a
    (by rw [hEtword]; exact List.mem_cons_of_mem e ha)
  have hZbit := reverse_bit Z 1 hZ (by decide)
  have he : e≤9 := by simpa only [hEtword,List.headD_cons] using hBoundE
  have her : (e+exitCarry Z.reverse 1)/10=1 := by
    simpa only [hEtword,List.reverse_cons,exit_append,exitCarry] using hEport
  have hNine := small_positive_nine e (exitCarry Z.reverse 1) he hZbit her
  have hImage10 : aligned E 1 1=10::aligned E.tail 1 1 := by
    rw [hEword,aligned_cons]
    simp only [List.tail_cons,hEport,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded (aligned E.tail 1 1) := fun a ha => hImageE a
    (by rw [hImage10]; exact List.mem_cons_of_mem 10 ha)
  have hJbit := reverse_bit (aligned E.tail 1 1) 1 hJ (by decide)
  have hCut58 : paddedScan (aligned E.tail 1 1) 1 1
      (exitCarry (aligned E.tail 1 1).reverse 1) 4=F.tail++[10] := by
    have hh := congrArg List.tail hMap58
    rw [hImage10,padded_scan_cons,hFword] at hh
    have hm := bit_mod_ten (exitCarry (aligned E.tail 1 1).reverse 1) hJbit
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hm] using hh
  have hLenEF := same_length E.tail F.tail 1 1 1 1
    (exitCarry (aligned E.tail 1 1).reverse 1) 4 10 hCut58
  have hFtne : F.tail≠[] := right_nonempty E.tail F.tail hEtne hLenEF
  have hImage0 : aligned E.tail 1 1=0::aligned Z 1 1 := by
    rw [hEtword,aligned_cons]
    simp only [hNine.1,hNine.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hZImage : bounded (aligned Z 1 1) := fun a ha => hJ a
    (by rw [hImage0]; exact List.mem_cons_of_mem 0 ha)
  have hZImageBit := reverse_bit (aligned Z 1 1) 1 hZImage (by decide)
  have hJzero : exitCarry (aligned E.tail 1 1).reverse 1=0 := by
    rw [hImage0,List.reverse_cons,exit_append]
    change (0+exitCarry (aligned Z 1 1).reverse 1)/10=0
    exact bit_quot_zero _ hZImageBit
  have hFtHead : F.tail.headD 0=1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut58
    rw [hJzero,hImage0,padded_scan_cons] at hh
    have hh' : 1=F.tail.headD 0 := by
      simpa only [List.headD_cons,appended_head F.tail [10] hFtne,
        Nat.reduceAdd,Nat.reduceMod] using hh
    exact hh'.symm
  obtain ⟨f,L,hFtword⟩ := List.exists_cons_of_ne_nil hFtne
  have hL : bounded L := fun a ha => hFt a
    (by rw [hFtword]; exact List.mem_cons_of_mem f ha)
  have hLbit := reverse_bit L 1 hL (by decide)
  have hf1 : f=1 := by simpa only [hFtword,List.headD_cons] using hFtHead
  have hFzero : exitCarry F.tail.reverse 1=0 := by
    have hf : f≤4 := by simpa only [hf1] using (by decide : (1:Nat)≤4)
    have hh := small_reverse_zero f (exitCarry L.reverse 1) hf hLbit
    simpa only [hFtword,List.reverse_cons,exit_append,exitCarry] using hh
  exact (by decide : ¬((0:Nat)=1)) (hFzero.symm.trans hFport)

#print axioms state_five_phase52_ten_following_zero
#print axioms phase56_seven_phase58_four_impossible
end PhaseFiftyThreeTenTailCoupling
end UniformCapLeftTailDynamics
