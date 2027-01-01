import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh

/-! A further same-word consequence of the conditional double-high prefix
trace. The last-cell inversions retain the original prefix exits. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling ClosingSixDoubleHigh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem drop_bound (L : List Nat) (hL : bounded L) (hne : L≠[]) :
    bounded L.dropLast := by
  intro x hx
  apply hL x
  rw [opening_split_last L hne]
  exact List.mem_append_left _ hx

private theorem last_bound (L : List Nat) (hL : bounded L) (hne : L≠[]) :
    L.getLastD 0≤18 := by
  apply hL
  rw [opening_split_last L hne]
  simp

private theorem shifted_last (L : List Nat) (l h c p : Nat) (hne : L≠[]) :
    (List.zipWith (·+·) (digits L l++[c])
      (p::(digits L.reverse h).reverse)).getLastD 0 =
      c+(L.getLastD 0+h)%10 := by
  have hs := opening_split_last L hne
  have hhigh : digits L.reverse h =
      (L.getLastD 0+h)%10::
        digits L.dropLast.reverse ((L.getLastD 0+h)/10) := by
    have hsplit := congrArg (fun A : List Nat => digits A.reverse h) hs
    simpa [List.reverse_append,digits] using hsplit
  have he : (List.zipWith (·+·) (digits L l++[c])
      (p::(digits L.reverse h).reverse)).getLastD 0 =
      (List.zipWith (·+·) (digits L l++[c])
        (p::(digits L.reverse h).reverse)).reverse.headD 0 := by
    simp only [List.getLastD_eq_getLast?,List.headD_eq_head?_getD,List.head?_reverse]
  rw [he]
  rw [List.reverse_zipWith (by simp [digits_length])]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [hhigh]
  rfl

private theorem aligned_last (L : List Nat) (l h : Nat) (hne : L≠[]) :
    (N152CarrySeparation.NeutralRunInverse.aligned L l h).getLastD 0 =
      (L.getLastD 0+exitCarry L.dropLast l)%10+(L.getLastD 0+h)%10 := by
  have hs := opening_split_last L hne
  have he : N152CarrySeparation.NeutralRunInverse.aligned L l h =
      N152CarrySeparation.NeutralRunInverse.aligned L.dropLast l
        ((L.getLastD 0+h)/10)++
      [(L.getLastD 0+exitCarry L.dropLast l)%10+(L.getLastD 0+h)%10] := by
    have hsplit := congrArg
      (fun A : List Nat => N152CarrySeparation.NeutralRunInverse.aligned A l h) hs
    dsimp only at hsplit
    rw [aligned_append] at hsplit
    simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] using hsplit
  rw [he,List.getLastD_concat]

private theorem exit_one_last (L : List Nat) (l : Nat)
    (hl : l≤1) (hL : bounded L) (hne : L≠[]) (hout : exitCarry L l=1) :
    9≤L.getLastD 0 := by
  have hb := exit_bound L.dropLast l hl (drop_bound L hL hne)
  have hs := opening_split_last L hne
  have hq : (L.getLastD 0+exitCarry L.dropLast l)/10=1 := by
    rw [hs,exit_append] at hout
    exact hout
  omega

private def terminalPrefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[exitCarry U 0])
    ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

private theorem nine_factor (U : List Nat) (hU : bounded U) :
    ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0) =
      terminalPrefix U++[9] := by
  have ha : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hm : exitCarry U 0%10=exitCarry U 0 := Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[0]) 0=digits U 0++[exitCarry U 0] := by
    simp [digits_append,digits,hm]
  have hhi : (digits (U++[0]).reverse 0).reverse =
      (digits U.reverse 0).reverse++[0] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[0]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits U 0++[exitCarry U 0]).length =
      ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [9]) (l₂' := [0]) hlen
  unfold ninePrefix
  rw [hlo,hhi,hex]
  simpa only [terminalPrefix,List.append_assoc,List.cons_append,
    List.nil_append,List.append_nil,List.zipWith_cons_cons,
    List.zipWith_nil_left,Nat.add_zero] using hj

private theorem terminal_nine_scalar (u b : Nat) (hu : u≤17) (hb : b≤1)
    (h : 9≤(u+b)/10+u%10) : u=9 := by
  apply Classical.byContradiction
  intro hn
  have hc : u≤8 ∨ 10≤u := by omega
  rcases hc with hc|hc
  · have hq : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : u%10=u := Nat.mod_eq_of_lt (by omega)
    rw [hq,hr] at h
    omega
  · have hq : (u+b)/10=1 := by omega
    have hr : u%10=u-10 := by omega
    rw [hq,hr] at h
    omega

private theorem nine_port_last (U : List Nat) (hU : bounded U)
    (hne : U≠[]) (hlast : U.getLastD 0≤17)
    (hV : bounded (ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)))
    (hout : exitCarry
      (ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)) 1=1) :
    U.getLastD 0=9 := by
  let W := terminalPrefix U
  have hf := nine_factor U hU
  have hW : bounded W := by
    intro x hx
    apply hV x
    rw [hf]
    exact List.mem_append_left _ hx
  have hWne : W≠[] := by
    intro he
    have hh := congrArg List.length he
    simp [W,terminalPrefix,digits_length] at hh
  have hw := exit_bound W 1 (by decide) hW
  have hWexit : exitCarry W 1=1 := by
    rw [hf,exit_append] at hout
    change (9+exitCarry W 1)/10=1 at hout
    omega
  have hg := exit_one_last W 1 (by decide) hW hWne hWexit
  have he := shifted_last U 0 0 (exitCarry U 0) (1+exitCarry U.reverse 0) hne
  change W.getLastD 0=exitCarry U 0+U.getLastD 0%10 at he
  rw [he] at hg
  have hd := exit_bound U.dropLast 0 (by decide) (drop_bound U hU hne)
  have hq : exitCarry U 0=(U.getLastD 0+exitCarry U.dropLast 0)/10 := by
    have hsplit := congrArg (fun A : List Nat => exitCarry A 0)
      (opening_split_last U hne)
    simpa only [exit_append,exitCarry] using hsplit
  rw [hq] at hg
  exact terminal_nine_scalar (U.getLastD 0) (exitCarry U.dropLast 0) hlast hd hg

private theorem double_high_last_chain
    (D A C U V : List Nat)
    (hAD : A=N152CarrySeparation.NeutralRunInverse.aligned D 1 0)
    (hCA : C=phaseTwoPrefix A)
    (hUC : U=N152CarrySeparation.NeutralRunInverse.aligned C 1 0)
    (hVU : V=ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0))
    (hD : bounded D) (hA : bounded A) (hC : bounded C)
    (hU : bounded U) (hV : bounded V)
    (hDexit : exitCarry D 1=1) (hAexit : exitCarry A 0=1)
    (hAlast : A.getLastD 0≤17) (hClast : C.getLastD 0≤8)
    (hVexit : exitCarry V 1=1) :
    D.getLastD 0=16 ∧ exitCarry D.dropLast 1=1 := by
  have hAne : A≠[] := by
    intro he
    rw [he] at hAexit
    change 0=1 at hAexit
    omega
  have hDne : D≠[] := by
    intro he
    apply hAne
    simp [hAD,he,N152CarrySeparation.NeutralRunInverse.aligned,digits]
  have hCne : C≠[] := by
    intro he
    have hl := congrArg List.length he
    simp [hCA,phaseTwoPrefix,digits_length] at hl
  have hUne : U≠[] := by
    intro he
    have hlen : U.length=C.length := by
      rw [hUC]
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    have hz : C.length=0 := by simpa only [he,List.length_nil] using hlen.symm
    exact hCne (List.length_eq_zero_iff.mp hz)
  have hbC := exit_bound C.dropLast 1 (by decide) (drop_bound C hC hCne)
  have heU := aligned_last C 1 0 hCne
  rw [←hUC] at heU
  have hmC : C.getLastD 0%10=C.getLastD 0 := Nat.mod_eq_of_lt (by omega)
  have hmCb : (C.getLastD 0+exitCarry C.dropLast 1)%10=
      C.getLastD 0+exitCarry C.dropLast 1 := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.add_zero,hmC,hmCb] at heU
  have hUlast : U.getLastD 0≤17 := by omega
  have hU9 := nine_port_last U hU hUne hUlast
    (by rw [←hVU]; exact hV) (by rw [←hVU]; exact hVexit)
  have hC4 : C.getLastD 0=4 := by omega
  have hAge := exit_one_last A 0 (by decide) hA hAne hAexit
  have heC : C.getLastD 0=(A.getLastD 0+1)%10 := by
    rw [hCA]
    simpa only [phaseTwoPrefix,Nat.zero_add] using
      shifted_last A 0 1 0 (4+exitCarry A.reverse 1) hAne
  have hmA : (A.getLastD 0+1)%10=A.getLastD 0-9 := by omega
  have hA13 : A.getLastD 0=13 := by
    rw [hC4,hmA] at heC
    omega
  have hbD := exit_bound D.dropLast 1 (by decide) (drop_bound D hD hDne)
  have hxD := last_bound D hD hDne
  have hqD : (D.getLastD 0+exitCarry D.dropLast 1)/10=1 := by
    rw [opening_split_last D hDne,exit_append] at hDexit
    exact hDexit
  have heA : A.getLastD 0=
      (D.getLastD 0+exitCarry D.dropLast 1)%10+D.getLastD 0%10 := by
    rw [hAD]
    simpa only [Nat.add_zero] using aligned_last D 1 0 hDne
  have hsum : (D.getLastD 0+0)%10+
      (D.getLastD 0+exitCarry D.dropLast 1)%10=13 := by
    calc
      _ = (D.getLastD 0+exitCarry D.dropLast 1)%10+D.getLastD 0%10 := by
        rw [Nat.add_zero,Nat.add_comm]
      _ = A.getLastD 0 := heA.symm
      _ = 13 := hA13
  exact nonnine_cell_unique (D.getLastD 0) 16 0 (exitCarry D.dropLast 1) 1
    hxD (by decide) (by decide) hbD (by decide) hqD hsum
    (by rw [hsum]; decide)

private def sixPrefix (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[6+exitCarry B 1])
    ((3+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

private theorem opening_six_factor (B : List Nat) (hB : bounded B) :
    openingPrefix (B++[6])=sixPrefix B++[9] := by
  have ha : exitCarry B 1≤1 := exit_bound B 1 (by decide) hB
  have hq : (6+exitCarry B 1)/10=0 := by omega
  have hm : (6+exitCarry B 1)%10=6+exitCarry B 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (B++[6]) 1=digits B 1++[6+exitCarry B 1] := by
    simp [digits_append,digits,hm]
  have hhi : (digits (B++[6]).reverse 1).reverse =
      (digits B.reverse 0).reverse++[7] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (B++[6]) 1=0 := by
    simp [exit_append,exitCarry,hq]
  have hr : exitCarry (B++[6]).reverse 1=exitCarry B.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits B 1++[6+exitCarry B 1]).length =
      ((3+exitCarry B.reverse 0)::(digits B.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2]) (l₂' := [7]) hlen
  unfold openingPrefix
  rw [hlo,hhi,hex,hr]
  simpa only [sixPrefix,List.append_assoc,List.cons_append,
    List.nil_append,List.append_nil,List.zipWith_cons_cons,
    List.zipWith_nil_left,Nat.add_zero,Nat.reduceAdd] using hj

private theorem opening_preceding_nine (P : List Nat)
    (hP : bounded P) (hne : P≠[]) (hlast : P.getLastD 0=6)
    (hDlast : ((openingPrefix P).dropLast).getLastD 0=16) :
    ∃ X, P=X++[9,6] ∧ exitCarry X 1=1 := by
  let B := P.dropLast
  have hs : P=B++[6] := by
    have he := opening_split_last P hne
    rw [hlast] at he
    exact he
  have hB : bounded B := drop_bound P hP hne
  have hf : openingPrefix P=sixPrefix B++[9] := by
    rw [hs]
    exact opening_six_factor B hB
  have h16 : (sixPrefix B).getLastD 0=16 := by
    simpa only [hf,List.dropLast_append_cons,List.dropLast_single,List.append_nil] using hDlast
  have hBne : B≠[] := by
    intro he
    rw [he] at h16
    simp [sixPrefix,digits,exitCarry] at h16
  have ha := exit_bound B 1 (by decide) hB
  have hx := last_bound B hB hBne
  have hform : (sixPrefix B).getLastD 0=
      6+exitCarry B 1+B.getLastD 0%10 := by
    simpa only [sixPrefix,Nat.add_zero] using
      shifted_last B 1 0 (6+exitCarry B 1) (3+exitCarry B.reverse 0) hBne
  have hr : B.getLastD 0%10<10 := Nat.mod_lt _ (by decide)
  have ha1 : exitCarry B 1=1 := by omega
  have hx9 : B.getLastD 0=9 := by omega
  let X := B.dropLast
  have hBs : B=X++[9] := by
    have he := opening_split_last B hBne
    rw [hx9] at he
    exact he
  have hX : bounded X := drop_bound B hB hBne
  have hb := exit_bound X 1 (by decide) hX
  have hXexit : exitCarry X 1=1 := by
    rw [hBs,exit_append] at ha1
    change (9+exitCarry X 1)/10=1 at ha1
    omega
  refine ⟨X,?_,hXexit⟩
  rw [hs,hBs]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- The same double-high opening fixes two adjacent root-prefix cells.
The inlet in the conclusion is the true phase-zero low inlet one. -/
theorem returning_left_root_eight_fifth_six_twelve_double_high_root
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1)
    (hin2 : exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn=1) :
    ∃ X, P0=X++[9,6] ∧ exitCarry X 1=1 := by
  let D := (prefix5 (Q 1)).dropLast
  let A := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
  let C := phaseTwoPrefix A
  let U := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let V := ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)
  have ht := returning_left_root_eight_fifth_six_twelve_double_high
    Q h P0 hroot hin1 hin2
  rcases ht with ⟨hr6,hR,hDexit,hT,hAexit,hAlast,
    hrow3,hClast,_,_,hrow4,_,hrow5,hVexit⟩
  obtain ⟨S,_,_,_,_,_,hrow1,hP0,hRB⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hRimage : prefix5 (Q 1)=openingPrefix P0 := by
    rw [hrow1]
    simp only [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hD : bounded D := by
    intro x hx
    apply hRB x
    rw [←hRimage,hR]
    exact List.mem_append_left _ hx
  have hwidth : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hQ2 : 5≤(Q 2).length := by
    rw [returning_left_constant_width 0 Q h 2 (by decide)]
    exact hwidth
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  have hA : bounded A := by
    intro x hx
    apply h2.1 x
    rw [split_five (Q 2) hQ2,hT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  have hC : bounded C := by
    intro x hx
    apply h3.1 x
    rw [hrow3]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  have hU : bounded U := by
    intro x hx
    apply h4.1 x
    rw [hrow4]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  have hV : bounded V := by
    intro x hx
    apply h5.1 x
    rw [hrow5]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hlast := double_high_last_chain D A C U V rfl rfl rfl rfl
    hD hA hC hU hV hDexit hAexit hAlast hClast hVexit
  have hP0ne : P0≠[] := by
    intro he
    rw [he] at hr6
    change 0=6 at hr6
    omega
  have hDlast : ((openingPrefix P0).dropLast).getLastD 0=16 := by
    simpa only [D,hRimage] using hlast.1
  exact opening_preceding_nine P0 hP0 hP0ne hr6 hDlast

theorem checked_left_root_eight_fifth_six_twelve_double_high_root
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : (rowFn rows) 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 ((rowFn rows) 1)) (tableFrame 1).lowIn=1)
    (hin2 : exitCarry (prefix5 ((rowFn rows) 2)) (tableFrame 2).lowIn=1) :
    ∃ X, P0=X++[9,6] ∧ exitCarry X 1=1 :=
  returning_left_root_eight_fifth_six_twelve_double_high_root (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1 hin2

#print axioms returning_left_root_eight_fifth_six_twelve_double_high_root
#print axioms checked_left_root_eight_fifth_six_twelve_double_high_root
end UniformCapLeftTailDynamics
