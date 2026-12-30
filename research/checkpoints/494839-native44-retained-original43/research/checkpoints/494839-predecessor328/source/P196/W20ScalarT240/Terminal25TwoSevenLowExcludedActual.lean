import P196.W20ScalarT240.Terminal25TwoSevenLowExcludedAlgebra
import P196.W20ScalarT240.Terminal21EightReturnCarryActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal25TwoSevenLowExcluded
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤33) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          exact congrArg (fun p : List Nat => z::p)
            (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem range_of_three (v : Nat) (hv : v=14 ∨ v=15 ∨ v=16) :
    14≤v ∧ v≤16 := by
  rcases hv with rfl | rfl | rfl <;> decide

private theorem rebase_three (v : Nat) (lower : 14≤v) (upper : v≤16) :
    v-14<3 ∧ v=14+(v-14) := by omega

private theorem two_from_seven (v z : Nat) (value : v=5+z) (seven : v=7) :
    z=2 := by omega

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase24_six_nine_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q24 : (rows.getD (base+24) []).take 8=[14,3,18,10,9,10,6,9])
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8=1) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=0 := by
  obtain ⟨prev,next23,next24,lt23,lt24,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+23) lt23
  have edgeA : edgeB width ((base+24)-1) (rows.getD (base+23) [])
      (rows.getD (base+24) [])=true := by
    simpa only [prev,next23] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+24) lt24
  have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
      (rows.getD (base+25) [])=true := by
    simpa only [next24] using edgeB0
  have lo : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 8=0 := by
    change (norm ((rows.getD (base+24) []).take 8)
      (leftLow (base+24) (cut (base+24)))).2=0
    rw [q24]
    exact low_prefix_exit _ (leftLow_le_one _ _)
  have ports24 := edge_ports width (base+24) _ _ edgeB'
  have value24 : (rows.getD (base+24) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q24
  have prevB : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=0 := by
    rw [highDigitAt_eq _ _ 7 (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)]
    change ((rows.getD (base+24) []).getD 7 0+
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8)%10=0
    rw [value24,cut24]
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have bounded := ports25.2.2.2.2.1 7
  by_cases low : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=0
  · exact low
  · have high : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1 := by omega
    have nextCut : highCarryAt (rows.getD (base+25) [])
        (scalarCarry ((base+24+1)%240)) (8-1)=1 := by
      simpa only [next24] using high
    exact False.elim (MovingColumnTrap.moving_no_trap width (base+24)
      (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
      edgeA edgeB' clockA advanceA clockB advanceB
      8 (by decide) hw8 lo cut24 nextCut prevB)

structure UpstreamProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+21) []).getD 7 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x.val]
  q22 : (rows.getD (base+22) []).take 8=Terminal21EightReturnCarry.row22 x a
  q23 : (rows.getD (base+23) []).take 8=Terminal21EightReturnCarry.row23 x a b
  q24 : (rows.getD (base+24) []).take 8=Terminal21EightReturnCarry.row24 x a b c
  q25 : (rows.getD (base+25) []).take 7=Terminal21EightReturnCarry.row25 x a b c d
  selected : UpSelection ((rows.getD (base+25) []).getD 6 0) d.val
    ((rows.getD (base+24) []).take 8)

private theorem upstream_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (k11 : Fin 2)
    (prior : Terminal17EightTenNinthReturn.OriginalProfile rows base k11)
    (hsix : (rows.getD (base+25) []).getD 5 0=7) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, UpstreamProfile rows base x a b c d := by
  obtain ⟨n,A,B,C,D,E,F,G,H,returned⟩ := prior.2
  have entry21 : (rows.getD (base+21) []).take 7=[9,5,13,8,14,16,8] := by
    rcases returned.selected with eight | nine
    · simpa only [List.take_take] using eight.1
    · have zero25 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] := by
        simpa only [List.take_take] using nine.2
      have value := take_value _ _ 6 5 (by decide) zero25
      change (rows.getD (base+25) []).getD 5 0=0 at value
      exact False.elim ((by decide : (0 : Nat)≠7) (value.symm.trans hsix))
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let x0 := (rows.getD (base+21) []).getD 7 0
  have raw21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x0] := by
    rw [take_succ_getD _ 7
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8),entry21]
    rfl
  have xb : x0≤18 := ports21.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw21]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+21) []).getD 7 0 := rfl
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x.val] := raw21
  have same21 : Terminal17EightTenNinthReturn.row21 n A B C D=
      [9,5,13,8,14,16,8,x.val] := returned.q21.symm.trans q21
  have q22 : (rows.getD (base+22) []).take 8=Terminal21EightReturnCarry.row22 x E := by
    simpa only [Terminal17EightTenNinthReturn.row22,same21,Terminal21EightReturnCarry.row22]
      using returned.q22
  have same22 : Terminal17EightTenNinthReturn.row22 n A B C D E=
      Terminal21EightReturnCarry.row22 x E := returned.q22.symm.trans q22
  have q23 : (rows.getD (base+23) []).take 8=Terminal21EightReturnCarry.row23 x E F := by
    simpa only [Terminal17EightTenNinthReturn.row23,same22,Terminal21EightReturnCarry.row23]
      using returned.q23
  have same23 : Terminal17EightTenNinthReturn.row23 n A B C D E F=
      Terminal21EightReturnCarry.row23 x E F := returned.q23.symm.trans q23
  have q24 : (rows.getD (base+24) []).take 8=Terminal21EightReturnCarry.row24 x E F G := by
    simpa only [Terminal17EightTenNinthReturn.row24,same23,Terminal21EightReturnCarry.row24]
      using returned.q24
  have same24 : Terminal17EightTenNinthReturn.row24 n A B C D E F G=
      Terminal21EightReturnCarry.row24 x E F G := returned.q24.symm.trans q24
  have q25 : (rows.getD (base+25) []).take 7=Terminal21EightReturnCarry.row25 x E F G H := by
    simpa only [Terminal17EightTenNinthReturn.row25,same24,Terminal21EightReturnCarry.row25]
      using returned.q25
  have sixout : (Terminal21EightReturnCarry.row25 x E F G H).getD 5 0=7 :=
    (take_value _ _ 7 5 (by decide) q25).symm.trans hsix
  have actual_y := take_value _ _ 7 6 (by decide) q25
  have selected : UpSelection ((rows.getD (base+25) []).getD 6 0) H.val
      ((rows.getD (base+24) []).take 8) := by
    rw [actual_y,q24]
    exact upstream_selection x E F G H sixout
  exact ⟨x,E,F,G,H,{
    xval := xval,acut := returned.ecut,bcut := returned.fcut,ccut := returned.gcut,
    dcut := returned.hcut,q21 := q21,q22 := q22,q23 := q23,q24 := q24,q25 := q25,
    selected := selected }⟩

structure DownstreamProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 3) (a b c d e f : Fin 2) : Prop where
  yval : (rows.getD (base+25) []).getD 6 0=14+y.val
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,14+y.val]
  q26 : (rows.getD (base+26) []).take 7=row26 y a
  q27 : (rows.getD (base+27) []).take 7=row27 y a b
  q28 : (rows.getD (base+28) []).take 7=row28 y a b c
  q29 : (rows.getD (base+29) []).take 6=row29 y a b c d
  q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e
  selected : DownSelection y.val a.val c.val e.val f.val

theorem caps_phase25_two_seven_downstream
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7])
    (hy : (rows.getD (base+25) []).getD 6 0=14 ∨
      (rows.getD (base+25) []).getD 6 0=15 ∨ (rows.getD (base+25) []).getD 6 0=16)
    (high27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=1)
    (low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    ∃ y : Fin 3, ∃ a b c d e f : Fin 2, DownstreamProfile rows base y a b c d e f := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  let v := (rows.getD (base+25) []).getD 6 0
  have bounds : 14≤v ∧ v≤16 := range_of_three v hy
  have rebased := rebase_three v bounds.1 bounds.2
  let y : Fin 3 := ⟨v-14,rebased.1⟩
  have yval : (rows.getD (base+25) []).getD 6 0=14+y.val := rebased.2
  have q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,14+y.val] := by
    rw [take_succ_getD _ 6
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8),hentry,yval]
    rfl
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := aa
  have q26 : (rows.getD (base+26) []).take 7=row26 y a := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a.val).take 7 at forward25
    simpa only [q25,row26] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7 := bb
  have q27 : (rows.getD (base+27) []).take 7=row27 y a b := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b.val).take 7 at forward26
    simpa only [q26,row27] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7 := cc
  have q28 : (rows.getD (base+28) []).take 7=row28 y a b c := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c.val).take 7 at forward27
    simpa only [q27,row28] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7 := dd
  have q29 : (rows.getD (base+29) []).take 6=row29 y a b c d := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d.val).take 6 at forward28
    simpa only [q28,row29] using forward28
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := ee
  have q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) e.val).take 6 at forward29
    simpa only [q29,row30] using forward29
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_lt base 27 hb (by decide)))
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have ports30 := edge_ports width (base+30) _ _
    (actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide)))
  let f : Fin 2 := ⟨highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6,
    Nat.lt_succ_of_le (ports30.2.2.2.2.1 6)⟩
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := rfl
  have value27 := take_value _ _ 7 6 (by decide) q27
  have value29 := take_value _ _ 6 5 (by decide) q29
  have value30 := take_value _ _ 6 5 (by decide) q30
  have rec27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=
      ((row27 y a b).getD 6 0+c.val)/10 := by
    simpa only [value27,ccut] using
      highCarryAt_eq (rows.getD (base+27) []) (scalarCarry (base+27)) 6
        (by rw [ports27.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8)
  have rec29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=
      ((row29 y a b c d).getD 5 0+e.val)/10 := by
    simpa only [value29,ecut] using
      highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 5
        (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 5<8) hw8)
  have rec30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=
      ((row30 y a b c d e).getD 5 0+f.val)/10 := by
    simpa only [value30,fcut] using
      highCarryAt_eq (rows.getD (base+30) []) (scalarCarry (base+30)) 5
        (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 5<8) hw8)
  have selected := downstream_selection y a b c d e f
    (rec27.symm.trans high27) (rec29.symm.trans low29) (rec30.symm.trans low30)
  exact ⟨y,a,b,c,d,e,f,{
    yval := yval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,ecut := ecut,fcut := fcut,
    q25 := q25,q26 := q26,q27 := q27,q28 := q28,q29 := q29,q30 := q30,selected := selected }⟩

theorem caps_return_seven_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (k11 : Fin 2)
    (prior : Terminal17EightTenNinthReturn.OriginalProfile rows base k11)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7])
    (high27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=1)
    (low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    False := by
  have hsix : (rows.getD (base+25) []).getD 5 0=7 := take_value _ _ 6 5 (by decide) hentry
  obtain ⟨x,A,B,C,D,up⟩ := upstream_of_return width rows hc base hb hw8 k11 prior hsix
  obtain ⟨y,a,b,c,d,e,f,down⟩ := caps_phase25_two_seven_downstream
    width rows hc base hb hw8 hentry up.selected.1 high27 low29 low30
  have actual16 : (rows.getD (base+25) []).getD 6 0=16 :=
    down.yval.trans (congrArg (fun n : Nat => 14+n) down.selected.1)
  have forced := up.selected.2 actual16
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8=1 :=
    up.dcut.symm.trans forced.1
  have cut25zero := caps_phase24_six_nine_cut_zero width rows hc base hb hw8 forced.2 cut24
  have cut25one : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1 :=
    down.acut.symm.trans down.selected.2.1
  exact (by decide : (0 : Nat)≠1) (cut25zero.symm.trans cut25one)

structure MiddleFinalProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 3) (a b c d : Fin 2) : Prop where
  prior : Terminal21EightReturnCarry.MiddleCarryProfile rows base z a b c d
  low27six : c.val=0
  selected : FinalMiddleSelection z.val ((rows.getD (base+29) []).getD 4 0)

structure OriginalFinalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal21EightReturnCarry.OriginalCarryProfile rows base k11
  middle : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2, MiddleFinalProfile rows base z a b c d

theorem caps_low11_phase13_twelve_six_final_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalFinalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal21EightReturnCarry.caps_low11_phase13_twelve_six_carry_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤11) hw
  refine ⟨hw,{prior := prior,middle := ?_}⟩
  rcases prior.middle with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have blocked : z.val=2 → c.val=1 → False := by
      intro hz high
      have picked := seven_high_fifth z.val c.val _ p.selected hz high
      have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7] := by
        simpa only [hz] using p.prior.q25
      have high27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=1 :=
        p.prior.ccut.symm.trans high
      have low := p.prior.low_branch (Or.inr picked)
      exact caps_return_seven_low_excluded width rows hc base hb hw8 k11 prior.prior.1
        q25 high27 low.2.1 low.2.2.1
    have chosen := final_middle z.val c.val _ p.selected blocked
    exact Or.inr ⟨z,a,b,c,d,{prior := p,low27six := chosen.1,selected := chosen.2}⟩

theorem caps_low11_phase13_twelve_six_seven_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 ∧
    (rows.getD (base+29) []).getD 4 0=8 ∧
    (rows.getD (base+33) []).take 4=[10,1,2,11] := by
  obtain ⟨_hw,profile⟩ := caps_low11_phase13_twelve_six_final_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases profile.middle with zero | middle
  · have value := take_value _ _ 6 5 (by decide) zero
    change (rows.getD (base+25) []).getD 5 0=0 at value
    exact False.elim ((by decide : (0 : Nat)≠7) (value.symm.trans hsix25))
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have value := take_value _ _ 6 5 (by decide) p.prior.prior.q25
    change (rows.getD (base+25) []).getD 5 0=5+z.val at value
    have hz : z.val=2 := two_from_seven _ _ value hsix25
    have chosen := final_seven z.val _ p.selected hz
    have high := p.prior.prior.high_branch chosen
    exact ⟨p.prior.prior.acut.symm.trans p.prior.high25six,
      p.prior.prior.ccut.symm.trans p.low27six,high.1,chosen,high.2.1⟩

#print axioms caps_phase24_six_nine_cut_zero
#print axioms caps_phase25_two_seven_downstream
#print axioms caps_return_seven_low_excluded
#print axioms caps_low11_phase13_twelve_six_final_profile
#print axioms caps_low11_phase13_twelve_six_seven_ports
end W20ScalarT240.Terminal25TwoSevenLowExcluded
