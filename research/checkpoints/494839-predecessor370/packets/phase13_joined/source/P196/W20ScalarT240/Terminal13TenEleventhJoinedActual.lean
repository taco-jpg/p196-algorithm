import P196.W20ScalarT240.Terminal13TenEleventhJoinedAlgebra
import P196.W20ScalarT240.Terminal13TenFourteenNinthActual
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal13TenEleventhJoined
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

private theorem caps_extend (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240)
    (n : Nat) (hn : n<width) (p : List Nat)
    (entry : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have extended : (rows.getD t []).take (n+1)=p ++ [(rows.getD t []).getD n 0] := by
    rw [take_succ_getD _ n (by rw [ports.1]; exact hn),entry]
  have bound : (rows.getD t []).getD n 0≤18 := ports.2.2.1 _
    (List.mem_of_mem_take (by rw [extended]; simp))
  let x : Fin 19 := ⟨(rows.getD t []).getD n 0,Nat.lt_succ_of_le bound⟩
  exact ⟨x,rfl,extended⟩

theorem caps_phase20_high_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (q19 : (rows.getD (base+19) []).take 11=[6,7,9,11,12,8,13,10,8,8,9])
    (q20 : (rows.getD (base+20) []).take 11=[12,15,9,3,5,18,7,1,17,17,9])
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=1)
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=1) :
    False := by
  have edge19 := actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide))
  have edge20 := actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide))
  have next19 : (base+19+1)%240=base+20 := by omega
  have next20 : (base+20+1)%240=base+21 := by omega
  rw [next19] at edge19
  rw [next20] at edge20
  have pred20 : base+20-1=base+19 := by omega
  have edgeA : edgeB width (base+20-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    simpa only [pred20] using edge19
  have clockA : clock (base+20-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+20-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+20)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+20)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let lA : Fin 2 := ⟨leftLow (base+19) (cut (base+19)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowActualA : lowCarryAt (rows.getD (base+19) [])
      (leftLow (base+19) (cut (base+19))) 11=0 := by
    unfold lowCarryAt
    rw [q19]
    exact low19 lA
  have lowA : lowCarryAt (rows.getD (base+19) [])
      (leftLow (base+20-1) (cut (base+20-1))) 11=0 := by
    simpa only [pred20] using lowActualA
  have highA : highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+20-1)) 11=1 := by
    simpa only [pred20] using cut19
  let lB : Fin 2 := ⟨leftLow (base+20) (cut (base+20)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 11=1 := by
    unfold lowCarryAt
    rw [q20]
    exact low20 lB
  have portsB := edge_ports width (base+20) _ _ edge20
  have valueB : (rows.getD (base+20) []).getD 10 0=9 :=
    take_value _ _ 11 10 (by decide) q20
  have delayed : highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10=0 := by
    have digit := highDigitAt_eq (rows.getD (base+20) []) (scalarCarry (base+20)) 10
      (by rw [portsB.1]; omega)
    rw [valueB,cut20] at digit
    exact digit
  have highC : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+20+1)%240)) 10=1 := by
    simpa only [next20] using cut21
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edgeA edge20 clockA advanceA clockB advanceB 11 (by decide) hw11
    lowA highA lowB cut20 highC delayed

theorem caps_phase18_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,9])
    (q18 : (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,9])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=0)
    (cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=0) :
    False := by
  have edge17 := actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide))
  have edge18 := actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide))
  have next17 : (base+17+1)%240=base+18 := by omega
  have next18 : (base+18+1)%240=base+19 := by omega
  rw [next17] at edge17
  rw [next18] at edge18
  have pred18 : base+18-1=base+17 := by omega
  have edgeA : edgeB width (base+18-1) (rows.getD (base+17) [])
      (rows.getD (base+18) [])=true := by
    simpa only [pred18] using edge17
  have clockA : clock (base+18-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+18-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+18)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+18)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let lA : Fin 2 := ⟨leftLow (base+17) (cut (base+17)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowActualA : lowCarryAt (rows.getD (base+17) [])
      (leftLow (base+17) (cut (base+17))) 11=1 := by
    unfold lowCarryAt
    rw [q17]
    exact low17 lA
  have lowA : lowCarryAt (rows.getD (base+17) [])
      (leftLow (base+18-1) (cut (base+18-1))) 11=1 := by
    simpa only [pred18] using lowActualA
  have highA : highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+18-1)) 11=0 := by
    simpa only [pred18] using cut17
  let lB : Fin 2 := ⟨leftLow (base+18) (cut (base+18)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+18) [])
      (leftLow (base+18) (cut (base+18))) 11=0 := by
    unfold lowCarryAt
    rw [q18]
    exact low18 lB
  have portsB := edge_ports width (base+18) _ _ edge18
  have valueB : (rows.getD (base+18) []).getD 10 0=9 :=
    take_value _ _ 11 10 (by decide) q18
  have delayed : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10=9 := by
    have digit := highDigitAt_eq (rows.getD (base+18) []) (scalarCarry (base+18)) 10
      (by rw [portsB.1]; omega)
    rw [valueB,cut18] at digit
    exact digit
  have highC : highCarryAt (rows.getD (base+19) [])
      (scalarCarry ((base+18+1)%240)) 11=0 := by
    simpa only [next18] using cut19
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+18)
    (rows.getD (base+17) []) (rows.getD (base+18) []) (rows.getD (base+19) [])
    edgeA edge18 clockA advanceA clockB advanceB 11 (by decide) hw11
    lowA highA lowB cut18 highC delayed

structure OutActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+17) []).getD 10 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11
  q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,x.val]
  q18 : (rows.getD (base+18) []).take 11=out18 x a
  q19 : (rows.getD (base+19) []).take 11=out19 x a b
  q20 : (rows.getD (base+20) []).take 11=out20 x a b c
  q21 : (rows.getD (base+21) []).take 10=out21 x a b c d
  selected : OutProfile x.val a.val b.val c.val d.val
    ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
    ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10)
  surviving :
    (x.val=4 ∧ a.val=0 ∧ b.val=0 ∧
      (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,9]) ∨
    (x.val=8 ∧ a.val=1 ∧
      (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,18])
  cZero : c.val=0
  row19 : (rows.getD (base+19) []).take 11=[6,7,9,11,12,8,13,10,8,8,10]
  row20 : (rows.getD (base+20) []).take 11=[12,15,9,3,5,18,7,1,17,17,0]

theorem caps_out_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (entry17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,10])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1)
    (value21 : (rows.getD (base+21) []).getD 9 0=8)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=1) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, OutActualProfile rows base x a b c d := by
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+17)
    (phase_lt base 17 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) _ entry17
  have q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,x.val] :=
    extended
  obtain ⟨a,aa,out17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 11 (by decide) hw11 11 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11 := aa
  have q18 : (rows.getD (base+18) []).take 11=out18 x a := by
    change (rows.getD (base+18) []).take 11=
      (step 17 ((rows.getD (base+17) []).take 11) a.val).take 11 at out17
    change (rows.getD (base+18) []).take 11=
      (step 17 [10,7,6,8,16,16,8,10,17,10,x.val] a.val).take 11
    simpa only [q17] using out17
  obtain ⟨b,bb,out18actual⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 11 (by decide) hw11 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11 := bb
  have q19 : (rows.getD (base+19) []).take 11=out19 x a b := by
    change (rows.getD (base+19) []).take 11=
      (step 18 ((rows.getD (base+18) []).take 11) b.val).take 11 at out18actual
    change (rows.getD (base+19) []).take 11=(step 18 (out18 x a) b.val).take 11
    simpa only [q18] using out18actual
  obtain ⟨c,cc,out19actual⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 11 (by decide) hw11 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11 := cc
  have q20 : (rows.getD (base+20) []).take 11=out20 x a b c := by
    change (rows.getD (base+20) []).take 11=
      (step 19 ((rows.getD (base+19) []).take 11) c.val).take 11 at out19actual
    change (rows.getD (base+20) []).take 11=(step 19 (out19 x a b) c.val).take 11
    simpa only [q19] using out19actual
  obtain ⟨d,dd,out20actual⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 11 (by decide) hw11 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11 := dd
  have q21 : (rows.getD (base+21) []).take 10=out21 x a b c d := by
    change (rows.getD (base+21) []).take 10=
      (step 20 ((rows.getD (base+20) []).take 11) d.val).take 10 at out20actual
    change (rows.getD (base+21) []).take 10=(step 20 (out20 x a b c) d.val).take 10
    simpa only [q20] using out20actual
  have gate17 := actual_gate width rows hc (base+17) 10
    (phase_lt base 17 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    x.val a.val 0 xval.symm acut.symm cut17
  have actual19 := take_value _ _ 11 10 (by decide) q19
  have gate19 := actual_gate width rows hc (base+19) 10
    (phase_lt base 19 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    _ c.val 1 actual19 ccut.symm cut19
  have actual21 := take_value _ _ 10 9 (by decide) q21
  have chosen := out_certificate x a b c d gate17 gate19 (actual21.symm.trans value21)
  have selected : OutProfile x.val a.val b.val c.val d.val
      ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
      ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10) := by
    simpa only [q18,q19,q20,q21] using chosen
  rcases selected with dead | low
  · obtain ⟨hcOne,hdOne,h19,h20⟩ := dead
    exact False.elim (caps_phase20_high_dead_excluded width rows hc base hb hw11
      h19 h20 (ccut.symm.trans hcOne) (dcut.symm.trans hdOne) cut21)
  · obtain ⟨hcZero,sources,h19,h20,h21⟩ := low
    have surviving :
        (x.val=4 ∧ a.val=0 ∧ b.val=0 ∧
          (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,9]) ∨
        (x.val=8 ∧ a.val=1 ∧
          (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,18]) := by
      rcases sources with four | nine | eight
      · exact Or.inl four
      · obtain ⟨hx,ha,hb18,h18⟩ := nine
        have q17nine : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,9] := by
          simpa only [hx] using q17
        exact False.elim (caps_phase18_low_dead_excluded width rows hc base hb hw11
          q17nine h18 (acut.symm.trans ha) (bcut.symm.trans hb18) (ccut.symm.trans hcZero))
      · exact Or.inr eight
    exact ⟨x,a,b,c,d,{
      xval := xval
      acut := acut
      bcut := bcut
      ccut := ccut
      dcut := dcut
      q17 := q17
      q18 := q18
      q19 := q19
      q20 := q20
      q21 := q21
      selected := Or.inr ⟨hcZero,sources,h19,h20,h21⟩
      surviving := surviving
      cZero := hcZero
      row19 := h19
      row20 := h20 }⟩

structure IncomingActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (u : Fin 19) (b : Fin 2) (v : Fin 19) (c d : Fin 2) : Prop where
  uval : u.val=(rows.getD (base+14) []).getD 11 0
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12
  vval : v.val=(rows.getD (base+15) []).getD 11 0
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12
  q14 : (rows.getD (base+14) []).take 12=[17,12,12,16,15,3,0,5,13,13,7+9*i.val,u.val]
  q15raw : (rows.getD (base+15) []).take 12=incoming15 i u b
  q15 : (rows.getD (base+15) []).take 12=[8,11,6,10,13,9,3,5,9,8,11,v.val]
  q16 : (rows.getD (base+16) []).take 12=tail16 v c
  q17 : (rows.getD (base+17) []).take 11=tail17 v c d
  vSeven : v.val=7
  cZero : c.val=0
  row15 : (rows.getD (base+15) []).take 12=[8,11,6,10,13,9,3,5,9,8,11,7]
  row16 : (rows.getD (base+16) []).take 12=[17,2,14,1,7,9,7,10,18,17,2,15]
  row17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,8]
  eleventh17 : (rows.getD (base+17) []).getD 10 0=8

theorem caps_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (i : Fin 2)
    (entry14 : (rows.getD (base+14) []).take 11=[17,12,12,16,15,3,0,5,13,13,7+9*i.val])
    (entry15 : (rows.getD (base+15) []).take 11=[8,11,6,10,13,9,3,5,9,8,11])
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0)
    (values17 : (rows.getD (base+17) []).getD 10 0=4 ∨
      (rows.getD (base+17) []).getD 10 0=8) :
    ∃ u : Fin 19, ∃ b : Fin 2, ∃ v : Fin 19, ∃ c d : Fin 2,
      IncomingActualProfile rows base i u b v c d := by
  obtain ⟨u,uval,extended14⟩ := caps_extend width rows hc (base+14)
    (phase_lt base 14 hb (by decide)) 11
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) _ entry14
  have q14 : (rows.getD (base+14) []).take 12=[17,12,12,16,15,3,0,5,13,13,7+9*i.val,u.val] :=
    extended14
  obtain ⟨b,bb,out14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 12 (by decide) hw12 12 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12 := bb
  have q15raw : (rows.getD (base+15) []).take 12=incoming15 i u b := by
    change (rows.getD (base+15) []).take 12=
      (step 14 ((rows.getD (base+14) []).take 12) b.val).take 12 at out14
    change (rows.getD (base+15) []).take 12=
      (step 14 [17,12,12,16,15,3,0,5,13,13,7+9*i.val,u.val] b.val).take 12
    simpa only [q14] using out14
  have actual15 := take_value _ _ 12 11 (by decide) q15raw
  have lower15 : 6≤(rows.getD (base+15) []).getD 11 0 := by
    rw [actual15]
    exact incoming_lower i u b
  obtain ⟨v,vval,extended15⟩ := caps_extend width rows hc (base+15)
    (phase_lt base 15 hb (by decide)) 11
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) _ entry15
  have q15 : (rows.getD (base+15) []).take 12=[8,11,6,10,13,9,3,5,9,8,11,v.val] :=
    extended15
  obtain ⟨c,cc,out15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 12 (by decide) hw12 12 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12 := cc
  have q16 : (rows.getD (base+16) []).take 12=tail16 v c := by
    change (rows.getD (base+16) []).take 12=
      (step 15 ((rows.getD (base+15) []).take 12) c.val).take 12 at out15
    change (rows.getD (base+16) []).take 12=
      (step 15 [8,11,6,10,13,9,3,5,9,8,11,v.val] c.val).take 12
    simpa only [q15] using out15
  obtain ⟨d,dd,out16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 12 (by decide) hw12 11 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12 := dd
  have q17 : (rows.getD (base+17) []).take 11=tail17 v c d := by
    change (rows.getD (base+17) []).take 11=
      (step 16 ((rows.getD (base+16) []).take 12) d.val).take 11 at out16
    change (rows.getD (base+17) []).take 11=(step 16 (tail16 v c) d.val).take 11
    simpa only [q16] using out16
  have lower : 6≤v.val := by
    rw [vval]
    exact lower15
  have gate15 := actual_gate width rows hc (base+15) 11
    (phase_lt base 15 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 11<12) hw12)
    v.val c.val 0 vval.symm ccut.symm cut15
  have actual17 := take_value _ _ 11 10 (by decide) q17
  have target17 : (tail17 v c d).getD 10 0=4 ∨ (tail17 v c d).getD 10 0=8 := by
    simpa only [actual17] using values17
  have chosen := tail_certificate v c d lower gate15 target17
  have row17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,8] :=
    q17.trans chosen.2.2.2
  have eleventh17 : (rows.getD (base+17) []).getD 10 0=8 :=
    take_value _ _ 11 10 (by decide) row17
  exact ⟨u,b,v,c,d,{
    uval := uval
    bcut := bcut
    vval := vval
    ccut := ccut
    dcut := dcut
    q14 := q14
    q15raw := q15raw
    q15 := q15
    q16 := q16
    q17 := q17
    vSeven := chosen.1
    cZero := chosen.2.1
    row15 := by simpa only [chosen.1] using q15
    row16 := q16.trans chosen.2.2.1
    row17 := row17
    eleventh17 := eleventh17 }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13TenFourteenNinth.OriginalProfile rows base k11
  outgoing : ∃ x : Fin 19, ∃ a b c d : Fin 2, OutActualProfile rows base x a b c d
  incoming : ∃ i : Fin 2, ∃ u : Fin 19, ∃ b : Fin 2, ∃ v : Fin 19, ∃ c d : Fin 2,
    (rows.getD (base+13) []).getD 10 0=13+5*i.val ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1-i.val ∧
    IncomingActualProfile rows base i u b v c d
  eleventh17 : (rows.getD (base+17) []).getD 10 0=8
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=0
  cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0
  q15 : (rows.getD (base+15) []).take 12=[8,11,6,10,13,9,3,5,9,8,11,7]
  q16 : (rows.getD (base+16) []).take 12=[17,2,14,1,7,9,7,10,18,17,2,15]
  q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,8]
  q18 : (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,18]
  q19 : (rows.getD (base+19) []).take 11=[6,7,9,11,12,8,13,10,8,8,10]
  q20 : (rows.getD (base+20) []).take 11=[12,15,9,3,5,18,7,1,17,17,0]

theorem caps_original_ten_eleventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13TenFourteenNinth.caps_original_ten_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have value21 : (rows.getD (base+21) []).getD 9 0=8 :=
    take_value _ _ 10 9 (by decide) prior.q21
  obtain ⟨x,a17,b18,c19,d20,outgoing⟩ := caps_out_profile
    width rows hc base hb (Nat.le_trans (by decide : 11≤12) hw)
    prior.q17 prior.cut17 prior.cut19 value21 prior.cut21
  have values17 : (rows.getD (base+17) []).getD 10 0=4 ∨
      (rows.getD (base+17) []).getD 10 0=8 := by
    rcases outgoing.surviving with four | eight
    · exact Or.inl (outgoing.xval.symm.trans four.1)
    · exact Or.inr (outgoing.xval.symm.trans eight.1)
  obtain ⟨y,A13,B14,C15,D16,E17,oldEarly⟩ := prior.prior.early
  have earlyPorts := early_low y.val A13.val C15.val E17.val
    _ _ _ _ oldEarly.selected (oldEarly.ecut.trans prior.cut17)
  have cut15eleven : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0 :=
    oldEarly.ccut.symm.trans earlyPorts.1
  obtain ⟨i,entry14,sourceY,sourceA⟩ :
      ∃ i : Fin 2,
        (rows.getD (base+14) []).take 11=[17,12,12,16,15,3,0,5,13,13,7+9*i.val] ∧
        (rows.getD (base+13) []).getD 10 0=13+5*i.val ∧
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1-i.val := by
    rcases earlyPorts.2.2.2 with low | high
    · exact ⟨0,low.2.2,oldEarly.yval.symm.trans low.1,oldEarly.acut.symm.trans low.2.1⟩
    · exact ⟨1,high.2.2,oldEarly.yval.symm.trans high.1,oldEarly.acut.symm.trans high.2.1⟩
  obtain ⟨u,b14,v,c15,d16,incoming⟩ := caps_incoming_profile
    width rows hc base hb hw i entry14 earlyPorts.2.1 cut15eleven values17
  have xEight : x.val=8 := outgoing.xval.trans incoming.eleventh17
  have source18 : a17.val=1 ∧
      (rows.getD (base+18) []).take 11=[1,15,12,17,13,13,18,1,16,1,18] := by
    rcases outgoing.surviving with four | eight
    · have contradiction := four.1.symm.trans xEight
      omega
    · exact eight.2
  exact ⟨hw,{
    prior := prior
    outgoing := ⟨x,a17,b18,c19,d20,outgoing⟩
    incoming := ⟨i,u,b14,v,c15,d16,sourceY,sourceA,incoming⟩
    eleventh17 := incoming.eleventh17
    cut17 := outgoing.acut.symm.trans source18.1
    cut19 := outgoing.ccut.symm.trans outgoing.cZero
    cut15 := incoming.ccut.symm.trans incoming.cZero
    q15 := incoming.row15
    q16 := incoming.row16
    q17 := incoming.row17
    q18 := source18.2
    q19 := outgoing.row19
    q20 := outgoing.row20 }⟩

theorem caps_original_ten_eleventh_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    (rows.getD (base+17) []).getD 10 0=8 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=0 ∧
    (rows.getD (base+15) []).getD 11 0=7 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0 := by
  have complete := caps_original_ten_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have p := complete.2
  have value15 : (rows.getD (base+15) []).getD 11 0=7 :=
    take_value _ _ 12 11 (by decide) p.q15
  exact ⟨p.eleventh17,p.cut17,p.cut19,value15,p.cut15⟩

#print axioms caps_phase20_high_dead_excluded
#print axioms caps_phase18_low_dead_excluded
#print axioms caps_out_profile
#print axioms caps_incoming_profile
#print axioms caps_original_ten_eleventh_profile
#print axioms caps_original_ten_eleventh_ports
end W20ScalarT240.Terminal13TenEleventhJoined
