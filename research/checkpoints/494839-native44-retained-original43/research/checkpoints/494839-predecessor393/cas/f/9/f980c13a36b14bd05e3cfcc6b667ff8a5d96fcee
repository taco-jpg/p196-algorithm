import P196.W20ScalarT240.Terminal25TwoSevenHighProfileAlgebra
import P196.W20ScalarT240.Terminal25TwoSevenLowExcludedActual
import P196.W20ScalarT240.Terminal13LowSevenNine
import P196.W20ScalarT240.Terminal37HighFourthFutureActual

namespace W20ScalarT240.Terminal25TwoSevenHighProfile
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

private theorem upstream_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (k11 : Fin 2)
    (prior : Terminal17EightTenNinthReturn.OriginalProfile rows base k11)
    (hsix : (rows.getD (base+25) []).getD 5 0=7) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, Terminal25TwoSevenLowExcluded.UpstreamProfile rows base x a b c d := by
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
  have selected : Terminal25TwoSevenLowExcluded.UpSelection ((rows.getD (base+25) []).getD 6 0) H.val
      ((rows.getD (base+24) []).take 8) := by
    rw [actual_y,q24]
    exact Terminal25TwoSevenLowExcluded.upstream_selection x E F G H sixout
  exact ⟨x,E,F,G,H,{
    xval := xval,acut := returned.ecut,bcut := returned.fcut,ccut := returned.gcut,
    dcut := returned.hcut,q21 := q21,q22 := q22,q23 := q23,q24 := q24,q25 := q25,
    selected := selected }⟩

structure Transport (rows : List (List Nat)) (base : Nat)
    (y : Fin 3) (a b c d e f g h j : Fin 2) : Prop where
  yval : (rows.getD (base+25) []).getD 6 0=14+y.val
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6
  hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6
  jcut : j.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5
  q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,14+y.val]
  q26 : (rows.getD (base+26) []).take 7=row26 y a
  q27 : (rows.getD (base+27) []).take 7=row27 y a b
  q28 : (rows.getD (base+28) []).take 7=row28 y a b c
  q29 : (rows.getD (base+29) []).take 6=row29 y a b c d
  q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e
  q31 : (rows.getD (base+31) []).take 6=row31 y a b c d e f
  q32 : (rows.getD (base+32) []).take 6=row32 y a b c d e f g
  q33 : (rows.getD (base+33) []).take 5=row33 y a b c d e f g h
  selected : SourceSelection y.val a.val b.val c.val e.val f.val g.val
  late : LateSelection ((rows.getD (base+30) []).getD 5 0) f.val g.val h.val j.val
    ((rows.getD (base+31) []).take 6) ((rows.getD (base+32) []).take 6)
    ((rows.getD (base+33) []).take 5)

theorem caps_phase25_two_seven_high_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7])
    (hy : (rows.getD (base+25) []).getD 6 0=14 ∨
      (rows.getD (base+25) []).getD 6 0=15 ∨ (rows.getD (base+25) []).getD 6 0=16)
    (low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0)
    (high29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1)
    (high31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5=1)
    (future : RootPairs ((rows.getD (base+33) []).getD 4 0)
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5)) :
    ∃ y : Fin 3, ∃ a b c d e f g h j : Fin 2,
      Transport rows base y a b c d e f g h j := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  let v := (rows.getD (base+25) []).getD 6 0
  have bounds : 14≤v ∧ v≤16 := range_of_three v hy
  have rebased := rebase_three v bounds.1 bounds.2
  let y : Fin 3 := ⟨v-14,rebased.1⟩
  have yval : (rows.getD (base+25) []).getD 6 0=14+y.val := rebased.2
  have q25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,14+y.val] := by
    rw [take_succ_getD _ 6
      (by rw [ports25.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7),entry,yval]
    rfl
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7 := aa
  have q26 : (rows.getD (base+26) []).take 7=row26 y a := by
    change (rows.getD (base+26) []).take 7=
      (step 25 ((rows.getD (base+25) []).take 7) a.val).take 7 at forward25
    change (rows.getD (base+26) []).take 7=
      (step 25 ([8,12,10,1,1,7,14+y.val]) a.val).take 7
    simpa only [q25] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 7 := bb
  have q27 : (rows.getD (base+27) []).take 7=row27 y a b := by
    change (rows.getD (base+27) []).take 7=
      (step 26 ((rows.getD (base+26) []).take 7) b.val).take 7 at forward26
    change (rows.getD (base+27) []).take 7=
      (step 26 (row26 y a) b.val).take 7
    simpa only [q26] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 7 := cc
  have q28 : (rows.getD (base+28) []).take 7=row28 y a b c := by
    change (rows.getD (base+28) []).take 7=
      (step 27 ((rows.getD (base+27) []).take 7) c.val).take 7 at forward27
    change (rows.getD (base+28) []).take 7=
      (step 27 (row27 y a b) c.val).take 7
    simpa only [q27] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7 := dd
  have q29 : (rows.getD (base+29) []).take 6=row29 y a b c d := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d.val).take 6 at forward28
    change (rows.getD (base+29) []).take 6=
      (step 28 (row28 y a b c) d.val).take 6
    simpa only [q28] using forward28
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := ee
  have q30 : (rows.getD (base+30) []).take 6=row30 y a b c d e := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) e.val).take 6 at forward29
    change (rows.getD (base+30) []).take 6=
      (step 29 (row29 y a b c d) e.val).take 6
    simpa only [q29] using forward29
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) hw6 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := ff
  have q31 : (rows.getD (base+31) []).take 6=row31 y a b c d e f := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) f.val).take 6 at forward30
    change (rows.getD (base+31) []).take 6=
      (step 30 (row30 y a b c d e) f.val).take 6
    simpa only [q30] using forward30
  obtain ⟨g,gg,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) hw6 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6 := gg
  have q32 : (rows.getD (base+32) []).take 6=row32 y a b c d e f g := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) g.val).take 6 at forward31
    change (rows.getD (base+32) []).take 6=
      (step 31 (row31 y a b c d e f) g.val).take 6
    simpa only [q31] using forward31
  obtain ⟨h,hh,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) hw6 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6 := hh
  have q33 : (rows.getD (base+33) []).take 5=row33 y a b c d e f g h := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) h.val).take 5 at forward32
    change (rows.getD (base+33) []).take 5=
      (step 32 (row32 y a b c d e f g) h.val).take 5
    simpa only [q32] using forward32
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let j : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 5)⟩
  have jcut : j.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5 := rfl
  have value27 := take_value _ _ 7 6 (by decide) q27
  have value29 := take_value _ _ 6 5 (by decide) q29
  have value30 := take_value _ _ 6 5 (by decide) q30
  have value31 := take_value _ _ 6 5 (by decide) q31
  have value33 := take_value _ _ 5 4 (by decide) q33
  have gate27 := actual_gate width rows hc (base+27) 6
    (phase_lt base 27 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((row27 y a b).getD 6 0) c.val 0 value27 ccut.symm low27
  have gate29 := actual_gate width rows hc (base+29) 5
    (phase_lt base 29 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
    ((row29 y a b c d).getD 5 0) e.val 1 value29 ecut.symm high29
  have gate31 := actual_gate width rows hc (base+31) 5
    (phase_lt base 31 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
    ((row31 y a b c d e f).getD 5 0) g.val 1 value31 gcut.symm high31
  have allowed : RootPairs ((row33 y a b c d e f g h).getD 4 0) j.val := by
    simpa only [value33,jcut] using future
  have selected := certificate y a b c d e f g h j gate27 gate29 gate31 allowed
  refine ⟨y,a,b,c,d,e,f,g,h,j,{
    yval := yval,acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,
    ecut := ecut,fcut := fcut,gcut := gcut,hcut := hcut,jcut := jcut,
    q25 := q25,q26 := q26,q27 := q27,q28 := q28,q29 := q29,
    q30 := q30,q31 := q31,q32 := q32,q33 := q33,
    selected := selected.1,late := ?_ }⟩
  simpa only [value30,q31,q32,q33] using selected.2


private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+30-1=base+29 ∧ (base+29+1)%240=base+30 ∧
    (base+30+1)%240=base+31 ∧
    clock (base+30-1)=0 ∧ advance (base+30-1)≠1 ∧
    clock (base+30)=1 ∧ advance (base+30)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase30_nine_high_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q29 : (rows.getD (base+29) []).take 6=[17,11,12,9,8,9])
    (q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,18,9])
    (h29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6=1)
    (h30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6=1)
    (h31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6=1) : False := by
  obtain ⟨prev,next29,next30,clockA,advanceA,clockB,advanceB⟩ := shifted_phases base hb
  have raw29 := actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide))
  have edgeA : edgeB width (base+30-1) (rows.getD (base+29) [])
      (rows.getD (base+30) [])=true := by
    simpa only [prev,next29] using raw29
  have raw30 := actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide))
  have edgeB' : edgeB width (base+30) (rows.getD (base+30) [])
      (rows.getD (base+31) [])=true := by
    simpa only [next30] using raw30
  have lowA : lowCarryAt (rows.getD (base+29) [])
      (leftLow (base+29) (cut (base+29))) 6=0 := by
    change (norm ((rows.getD (base+29) []).take 6)
      (leftLow (base+29) (cut (base+29)))).2=0
    rw [q29]
    exact low29_exit _ (leftLow_le_one _ _)
  have lowB : lowCarryAt (rows.getD (base+30) [])
      (leftLow (base+30) (cut (base+30))) 6=1 := by
    change (norm ((rows.getD (base+30) []).take 6)
      (leftLow (base+30) (cut (base+30)))).2=1
    rw [q30]
    exact low30_exit _ (leftLow_le_one _ _)
  have ports30 := edge_ports width (base+30) _ _ edgeB'
  have value30 : (rows.getD (base+30) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q30
  have prevB : highDigitAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0 := by
    rw [highDigitAt_eq _ _ 5
      (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)]
    change ((rows.getD (base+30) []).getD 5 0+
      highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6)%10=0
    rw [value30,h30]
  exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+30)
    (rows.getD (base+29) []) (rows.getD (base+30) []) (rows.getD (base+31) [])
    edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw6
    (by simpa only [prev] using lowA) (by simpa only [prev] using h29)
    lowB h30 (by simpa only [next30] using h31) prevB

structure RefinedTransport (rows : List (List Nat)) (base : Nat)
    (y : Fin 3) (a b c d e f g h j : Fin 2) : Prop where
  prior : Transport rows base y a b c d e f g h j
  selected : RefinedSourceSelection y.val a.val b.val c.val e.val f.val g.val

private theorem refine_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (y : Fin 3) (a b c d e f g h j : Fin 2)
    (p : Transport rows base y a b c d e f g h j) :
    RefinedTransport rows base y a b c d e f g h j := by
  refine ⟨p,refine_source y.val a.val b.val c.val e.val f.val g.val p.selected ?_⟩
  intro yz ao bz co eo fo go
  have yy : y=0 := Fin.ext yz
  have aa : a=1 := Fin.ext ao
  have bb : b=0 := Fin.ext bz
  have cc : c=1 := Fin.ext co
  have ee : e=1 := Fin.ext eo
  have rowsfixed := nine_pair d
  have q29 : (rows.getD (base+29) []).take 6=[17,11,12,9,8,9] := by
    simpa only [yy,aa,bb,cc,rowsfixed.1] using p.q29
  have q30 : (rows.getD (base+30) []).take 6=[15,4,5,9,18,9] := by
    simpa only [yy,aa,bb,cc,ee,rowsfixed.2] using p.q30
  exact caps_phase30_nine_high_dead_excluded width rows hc base hb
    (Nat.le_trans (by decide : 6≤7) hw7) q29 q30
    (p.ecut.symm.trans eo) (p.fcut.symm.trans fo) (p.gcut.symm.trans go)


private theorem nine_cut_zero (w j : Nat) (p : RootPairs w j) (nine : w=9) :
    j=0 := by
  rcases p with p | p | p <;> omega

private theorem actual_source_ports (v actual y a : Nat)
    (yv : v=14+y) (av : a=actual)
    (selected : (y=0 ∧ a=1) ∨ (y=1 ∧ a=0) ∨ (y=1 ∧ a=1)) :
    (v=14 ∧ actual=1) ∨ (v=15 ∧ actual=0) ∨ (v=15 ∧ actual=1) := by
  rcases selected with p | p | p <;> omega

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal25TwoSevenLowExcluded.OriginalFinalProfile rows base k11
  upstream : ∃ x : Fin 19, ∃ A B C D : Fin 2,
    Terminal25TwoSevenLowExcluded.UpstreamProfile rows base x A B C D
  later : ∃ z : Fin 19, ∃ A B C D E k : Fin 2,
    Terminal37HighFourthFuture.ActualProfile rows base z A B C D E k
  transport : ∃ y : Fin 3, ∃ a b c d e f g h j : Fin 2,
    RefinedTransport rows base y a b c d e f g h j
  ninth33 : (rows.getD (base+33) []).getD 4 0=9
  cut33zero : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0
  q33 : (rows.getD (base+33) []).take 5=[10,1,2,11,9]

theorem caps_original_seven_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal25TwoSevenLowExcluded.caps_low11_phase13_twelve_six_final_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤11) hw
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤11) hw
  obtain ⟨x,A,B,C,D,up⟩ := upstream_of_return
    width rows hc base hb hw8 k11 prior.prior.prior.1 hsix25
  have upstream : ∃ x : Fin 19, ∃ A B C D : Fin 2,
      Terminal25TwoSevenLowExcluded.UpstreamProfile rows base x A B C D :=
    ⟨x,A,B,C,D,up⟩
  rcases prior.middle with zero | middle
  · have value := take_value _ _ 6 5 (by decide) zero
    change (rows.getD (base+25) []).getD 5 0=0 at value
    exact False.elim ((by decide : (0 : Nat)≠7) (value.symm.trans hsix25))
  · obtain ⟨z,a0,b0,c0,d0,p⟩ := middle
    have value25 := take_value _ _ 6 5 (by decide) p.prior.prior.q25
    change (rows.getD (base+25) []).getD 5 0=5+z.val at value25
    have zz : z.val=2 := two_from_seven _ _ value25 hsix25
    have p8 := Terminal25TwoSevenLowExcluded.final_seven z.val _ p.selected zz
    have high := p.prior.prior.high_branch p8
    have entry25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7] := by
      simpa only [zz] using p.prior.prior.q25
    have low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 :=
      p.prior.prior.ccut.symm.trans p.low27six
    have entry33 : (rows.getD (base+33) []).take 4=[10,1,2,11] := high.2.1
    obtain ⟨z37,A37,B38,C39,D40,E41,k,future⟩ :=
      Terminal37HighFourthFuture.caps_phase33_high_fourth_future_profile
        width rows hc base hb entry33
    have later : ∃ z : Fin 19, ∃ A B C D E k : Fin 2,
        Terminal37HighFourthFuture.ActualProfile rows base z A B C D E k :=
      ⟨z37,A37,B38,C39,D40,E41,k,future⟩
    obtain ⟨w33,A33,B34,C35,D36,E37,root33⟩ := future.prior
    have pairs : RootPairs ((rows.getD (base+33) []).getD 4 0)
        (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5) := by
      simpa only [RootPairs,root33.wval,root33.acut] using root33.selected.1
    obtain ⟨y,a,b,c,d,e,f,g,h,j,raw⟩ := caps_phase25_two_seven_high_transport
      width rows hc base hb hw7 entry25 up.selected.1 low27 high.1 p.prior.prior.high31 pairs
    have refined := refine_transport width rows hc base hb hw7 y a b c d e f g h j raw
    have values0 := fifth33_values _ _ _ _ _ _ _ _ raw.late (Nat.le_of_lt_succ h.isLt)
    have value33 : (rows.getD (base+33) []).getD 4 0=
        ((rows.getD (base+33) []).take 5).getD 4 0 :=
      take_value _ _ 5 4 (by decide) rfl
    have values : (rows.getD (base+33) []).getD 4 0=8 ∨
        (rows.getD (base+33) []).getD 4 0=9 := by
      simpa only [←value33] using values0
    have nine : (rows.getD (base+33) []).getD 4 0=9 := by
      rcases values with eight | nine
      · exact False.elim (Terminal37HighFourthFuture.caps_phase33_two_eleven_fifth_eight_excluded
          width rows hc base hb entry33 eight)
      · exact nine
    have zero33 := nine_cut_zero _ _ pairs nine
    have w9 : w33.val=9 := root33.wval.trans nine
    have q33 : (rows.getD (base+33) []).take 5=[10,1,2,11,9] := by
      simpa only [w9] using root33.q33
    exact ⟨hw,{
      prior := prior
      upstream := upstream
      later := later
      transport := ⟨y,a,b,c,d,e,f,g,h,j,refined⟩
      ninth33 := nine
      cut33zero := zero33
      q33 := q33 }⟩

theorem caps_original_seven_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    (((rows.getD (base+25) []).getD 6 0=14 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1) ∨
     ((rows.getD (base+25) []).getD 6 0=15 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=0) ∨
     ((rows.getD (base+25) []).getD 6 0=15 ∧
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 7=1)) ∧
    (rows.getD (base+33) []).take 5=[10,1,2,11,9] ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1 ∧
    (rows.getD (base+41) []).take 2=[2,4] := by
  obtain ⟨hw,p⟩ := caps_original_seven_high_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  obtain ⟨y,a,b,c,d,e,f,g,h,j,transport⟩ := p.transport
  have pairs := source_ports y.val a.val b.val c.val e.val f.val g.val transport.prior.selected
  have actual := actual_source_ports _ _ y.val a.val transport.prior.yval transport.prior.acut pairs
  obtain ⟨z,A,B,C,D,E,k,future⟩ := p.later
  have ko : k.val=1 := future.selected.1
  have q41 : (rows.getD (base+41) []).take 2=[2,4] := by
    simpa only [ko] using future.late.q41
  exact ⟨hw,p,actual,p.q33,p.cut33zero,
    future.late.kcut39.symm.trans ko,future.late.kcut43.symm.trans ko,q41⟩

#print axioms caps_phase25_two_seven_high_transport
#print axioms caps_phase30_nine_high_dead_excluded
#print axioms caps_original_seven_high_profile
#print axioms caps_original_seven_ports
end W20ScalarT240.Terminal25TwoSevenHighProfile
