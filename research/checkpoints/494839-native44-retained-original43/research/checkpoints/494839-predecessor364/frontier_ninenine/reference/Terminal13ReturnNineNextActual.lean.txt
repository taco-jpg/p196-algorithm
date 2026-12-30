import P196.W20ScalarT240.Terminal13ReturnNineNextAlgebra
import P196.W20ScalarT240.Terminal13ReturnSevenEleventhActual
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13ReturnNineNext
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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

private theorem bit_values (e : Fin 2) : e.val=0 ∨ e.val=1 := by
  have bound := e.isLt
  omega


structure EarlyActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (z : Fin 19) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 11 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 12
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11
  q13 : (rows.getD (base+13) []).take 12=[8,6,6,8,7,11,9,12,6,6,13+4*i.val,z.val]
  q14 : (rows.getD (base+14) []).take 12=early14 i z a
  q15 : (rows.getD (base+15) []).take 12=early15 i z a b
  q16 : (rows.getD (base+16) []).take 12=early16 i z a b c
  q17 : (rows.getD (base+17) []).take 11=early17 i z a b c d
  selected : EarlyCases c.val d.val e.val
    ((rows.getD (base+15) []).take 12) ((rows.getD (base+16) []).take 12)
    ((rows.getD (base+17) []).take 11)
  values : (rows.getD (base+17) []).getD 10 0=9 ∨
    (rows.getD (base+17) []).getD 10 0=10 ∨
    (rows.getD (base+17) []).getD 10 0=11

theorem caps_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (i : Fin 2)
    (entry13 : (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,13+4*i.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=i.val)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, EarlyActualProfile rows base i z a b c d e := by
  obtain ⟨z,zval,extended⟩ := caps_extend width rows hc (base+13)
    (phase_lt base 13 hb (by decide)) 11
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) _ entry13
  have q13 : (rows.getD (base+13) []).take 12=
      [8,6,6,8,7,11,9,12,6,6,13+4*i.val,z.val] := extended
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 12 (by decide) hw12 12 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 12 := aa
  have q14 : (rows.getD (base+14) []).take 12=early14 i z a := by
    change (rows.getD (base+14) []).take 12=
      (step 13 ((rows.getD (base+13) []).take 12) a.val).take 12 at forward13
    change (rows.getD (base+14) []).take 12=(step 13 ([8,6,6,8,7,11,9,12,6,6,13+4*i.val,z.val]) a.val).take 12
    simpa only [q13] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 12 (by decide) hw12 12 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12 := bb
  have q15 : (rows.getD (base+15) []).take 12=early15 i z a b := by
    change (rows.getD (base+15) []).take 12=
      (step 14 ((rows.getD (base+14) []).take 12) b.val).take 12 at forward14
    change (rows.getD (base+15) []).take 12=(step 14 (early14 i z a) b.val).take 12
    simpa only [q14] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 12 (by decide) hw12 12 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12 := cc
  have q16 : (rows.getD (base+16) []).take 12=early16 i z a b c := by
    change (rows.getD (base+16) []).take 12=
      (step 15 ((rows.getD (base+15) []).take 12) c.val).take 12 at forward15
    change (rows.getD (base+16) []).take 12=(step 15 (early15 i z a b) c.val).take 12
    simpa only [q15] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 12 (by decide) hw12 11 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12 := dd
  have q17 : (rows.getD (base+17) []).take 11=early17 i z a b c d := by
    change (rows.getD (base+17) []).take 11=
      (step 16 ((rows.getD (base+16) []).take 12) d.val).take 11 at forward16
    change (rows.getD (base+17) []).take 11=(step 16 (early16 i z a b c) d.val).take 11
    simpa only [q16] using forward16
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 11)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11 := rfl
  have gate13 := actual_gate width rows hc (base+13) 11
    (phase_lt base 13 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) z.val a.val i.val
    zval.symm acut.symm cut13
  have value15 := take_value _ _ 12 11 (by decide) q15
  have gate15 := actual_gate width rows hc (base+15) 11
    (phase_lt base 15 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12)
    ((early15 i z a b).getD 11 0) c.val 1 value15 ccut.symm cut15
  have value17 := take_value _ _ 11 10 (by decide) q17
  have gate17 := actual_gate width rows hc (base+17) 10
    (phase_lt base 17 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<12) hw12)
    ((early17 i z a b c d).getD 10 0) e.val 1 value17 ecut.symm cut17
  have chosen := early_certificate i z a b c d e gate13 gate15 gate17
  have selected : EarlyCases c.val d.val e.val
      ((rows.getD (base+15) []).take 12) ((rows.getD (base+16) []).take 12)
      ((rows.getD (base+17) []).take 11) := by
    simpa only [q15,q16,q17] using chosen
  have values : (rows.getD (base+17) []).getD 10 0=9 ∨
      (rows.getD (base+17) []).getD 10 0=10 ∨
      (rows.getD (base+17) []).getD 10 0=11 := by
    simpa only [value17] using early_values c.val d.val e.val _ _ _ chosen
  exact ⟨z,a,b,c,d,e,{
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    selected := selected
    values := values }⟩

structure MiddleActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+17) []).getD 10 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10
  q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,9,x.val]
  q18 : (rows.getD (base+18) []).take 11=middle18 x a
  q19 : (rows.getD (base+19) []).take 11=middle19 x a b
  q20 : (rows.getD (base+20) []).take 11=middle20 x a b c
  q21 : (rows.getD (base+21) []).take 10=middle21 x a b c d
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0
  selected : MiddleProfile x.val a.val c.val d.val e.val
    ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
    ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10)

theorem caps_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (x : Fin 19) (a : Fin 2)
    (entry17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,9,x.val])
    (acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11)
    (small : x.val=9 ∨ x.val=10 ∨ x.val=11)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0) :
    ∃ b c d e : Fin 2, MiddleActualProfile rows base x a b c d e := by
  have q17 := entry17
  obtain ⟨A,AA,forward17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 11 (by decide) hw11 11 (by decide)
  have Acut : A.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11 := AA
  have same : A=a := Fin.ext (Acut.trans acut.symm)
  subst A
  have q18 : (rows.getD (base+18) []).take 11=middle18 x a := by
    change (rows.getD (base+18) []).take 11=
      (step 17 ((rows.getD (base+17) []).take 11) a.val).take 11 at forward17
    change (rows.getD (base+18) []).take 11=
      (step 17 [10,7,6,8,16,16,8,10,17,9,x.val] a.val).take 11
    simpa only [q17] using forward17
  obtain ⟨b,bb,forward18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 11 (by decide) hw11 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11 := bb
  have q19 : (rows.getD (base+19) []).take 11=middle19 x a b := by
    change (rows.getD (base+19) []).take 11=
      (step 18 ((rows.getD (base+18) []).take 11) b.val).take 11 at forward18
    change (rows.getD (base+19) []).take 11=(step 18 (middle18 x a) b.val).take 11
    simpa only [q18] using forward18
  obtain ⟨c,cc,forward19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 11 (by decide) hw11 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11 := cc
  have q20 : (rows.getD (base+20) []).take 11=middle20 x a b c := by
    change (rows.getD (base+20) []).take 11=
      (step 19 ((rows.getD (base+19) []).take 11) c.val).take 11 at forward19
    change (rows.getD (base+20) []).take 11=(step 19 (middle19 x a b) c.val).take 11
    simpa only [q19] using forward19
  obtain ⟨d,dd,forward20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 11 (by decide) hw11 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11 := dd
  have q21 : (rows.getD (base+21) []).take 10=middle21 x a b c d := by
    change (rows.getD (base+21) []).take 10=
      (step 20 ((rows.getD (base+20) []).take 11) d.val).take 10 at forward20
    change (rows.getD (base+21) []).take 10=(step 20 (middle20 x a b c) d.val).take 10
    simpa only [q20] using forward20
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10,
    Nat.lt_succ_of_le (ports21.2.2.2.2.1 10)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := rfl
  have value17 : (rows.getD (base+17) []).getD 10 0=x.val :=
    take_value _ _ 11 10 (by decide) q17
  have gate17 := actual_gate width rows hc (base+17) 10
    (phase_lt base 17 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) x.val a.val 1
    value17 acut.symm cut17
  have value21 := take_value _ _ 10 9 (by decide) q21
  have gate21 := actual_gate width rows hc (base+21) 9
    (phase_lt base 21 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<11) hw11)
    ((middle21 x a b c d).getD 9 0) e.val 0 value21 ecut.symm cut21
  have chosen := middle_certificate x a b c d e small gate17 gate21
  have value19 := take_value _ _ 11 10 (by decide) q19
  have rec19 := actual_gate width rows hc (base+19) 10
    (phase_lt base 19 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    ((middle19 x a b).getD 10 0) c.val
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10)
    value19 ccut.symm rfl
  have zero19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0 :=
    rec19.symm.trans chosen.1
  have selected : MiddleProfile x.val a.val c.val d.val e.val
      ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
      ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10) := by
    simpa only [q18,q19,q20,q21] using chosen
  exact ⟨b,c,d,e,{
    xval := value17.symm
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q17 := q17
    q18 := q18
    q19 := q19
    q20 := q20
    q21 := q21
    cut19 := zero19
    selected := selected }⟩

theorem caps_phase16_twelfth_ordinary_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (q16 : (rows.getD (base+16) []).take 12=[17,2,14,1,7,9,7,10,18,17,1,9])
    (cut16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12=1)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1) :
    False := by
  have edge15 := actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide))
  have edge16 := actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide))
  have next15 : (base+15+1)%240=base+16 := by omega
  have next16 : (base+16+1)%240=base+17 := by omega
  rw [next15] at edge15
  rw [next16] at edge16
  have pred16 : base+16-1=base+15 := by omega
  have edgeA : edgeB width (base+16-1) (rows.getD (base+15) [])
      (rows.getD (base+16) [])=true := by
    simpa only [pred16] using edge15
  have clockA : clock (base+16-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+16-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+16)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+16)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l16 : Fin 2 := ⟨leftLow (base+16) (cut (base+16)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 12=0 := by
    unfold lowCarryAt
    rw [q16]
    exact low16 l16
  have ports16 := edge_ports width (base+16) _ _ edge16
  have value16 : (rows.getD (base+16) []).getD 11 0=9 :=
    take_value _ _ 12 11 (by decide) q16
  have prev : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11=0 := by
    have digit := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 11
      (by rw [ports16.1]; omega)
    rw [value16,cut16] at digit
    exact digit
  have cutC : highCarryAt (rows.getD (base+17) [])
      (scalarCarry ((base+16+1)%240)) 11=1 := by
    simpa only [next16] using cut17
  exact MovingColumnTrap.moving_no_trap width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    edgeA edge16 clockA advanceA clockB advanceB 12 (by decide) hw12
    lowB cut16 cutC prev

theorem caps_phase16_twelfth_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (q15 : (rows.getD (base+15) []).take 12=[8,11,6,10,13,9,3,5,9,8,10,14])
    (q16 : (rows.getD (base+16) []).take 12=[17,2,14,1,7,9,7,10,18,17,1,9])
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0)
    (cut16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12=0)
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=0) :
    False := by
  have edge15 := actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide))
  have edge16 := actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide))
  have next15 : (base+15+1)%240=base+16 := by omega
  have next16 : (base+16+1)%240=base+17 := by omega
  rw [next15] at edge15
  rw [next16] at edge16
  have pred16 : base+16-1=base+15 := by omega
  have edgeA : edgeB width (base+16-1) (rows.getD (base+15) [])
      (rows.getD (base+16) [])=true := by
    simpa only [pred16] using edge15
  have clockA : clock (base+16-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+16-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+16)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+16)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l16 : Fin 2 := ⟨leftLow (base+16) (cut (base+16)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 12=0 := by
    unfold lowCarryAt
    rw [q16]
    exact low16 l16
  have ports16 := edge_ports width (base+16) _ _ edge16
  have value16 : (rows.getD (base+16) []).getD 11 0=9 :=
    take_value _ _ 12 11 (by decide) q16
  let l15 : Fin 2 := ⟨leftLow (base+15) (cut (base+15)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low15actual : lowCarryAt (rows.getD (base+15) [])
      (leftLow (base+15) (cut (base+15))) 12=1 := by
    unfold lowCarryAt
    rw [q15]
    exact low15 l15
  have lowA : lowCarryAt (rows.getD (base+15) [])
      (leftLow (base+16-1) (cut (base+16-1))) 12=1 := by
    simpa only [pred16] using low15actual
  have highA : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+16-1)) 12=0 := by
    simpa only [pred16] using cut15
  have prev : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11=9 := by
    have digit := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 11
      (by rw [ports16.1]; omega)
    rw [value16,cut16] at digit
    exact digit
  have cutC : highCarryAt (rows.getD (base+17) [])
      (scalarCarry ((base+16+1)%240)) 11=0 := by
    simpa only [next16] using cut17
  exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+16)
    (rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])
    edgeA edge16 clockA advanceA clockB advanceB 12 (by decide) hw12
    lowA highA lowB cut16 cutC prev

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13ReturnSevenEleventh.OriginalProfile rows base k11
  early : ∃ i : Fin 2, ∃ z : Fin 19, ∃ a b c d e : Fin 2,
    EarlyActualProfile rows base i z a b c d e
  middle : ∃ x : Fin 19, ∃ a b c d e : Fin 2,
    MiddleActualProfile rows base x a b c d e
  tenth17 : (rows.getD (base+17) []).getD 9 0=9
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1
  source17 : (rows.getD (base+17) []).getD 10 0=9 ∨
    (rows.getD (base+17) []).getD 10 0=10
  future21 :
    (((rows.getD (base+17) []).getD 10 0=9 ∧
      ∃ c : Fin 2, c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11 ∧
        (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,5+c.val]) ∨
     ((rows.getD (base+17) []).getD 10 0=10 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=0 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0 ∧
      (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9]))

theorem caps_original_nine_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13ReturnSevenEleventh.caps_original_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have hw11 : 11≤width := Nat.le_trans (by decide : 11≤12) hw
  obtain ⟨y,A13,B14,C15,D16,E17,oldEarly⟩ := prior.early
  have strip17 := take_value (rows.getD (base+17) [])
    ((rows.getD (base+17) []).take 10) 10 9 (by decide) rfl
  have earlyNine : ((rows.getD (base+17) []).take 10).getD 9 0=9 :=
    strip17.symm.trans nine
  have old := previous_early_nine y.val A13.val C15.val E17.val
    _ _ _ _ oldEarly.selected earlyNine
  have cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1 :=
    oldEarly.ccut.symm.trans old.1
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1 :=
    oldEarly.ecut.symm.trans old.2.1
  have entry17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,9] :=
    old.2.2.2.2.2
  have seed : ∃ i : Fin 2,
      (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,13+4*i.val] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=i.val := by
    rcases old.2.2.1 with first | second
    · refine ⟨0,?_,?_⟩
      · simpa only [first.1] using oldEarly.q13
      · exact oldEarly.acut.symm.trans first.2
    · refine ⟨1,?_,?_⟩
      · simpa only [second.1] using oldEarly.q13
      · exact oldEarly.acut.symm.trans second.2
  obtain ⟨i,entry13,cut13⟩ := seed
  obtain ⟨z,a13,b14,c15,d16,e17,early⟩ := caps_early_profile
    width rows hc base hb hw i entry13 cut13 cut15 cut17
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+17)
    (phase_lt base 17 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<12) hw) _ entry17
  have q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,9,x.val] := extended
  have small : x.val=9 ∨ x.val=10 ∨ x.val=11 := by
    simpa only [xval] using early.values
  obtain ⟨b18,c19,d20,e21,middle⟩ := caps_middle_profile
    width rows hc base hb hw11 x e17 q17 early.ecut small cut17 prior.cut21
  have joint : (x.val=9 ∨ x.val=10) ∧ e17.val=1 := by
    have chosen := early.selected
    rcases chosen with first | second | third
    · have value : (rows.getD (base+17) []).getD 10 0=9 :=
        take_value _ _ 11 10 (by decide) first.2.2.2.2
      exact ⟨Or.inl (xval.trans value),first.2.1⟩
    · have value : (rows.getD (base+17) []).getD 10 0=10 :=
        take_value _ _ 11 10 (by decide) second.2.2.2.2
      have cut15zero : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0 :=
        early.ccut.symm.trans second.1
      have cut16zero : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12=0 :=
        early.dcut.symm.trans second.2.1
      rcases bit_values e17 with zero | one
      · have cut17zero : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=0 :=
          early.ecut.symm.trans zero
        exact False.elim (caps_phase16_twelfth_low_dead_excluded width rows hc base hb hw
          second.2.2.1 second.2.2.2.1 cut15zero cut16zero cut17zero)
      · exact ⟨Or.inr (xval.trans value),one⟩
    · have value : (rows.getD (base+17) []).getD 10 0=11 :=
        take_value _ _ 11 10 (by decide) third.2.2.2.2
      have one := middle_eleven_high x.val e17.val c19.val d20.val e21.val
        _ _ _ _ middle.selected (xval.trans value)
      have cut16one : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12=1 :=
        early.dcut.symm.trans third.2.1
      have cut17one : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1 :=
        early.ecut.symm.trans one
      exact False.elim (caps_phase16_twelfth_ordinary_excluded width rows hc base hb hw
        third.2.2.2.1 cut16one cut17one)
  have nextValues : (rows.getD (base+17) []).getD 10 0=9 ∨
      (rows.getD (base+17) []).getD 10 0=10 := by
    simpa only [xval] using joint.1
  have high17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1 :=
    early.ecut.symm.trans joint.2
  have refined := middle_refined_ports x.val e17.val c19.val d20.val e21.val
    _ _ _ _ middle.selected joint.1 joint.2
  have future :
      (((rows.getD (base+17) []).getD 10 0=9 ∧
        ∃ c : Fin 2, c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11 ∧
          (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,5+c.val]) ∨
       ((rows.getD (base+17) []).getD 10 0=10 ∧
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=0 ∧
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0 ∧
        (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,9])) := by
    rcases refined with first | second
    · exact Or.inl ⟨xval.symm.trans first.1,⟨c19,middle.ccut,first.2⟩⟩
    · exact Or.inr ⟨xval.symm.trans second.1,
        middle.ccut.symm.trans second.2.1,
        middle.ecut.symm.trans second.2.2.1,second.2.2.2⟩
  exact ⟨hw,{
    prior := prior
    early := ⟨i,z,a13,b14,c15,d16,e17,early⟩
    middle := ⟨x,e17,b18,c19,d20,e21,middle⟩
    tenth17 := nine
    cut19 := middle.cut19
    cut17 := high17
    source17 := nextValues
    future21 := future }⟩

theorem caps_original_nine_next_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11=1 ∧
    ((rows.getD (base+17) []).getD 10 0=9 ∨ (rows.getD (base+17) []).getD 10 0=10) := by
  obtain ⟨hw,p⟩ := caps_original_nine_next_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  exact ⟨hw,p.cut19,p.cut17,p.source17⟩

#print axioms caps_early_profile
#print axioms caps_middle_profile
#print axioms caps_phase16_twelfth_ordinary_excluded
#print axioms caps_phase16_twelfth_low_dead_excluded
#print axioms caps_original_nine_next_profile
#print axioms caps_original_nine_next_ports
end W20ScalarT240.Terminal13ReturnNineNext
