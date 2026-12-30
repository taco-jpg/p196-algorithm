import P196.W20ScalarT240.Terminal13ReturnTenLow19ClosedAlgebra
import P196.W20ScalarT240.Terminal13ReturnSevenEleventhActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13ReturnTenLow19Closed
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

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c d e : Fin 2) : Prop where
  tval : t.val=(rows.getD (base+21) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,15,t.val]
  q22 : (rows.getD (base+22) []).take 10=late22 t a
  q23 : (rows.getD (base+23) []).take 10=late23 t a b
  q24 : (rows.getD (base+24) []).take 10=late24 t a b c
  q25 : (rows.getD (base+25) []).take 9=late25 t a b c d
  eight : t.val=8

theorem caps_late_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,15])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0) :
    ∃ t : Fin 19, ∃ a b c d e : Fin 2, LateActualProfile rows base t a b c d e := by
  obtain ⟨t,tval,extended⟩ := caps_extend width rows hc (base+21)
    (phase_lt base 21 hb (by decide)) 9
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10) _ entry21
  have q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,15,t.val] := extended
  obtain ⟨a,aa,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := aa
  have q22 : (rows.getD (base+22) []).take 10=late22 t a := by
    change (rows.getD (base+22) []).take 10=
      (step 21 ((rows.getD (base+21) []).take 10) a.val).take 10 at forward21
    change (rows.getD (base+22) []).take 10=(step 21 ([9,5,13,8,14,16,8,9,15,t.val]) a.val).take 10
    simpa only [q21] using forward21
  obtain ⟨b,bb,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10 := bb
  have q23 : (rows.getD (base+23) []).take 10=late23 t a b := by
    change (rows.getD (base+23) []).take 10=
      (step 22 ((rows.getD (base+22) []).take 10) b.val).take 10 at forward22
    change (rows.getD (base+23) []).take 10=(step 22 (late22 t a) b.val).take 10
    simpa only [q22] using forward22
  obtain ⟨c,cc,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 := cc
  have q24 : (rows.getD (base+24) []).take 10=late24 t a b c := by
    change (rows.getD (base+24) []).take 10=
      (step 23 ((rows.getD (base+23) []).take 10) c.val).take 10 at forward23
    change (rows.getD (base+24) []).take 10=(step 23 (late23 t a b) c.val).take 10
    simpa only [q23] using forward23
  obtain ⟨d,dd,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10 := dd
  have q25 : (rows.getD (base+25) []).take 9=late25 t a b c d := by
    change (rows.getD (base+25) []).take 9=
      (step 24 ((rows.getD (base+24) []).take 10) d.val).take 9 at forward24
    change (rows.getD (base+25) []).take 9=(step 24 (late24 t a b c) d.val).take 9
    simpa only [q24] using forward24
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 9)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9 := rfl
  have gate21 := actual_gate width rows hc (base+21) 9
    (phase_lt base 21 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10) t.val a.val 0
    tval.symm acut.symm cut21
  have value23 := take_value _ _ 10 9 (by decide) q23
  have gate23 := actual_gate width rows hc (base+23) 9
    (phase_lt base 23 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    ((late23 t a b).getD 9 0) c.val 1 value23 ccut.symm cut23
  have value25 := take_value _ _ 9 8 (by decide) q25
  have gate25 := actual_gate width rows hc (base+25) 8
    (phase_lt base 25 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 8<10) hw10)
    ((late25 t a b c d).getD 8 0) e.val 0 value25 ecut.symm cut25
  exact ⟨t,a,b,c,d,e,{
    tval := tval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    eight := late_certificate t a b c d e gate21 gate23 gate25 }⟩

structure MiddleActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+17) []).getD 10 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 11
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 11
  q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,x.val]
  q18 : (rows.getD (base+18) []).take 11=middle18 x a
  q19 : (rows.getD (base+19) []).take 11=middle19 x a b
  q20 : (rows.getD (base+20) []).take 11=middle20 x a b c
  q21 : (rows.getD (base+21) []).take 10=middle21 x a b c d
  selected : MiddleCases x.val a.val c.val
    ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
    ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10)

theorem caps_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (entry17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,10])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0)
    (target21 : (rows.getD (base+21) []).getD 9 0=8) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, MiddleActualProfile rows base x a b c d := by
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+17)
    (phase_lt base 17 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) _ entry17
  have q17 : (rows.getD (base+17) []).take 11=[10,7,6,8,16,16,8,10,17,10,x.val] := extended
  obtain ⟨a,aa,forward17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 11 (by decide) hw11 11 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 11 := aa
  have q18 : (rows.getD (base+18) []).take 11=middle18 x a := by
    change (rows.getD (base+18) []).take 11=
      (step 17 ((rows.getD (base+17) []).take 11) a.val).take 11 at forward17
    change (rows.getD (base+18) []).take 11=(step 17 ([10,7,6,8,16,16,8,10,17,10,x.val]) a.val).take 11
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
  have gate17 := actual_gate width rows hc (base+17) 10
    (phase_lt base 17 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) x.val a.val 0
    xval.symm acut.symm cut17
  have value19 := take_value _ _ 11 10 (by decide) q19
  have gate19 := actual_gate width rows hc (base+19) 10
    (phase_lt base 19 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    ((middle19 x a b).getD 10 0) c.val 0 value19 ccut.symm cut19
  have value21 := take_value _ _ 10 9 (by decide) q21
  have target : (middle21 x a b c d).getD 9 0=8 := value21.symm.trans target21
  have chosen := middle_certificate x a b c d gate17 gate19 target
  have selected : MiddleCases x.val a.val c.val
      ((rows.getD (base+18) []).take 11) ((rows.getD (base+19) []).take 11)
      ((rows.getD (base+20) []).take 11) ((rows.getD (base+21) []).take 10) := by
    simpa only [q18,q19,q20,q21] using chosen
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
    selected := selected }⟩

structure EarlyActualProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+13) []).getD 11 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 12
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 12
  q13 : (rows.getD (base+13) []).take 12=early13 i z
  q14 : (rows.getD (base+14) []).take 12=early14 i z a
  q15 : (rows.getD (base+15) []).take 12=early15 i z a b
  q16 : (rows.getD (base+16) []).take 12=early16 i z a b c
  q17 : (rows.getD (base+17) []).take 11=early17 i z a b c d
  selected : EarlyProfile i.val b.val c.val
    ((rows.getD (base+14) []).take 12) ((rows.getD (base+15) []).take 12)
    ((rows.getD (base+16) []).take 12) ((rows.getD (base+17) []).take 11)

theorem caps_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (i : Fin 2)
    (entry13 : (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,13+5*i.val])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11+i.val=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0)
    (target17 : (rows.getD (base+17) []).getD 10 0=1 ∨
      (rows.getD (base+17) []).getD 10 0=6) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, EarlyActualProfile rows base i z a b c d := by
  obtain ⟨z,zval,extended⟩ := caps_extend width rows hc (base+13)
    (phase_lt base 13 hb (by decide)) 11
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) _ entry13
  have q13 : (rows.getD (base+13) []).take 12=early13 i z := extended
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 12 (by decide) hw12 12 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 12 := aa
  have q14 : (rows.getD (base+14) []).take 12=early14 i z a := by
    change (rows.getD (base+14) []).take 12=
      (step 13 ((rows.getD (base+13) []).take 12) a.val).take 12 at forward13
    change (rows.getD (base+14) []).take 12=(step 13 (early13 i z) a.val).take 12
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
  have quotient13 := actual_gate width rows hc (base+13) 11
    (phase_lt base 13 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12) z.val a.val
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11)
    zval.symm acut.symm rfl
  have gate13 : (z.val+a.val)/10+i.val=1 := by
    rw [quotient13]
    exact cut13
  have value15 := take_value _ _ 12 11 (by decide) q15
  have gate15 := actual_gate width rows hc (base+15) 11
    (phase_lt base 15 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 11<12) hw12)
    ((early15 i z a b).getD 11 0) c.val 0 value15 ccut.symm cut15
  have value17 := take_value _ _ 11 10 (by decide) q17
  have target : (early17 i z a b c d).getD 10 0=1 ∨
      (early17 i z a b c d).getD 10 0=6 := by
    simpa only [value17] using target17
  have chosen := early_certificate i z a b c d gate13 gate15 target
  have selected : EarlyProfile i.val b.val c.val
      ((rows.getD (base+14) []).take 12) ((rows.getD (base+15) []).take 12)
      ((rows.getD (base+16) []).take 12) ((rows.getD (base+17) []).take 11) := by
    simpa only [q14,q15,q16,q17] using chosen
  exact ⟨z,a,b,c,d,{
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q13 := q13
    q14 := q14
    q15 := q15
    q16 := q16
    q17 := q17
    selected := selected }⟩

theorem caps_phase14_twelfth_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw12 : 12≤width)
    (q14 : (rows.getD (base+14) []).take 12=[17,12,12,16,15,3,0,5,13,13,16,9])
    (cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0) :
    False := by
  have edge13 := actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide))
  have edge14 := actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide))
  have next13 : (base+13+1)%240=base+14 := by omega
  have next14 : (base+14+1)%240=base+15 := by omega
  rw [next13] at edge13
  rw [next14] at edge14
  have pred14 : base+14-1=base+13 := by omega
  have edgeA : edgeB width (base+14-1) (rows.getD (base+13) [])
      (rows.getD (base+14) [])=true := by
    simpa only [pred14] using edge13
  have clockA : clock (base+14-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+14-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+14)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+14)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l : Fin 2 := ⟨leftLow (base+14) (cut (base+14)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 12=1 := by
    unfold lowCarryAt
    rw [q14]
    exact low14 l
  have ports14 := edge_ports width (base+14) _ _ edge14
  have value14 : (rows.getD (base+14) []).getD 11 0=9 :=
    take_value _ _ 12 11 (by decide) q14
  have prev : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11=9 := by
    rw [highDigitAt_eq _ _ 11 (by rw [ports14.1]; omega),value14,cut14]
  have cutC : highCarryAt (rows.getD (base+15) []) (scalarCarry ((base+14+1)%240)) 12=0 := by
    simpa only [next14] using cut15
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    edgeA edge14 clockA advanceA clockB advanceB 12 (by decide) hw12 low cut14 cutC prev

theorem caps_original_ten_low19_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (ten : (rows.getD (base+17) []).getD 9 0=10)
    (zero19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0) :
    False := by
  obtain ⟨hw,prior⟩ := Terminal13ReturnSevenEleventh.caps_original_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤12) hw
  have hw11 : 11≤width := Nat.le_trans (by decide : 11≤12) hw
  obtain ⟨v,A17,B18,C19,D20,oldMiddle⟩ := prior.middle
  have vten : v.val=10 := oldMiddle.vval.trans ten
  have czero : C19.val=0 := oldMiddle.ccut.trans zero19
  have entry21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,15] :=
    previous_middle_ten_zero v.val A17.val B18.val C19.val D20.val
      _ _ _ _ oldMiddle.selected vten czero
  have value21 : (rows.getD (base+21) []).getD 8 0=15 :=
    take_value _ _ 9 8 (by decide) entry21
  obtain ⟨r,R21,R22,R23,R24,R25,returned⟩ := prior.returned
  have r15 : r.val=15 := returned.zval.trans value21
  have rzero := previous_return_fifteen r.val R21.val R23.val R25.val
    _ _ _ _ returned.selected r15
  have cut25zero : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0 :=
    returned.ecut.symm.trans rzero
  obtain ⟨t,A21,B22,C23,D24,E25,later⟩ := caps_late_eight_profile width rows hc base hb hw10
    entry21 prior.cut21 prior.cut23 cut25zero
  have eight21 : (rows.getD (base+21) []).getD 9 0=8 := later.tval.symm.trans later.eight
  have entry17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,10] := by
    simpa only [vten] using oldMiddle.q17
  have zero17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0 := by
    rcases prior.target17 with low | high
    · omega
    · exact high.2
  obtain ⟨x,a17,b18,c19,d20,middle⟩ := caps_middle_profile
    width rows hc base hb hw11 entry17 zero17 zero19 eight21
  have small := middle_source x.val a17.val c19.val _ _ _ _ middle.selected
  have target17 : (rows.getD (base+17) []).getD 10 0=1 ∨
      (rows.getD (base+17) []).getD 10 0=6 := by
    simpa only [middle.xval] using small
  obtain ⟨y,A13,B14,C15,D16,E17,oldEarly⟩ := prior.early
  have strip17 := take_value (rows.getD (base+17) [])
    ((rows.getD (base+17) []).take 10) 10 9 (by decide) rfl
  have earlyTen : ((rows.getD (base+17) []).take 10).getD 9 0=10 :=
    strip17.symm.trans ten
  have earlyPorts := previous_early_ten y.val A13.val C15.val E17.val
    _ _ _ _ oldEarly.selected earlyTen
  have zero15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0 :=
    oldEarly.ccut.symm.trans earlyPorts.1
  have source13 : ∃ i : Fin 2,
      (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,13+5*i.val] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11+i.val=1 := by
    rcases earlyPorts.2 with first | second
    · refine ⟨0,?_,?_⟩
      · simpa only [first.1] using oldEarly.q13
      · have cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 :=
          oldEarly.acut.symm.trans first.2
        simpa only [Nat.add_zero] using cut13
    · refine ⟨1,?_,?_⟩
      · simpa only [second.1] using oldEarly.q13
      · have cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 :=
          oldEarly.acut.symm.trans second.2
        exact congrArg (fun n : Nat => n+1) cut13
  obtain ⟨i,entry13,cut13⟩ := source13
  obtain ⟨z,a13,b14,c15,d16,early⟩ := caps_early_profile
    width rows hc base hb hw i entry13 cut13 zero15 target17
  have zero14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 12=0 :=
    early.bcut.symm.trans early.selected.2.1
  have zero15next : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 12=0 :=
    early.ccut.symm.trans early.selected.2.2.1
  exact caps_phase14_twelfth_dual_excluded width rows hc base hb hw
    early.selected.2.2.2.1 zero14 zero15next

theorem caps_original_ten_cut19_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (ten : (rows.getD (base+17) []).getD 9 0=10) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1 := by
  have ports := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have bound := ports.2.2.2.2.1 10
  have choices : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=0 ∨
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1 := by omega
  rcases choices with zero | one
  · exact False.elim (caps_original_ten_low19_excluded width rows hc base hb k11
      hentry hfifth hsixth hcut heighth hninth ten zero)
  · exact one

theorem caps_original_tenth_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ Terminal13ReturnSevenEleventh.OriginalProfile rows base k11 ∧
    (((rows.getD (base+17) []).getD 9 0=9 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) ∨
     ((rows.getD (base+17) []).getD 9 0=10 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1)) := by
  obtain ⟨hw,prior⟩ := Terminal13ReturnSevenEleventh.caps_original_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  refine ⟨hw,prior,?_⟩
  rcases prior.target17 with low | high
  · exact Or.inl low
  · exact Or.inr ⟨high.1,high.2,caps_original_ten_cut19_one width rows hc base hb k11
      hentry hfifth hsixth hcut heighth hninth high.1⟩

#print axioms caps_late_eight_profile
#print axioms caps_middle_profile
#print axioms caps_early_profile
#print axioms caps_phase14_twelfth_dual_excluded
#print axioms caps_original_ten_low19_excluded
#print axioms caps_original_ten_cut19_one
#print axioms caps_original_tenth_refined_profile
end W20ScalarT240.Terminal13ReturnTenLow19Closed
