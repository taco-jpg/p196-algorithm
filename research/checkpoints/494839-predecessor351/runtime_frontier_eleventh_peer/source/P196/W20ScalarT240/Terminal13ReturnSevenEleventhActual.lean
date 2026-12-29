import P196.W20ScalarT240.Terminal13ReturnSevenEleventhAlgebra
import P196.W20ScalarT240.Terminal25FifteenEighthActual
import P196.W20ScalarT240.Terminal13SevenReturnIncomingPorts
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13ReturnSevenEleventh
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

structure ReturnActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e : Fin 2) : Prop where
  zval : z.val=(rows.getD (base+21) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8
  q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,z.val]
  q22 : (rows.getD (base+22) []).take 9=return22 z a
  q23 : (rows.getD (base+23) []).take 9=return23 z a b
  q24 : (rows.getD (base+24) []).take 9=return24 z a b c
  q25 : (rows.getD (base+25) []).take 8=return25 z a b c d
  selected : ReturnProfile z.val a.val c.val e.val
    ((rows.getD (base+22) []).take 9) ((rows.getD (base+23) []).take 9)
    ((rows.getD (base+24) []).take 9) ((rows.getD (base+25) []).take 8)

theorem caps_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=1)
    (entry25 : (rows.getD (base+25) []).take 7=[8,12,10,1,1,7,15])
    (source25 : ((rows.getD (base+25) []).getD 7 0=13 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=0) ∨
      ((rows.getD (base+25) []).getD 7 0=17 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1)) :
    ∃ z : Fin 19, ∃ a b c d e : Fin 2, ReturnActualProfile rows base z a b c d e := by
  obtain ⟨z,zval,extended⟩ := caps_extend width rows hc (base+21)
    (phase_lt base 21 hb (by decide)) 8
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) _ entry21
  have q21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,z.val] := extended
  obtain ⟨a,aa,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9 := aa
  have q22 : (rows.getD (base+22) []).take 9=return22 z a := by
    change (rows.getD (base+22) []).take 9=
      (step 21 ((rows.getD (base+21) []).take 9) a.val).take 9 at forward21
    change (rows.getD (base+22) []).take 9=(step 21 ([9,5,13,8,14,16,8,9,z.val]) a.val).take 9
    simpa only [q21] using forward21
  obtain ⟨b,bb,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 9 := bb
  have q23 : (rows.getD (base+23) []).take 9=return23 z a b := by
    change (rows.getD (base+23) []).take 9=
      (step 22 ((rows.getD (base+22) []).take 9) b.val).take 9 at forward22
    change (rows.getD (base+23) []).take 9=(step 22 (return22 z a) b.val).take 9
    simpa only [q22] using forward22
  obtain ⟨c,cc,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9 := cc
  have q24 : (rows.getD (base+24) []).take 9=return24 z a b c := by
    change (rows.getD (base+24) []).take 9=
      (step 23 ((rows.getD (base+23) []).take 9) c.val).take 9 at forward23
    change (rows.getD (base+24) []).take 9=(step 23 (return23 z a b) c.val).take 9
    simpa only [q23] using forward23
  obtain ⟨d,dd,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 9 := dd
  have q25 : (rows.getD (base+25) []).take 8=return25 z a b c d := by
    change (rows.getD (base+25) []).take 8=
      (step 24 ((rows.getD (base+24) []).take 9) d.val).take 8 at forward24
    change (rows.getD (base+25) []).take 8=(step 24 (return24 z a b c) d.val).take 8
    simpa only [q24] using forward24
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8 := rfl
  have gate := actual_gate width rows hc (base+21) 8
    (phase_lt base 21 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) z.val a.val 1
    zval.symm acut.symm cut21
  have prior : (return25 z a b c d).take 7=[8,12,10,1,1,7,15] := by
    rw [←q25,List.take_take]
    exact entry25
  have value25 := take_value _ _ 8 7 (by decide) q25
  have source : ((return25 z a b c d).getD 7 0=13 ∧ e.val=0) ∨
      ((return25 z a b c d).getD 7 0=17 ∧ e.val=1) := by
    simpa only [value25,←ecut] using source25
  have chosen := return_certificate z a b c d e gate prior source
  have selected : ReturnProfile z.val a.val c.val e.val
      ((rows.getD (base+22) []).take 9) ((rows.getD (base+23) []).take 9)
      ((rows.getD (base+24) []).take 9) ((rows.getD (base+25) []).take 8) := by
    simpa only [q22,q23,q24,q25] using chosen
  exact ⟨z,a,b,c,d,e,{
    zval := zval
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
    selected := selected }⟩

structure MiddleActualProfile (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (a b c d : Fin 2) : Prop where
  vval : v.val=(rows.getD (base+17) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10
  q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,v.val]
  q18 : (rows.getD (base+18) []).take 10=middle18 v a
  q19 : (rows.getD (base+19) []).take 10=middle19 v a b
  q20 : (rows.getD (base+20) []).take 10=middle20 v a b c
  q21 : (rows.getD (base+21) []).take 9=middle21 v a b c d
  selected : MiddleProfile v.val a.val b.val c.val d.val
    ((rows.getD (base+18) []).take 10) ((rows.getD (base+19) []).take 10)
    ((rows.getD (base+20) []).take 10) ((rows.getD (base+21) []).take 9)

theorem caps_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,17])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=1)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=0)
    (lower21 : 11≤(rows.getD (base+21) []).getD 8 0)
    (upper21 : (rows.getD (base+21) []).getD 8 0≤16) :
    ∃ v : Fin 19, ∃ a b c d : Fin 2, MiddleActualProfile rows base v a b c d := by
  obtain ⟨v,vval,extended⟩ := caps_extend width rows hc (base+17)
    (phase_lt base 17 hb (by decide)) 9
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10) _ entry17
  have q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,v.val] := extended
  obtain ⟨a,aa,forward17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10 := aa
  have q18 : (rows.getD (base+18) []).take 10=middle18 v a := by
    change (rows.getD (base+18) []).take 10=
      (step 17 ((rows.getD (base+17) []).take 10) a.val).take 10 at forward17
    change (rows.getD (base+18) []).take 10=(step 17 ([10,7,6,8,16,16,8,10,17,v.val]) a.val).take 10
    simpa only [q17] using forward17
  obtain ⟨b,bb,forward18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 10 := bb
  have q19 : (rows.getD (base+19) []).take 10=middle19 v a b := by
    change (rows.getD (base+19) []).take 10=
      (step 18 ((rows.getD (base+18) []).take 10) b.val).take 10 at forward18
    change (rows.getD (base+19) []).take 10=(step 18 (middle18 v a) b.val).take 10
    simpa only [q18] using forward18
  obtain ⟨c,cc,forward19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10 := cc
  have q20 : (rows.getD (base+20) []).take 10=middle20 v a b c := by
    change (rows.getD (base+20) []).take 10=
      (step 19 ((rows.getD (base+19) []).take 10) c.val).take 10 at forward19
    change (rows.getD (base+20) []).take 10=(step 19 (middle19 v a b) c.val).take 10
    simpa only [q19] using forward19
  obtain ⟨d,dd,forward20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 10 := dd
  have q21 : (rows.getD (base+21) []).take 9=middle21 v a b c d := by
    change (rows.getD (base+21) []).take 9=
      (step 20 ((rows.getD (base+20) []).take 10) d.val).take 9 at forward20
    change (rows.getD (base+21) []).take 9=(step 20 (middle20 v a b c) d.val).take 9
    simpa only [q20] using forward20
  have gate17 := actual_gate width rows hc (base+17) 9
    (phase_lt base 17 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10) v.val a.val 1
    vval.symm acut.symm cut17
  have value19 := take_value _ _ 10 9 (by decide) q19
  have gate19 := actual_gate width rows hc (base+19) 9
    (phase_lt base 19 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    ((middle19 v a b).getD 9 0) c.val 0 value19 ccut.symm cut19
  have value21 := take_value _ _ 9 8 (by decide) q21
  have lower : 11≤(middle21 v a b c d).getD 8 0 := by
    simpa only [value21] using lower21
  have upper : (middle21 v a b c d).getD 8 0≤16 := by
    simpa only [value21] using upper21
  have chosen := middle_certificate v a b c d gate17 gate19 lower upper
  have selected : MiddleProfile v.val a.val b.val c.val d.val
      ((rows.getD (base+18) []).take 10) ((rows.getD (base+19) []).take 10)
      ((rows.getD (base+20) []).take 10) ((rows.getD (base+21) []).take 9) := by
    simpa only [q18,q19,q20,q21] using chosen
  exact ⟨v,a,b,c,d,{
    vval := vval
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
    (y : Fin 19) (a b c d e : Fin 2) : Prop where
  yval : y.val=(rows.getD (base+13) []).getD 10 0
  acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11
  bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11
  ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11
  dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11
  ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10
  q13 : (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,y.val]
  q14 : (rows.getD (base+14) []).take 11=early14 y a
  q15 : (rows.getD (base+15) []).take 11=early15 y a b
  q16 : (rows.getD (base+16) []).take 11=early16 y a b c
  q17 : (rows.getD (base+17) []).take 10=early17 y a b c d
  selected : EarlyCases y.val a.val c.val e.val
    ((rows.getD (base+14) []).take 11) ((rows.getD (base+15) []).take 11)
    ((rows.getD (base+16) []).take 11) ((rows.getD (base+17) []).take 10)

theorem caps_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (entry13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,6])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1)
    (e : Fin 2)
    (ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10)
    (later : MiddleInput ((rows.getD (base+17) []).getD 9 0) e.val) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, EarlyActualProfile rows base y a b c d e := by
  obtain ⟨y,yval,extended⟩ := caps_extend width rows hc (base+13)
    (phase_lt base 13 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) _ entry13
  have q13 : (rows.getD (base+13) []).take 11=[8,6,6,8,7,11,9,12,6,6,y.val] := extended
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 11 (by decide) hw11 11 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11 := aa
  have q14 : (rows.getD (base+14) []).take 11=early14 y a := by
    change (rows.getD (base+14) []).take 11=
      (step 13 ((rows.getD (base+13) []).take 11) a.val).take 11 at forward13
    change (rows.getD (base+14) []).take 11=(step 13 ([8,6,6,8,7,11,9,12,6,6,y.val]) a.val).take 11
    simpa only [q13] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 11 (by decide) hw11 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 11 := bb
  have q15 : (rows.getD (base+15) []).take 11=early15 y a b := by
    change (rows.getD (base+15) []).take 11=
      (step 14 ((rows.getD (base+14) []).take 11) b.val).take 11 at forward14
    change (rows.getD (base+15) []).take 11=(step 14 (early14 y a) b.val).take 11
    simpa only [q14] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 11 (by decide) hw11 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11 := cc
  have q16 : (rows.getD (base+16) []).take 11=early16 y a b c := by
    change (rows.getD (base+16) []).take 11=
      (step 15 ((rows.getD (base+15) []).take 11) c.val).take 11 at forward15
    change (rows.getD (base+16) []).take 11=(step 15 (early15 y a b) c.val).take 11
    simpa only [q15] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 11 (by decide) hw11 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 11 := dd
  have q17 : (rows.getD (base+17) []).take 10=early17 y a b c d := by
    change (rows.getD (base+17) []).take 10=
      (step 16 ((rows.getD (base+16) []).take 11) d.val).take 10 at forward16
    change (rows.getD (base+17) []).take 10=(step 16 (early16 y a b c) d.val).take 10
    simpa only [q16] using forward16
  have gate13 := actual_gate width rows hc (base+13) 10
    (phase_lt base 13 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) y.val a.val 1
    yval.symm acut.symm cut13
  have value15 := take_value _ _ 11 10 (by decide) q15
  have gate15 := actual_gate width rows hc (base+15) 10
    (phase_lt base 15 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    ((early15 y a b).getD 10 0) c.val 1 value15 ccut.symm cut15
  have value17 := take_value _ _ 10 9 (by decide) q17
  have selected17 : MiddleInput ((early17 y a b c d).getD 9 0) e.val := by
    simpa only [value17] using later
  have chosen := early_certificate y a b c d e gate13 gate15 selected17
  have selected : EarlyCases y.val a.val c.val e.val
      ((rows.getD (base+14) []).take 11) ((rows.getD (base+15) []).take 11)
      ((rows.getD (base+16) []).take 11) ((rows.getD (base+17) []).take 10) := by
    simpa only [q14,q15,q16,q17] using chosen
  exact ⟨y,a,b,c,d,{
    yval := yval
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
    selected := selected }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal25FifteenEighth.OriginalProfile rows base k11
  returned : ∃ z : Fin 19, ∃ a b c d e : Fin 2,
    ReturnActualProfile rows base z a b c d e
  middle : ∃ v : Fin 19, ∃ a b c d : Fin 2,
    MiddleActualProfile rows base v a b c d
  early : ∃ y : Fin 19, ∃ a b c d e : Fin 2,
    EarlyActualProfile rows base y a b c d e
  source13 :
    (((rows.getD (base+13) []).getD 10 0=13 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1) ∨
     ((rows.getD (base+13) []).getD 10 0=17 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1) ∨
     ((rows.getD (base+13) []).getD 10 0=13 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0) ∨
     ((rows.getD (base+13) []).getD 10 0=18 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0))
  target17 :
    (((rows.getD (base+17) []).getD 9 0=9 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) ∨
     ((rows.getD (base+17) []).getD 9 0=10 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0))
  cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1
  bounds21 : 13≤(rows.getD (base+21) []).getD 8 0 ∧
    (rows.getD (base+21) []).getD 8 0≤16

theorem caps_original_eleventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal25FifteenEighth.caps_original_fifteen_eighth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤12) hw
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤12) hw
  have hw11 : 11≤width := Nat.le_trans (by decide : 11≤12) hw
  obtain ⟨z,a21,b22,c23,d24,e25,returned⟩ := caps_return_profile
    width rows hc base hb hw9 prior.prior.prior.q21 prior.prior.prior.cut21one
    prior.prior.q25 prior.source
  have returnBounds := return_bounds z.val a21.val c23.val e25.val _ _ _ _ returned.selected
  have lower21 : 11≤(rows.getD (base+21) []).getD 8 0 := by
    simpa only [returned.zval] using returnBounds.2.1
  have upper21 : (rows.getD (base+21) []).getD 8 0≤16 := by
    simpa only [returned.zval] using returnBounds.2.2
  obtain ⟨n,A0,B0,C0,D0,E0,F0,G0,H0,incoming⟩ := prior.joined.backward.prior.2
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=1 :=
    incoming.prior.acut.symm.trans incoming.source_cut
  obtain ⟨v,a17,b18,c19,d20,middle⟩ := caps_middle_profile width rows hc base hb hw10
    prior.prior.prior.q17 cut17 prior.prior.prior.cut19zero lower21 upper21
  have later17 : MiddleInput ((rows.getD (base+17) []).getD 9 0) a17.val := by
    simpa only [middle.vval] using middle.selected.1
  obtain ⟨y,a13,b14,c15,d16,early⟩ := caps_early_profile width rows hc base hb hw11
    prior.joined.backward.q13 prior.joined.backward.cut13 prior.joined.backward.cut15
    a17 middle.acut later17
  have earlyPorts := early_ports y.val a13.val c15.val a17.val _ _ _ _ early.selected
  have source13 :
    (((rows.getD (base+13) []).getD 10 0=13 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1) ∨
     ((rows.getD (base+13) []).getD 10 0=17 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=1) ∨
     ((rows.getD (base+13) []).getD 10 0=13 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0) ∨
     ((rows.getD (base+13) []).getD 10 0=18 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 11=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 11=0)) := by
    simpa only [early.yval,early.acut,early.ccut] using earlyPorts.1
  have strip17 : ((rows.getD (base+17) []).take 10).getD 9 0=
      (rows.getD (base+17) []).getD 9 0 :=
    (take_value (rows.getD (base+17) []) ((rows.getD (base+17) []).take 10)
      10 9 (by decide) rfl).symm
  have target17 :
    (((rows.getD (base+17) []).getD 9 0=9 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=1) ∨
     ((rows.getD (base+17) []).getD 9 0=10 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0)) := by
    simpa only [strip17,early.ecut] using earlyPorts.2
  have small : v.val=9 ∨ v.val=10 := by
    rcases target17 with low | high
    · exact Or.inl (middle.vval.trans low.1)
    · exact Or.inr (middle.vval.trans high.1)
  have middleBounds := middle_target_bounds v.val a17.val b18.val c19.val d20.val
    _ _ _ _ middle.selected small (Nat.le_of_lt_succ c19.isLt)
  have strip21 : ((rows.getD (base+21) []).take 9).getD 8 0=
      (rows.getD (base+21) []).getD 8 0 :=
    (take_value (rows.getD (base+21) []) ((rows.getD (base+21) []).take 9)
      9 8 (by decide) rfl).symm
  have bounds21 : 13≤(rows.getD (base+21) []).getD 8 0 ∧
      (rows.getD (base+21) []).getD 8 0≤16 := by
    simpa only [strip21] using middleBounds
  have lowerZ : 13≤z.val := by
    simpa only [returned.zval] using bounds21.1
  have c23one := return_high_cut z.val a21.val c23.val e25.val _ _ _ _
    returned.selected lowerZ
  have value20 := take_value (rows.getD (base+20) []) ((rows.getD (base+20) []).take 10)
    10 9 (by decide) rfl
  have gate20 := actual_gate width rows hc (base+20) 9
    (phase_lt base 20 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    (((rows.getD (base+20) []).take 10).getD 9 0) d20.val
    (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9)
    value20 middle.dcut.symm rfl
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 :=
    gate20.symm.trans middle.selected.2.1
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0 :=
    returned.acut.symm.trans returned.selected.1
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1 :=
    returned.ccut.symm.trans c23one
  exact ⟨hw,{
    prior := prior
    returned := ⟨z,a21,b22,c23,d24,e25,returned⟩
    middle := ⟨v,a17,b18,c19,d20,middle⟩
    early := ⟨y,a13,b14,c15,d16,a17,early⟩
    source13 := source13
    target17 := target17
    cut20 := cut20
    cut21 := cut21
    cut23 := cut23
    bounds21 := bounds21 }⟩

theorem caps_original_eleventh_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1 ∧
    13≤(rows.getD (base+21) []).getD 8 0 ∧
    (rows.getD (base+21) []).getD 8 0≤16 := by
  obtain ⟨hw,p⟩ := caps_original_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,p,p.cut20,p.cut21,p.cut23,p.bounds21⟩

theorem caps_original_phase17_tenth_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (fourteen : (rows.getD (base+17) []).getD 9 0=14) : False := by
  obtain ⟨_hw,p⟩ := caps_original_eleventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases p.target17 with low | high <;> omega

#print axioms caps_return_profile
#print axioms caps_middle_profile
#print axioms caps_early_profile
#print axioms caps_original_eleventh_profile
#print axioms caps_original_eleventh_ports
#print axioms caps_original_phase17_tenth_fourteen_excluded
end W20ScalarT240.Terminal13ReturnSevenEleventh
