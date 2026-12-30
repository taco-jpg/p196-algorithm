import P196.W20ScalarT240.Terminal13TenFourteenNinthAlgebra
import P196.W20ScalarT240.Terminal13CommonFourteenReturnActual
import P196.W20ScalarT240.Terminal13NineNineClosedActual

namespace W20ScalarT240.Terminal13TenFourteenNinth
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

structure LateActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  wval : w.val=(rows.getD (base+25) []).getD 8 0
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 9
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9
  q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,17,w.val]
  q26 : (rows.getD (base+26) []).take 9=late26 w a
  q27 : (rows.getD (base+27) []).take 9=late27 w a b
  q28 : (rows.getD (base+28) []).take 9=late28 w a b c
  q29 : (rows.getD (base+29) []).take 8=late29 w a b c d
  selected : LateProfile w.val a.val c.val
    ((rows.getD (base+26) []).take 9) ((rows.getD (base+27) []).take 9)
    ((rows.getD (base+28) []).take 9) ((rows.getD (base+29) []).take 8)

theorem caps_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,17])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1)
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0)
    (value29 : (rows.getD (base+29) []).getD 7 0=14) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, LateActualProfile rows base w a b c d := by
  obtain ⟨w,wval,extended⟩ := caps_extend width rows hc (base+25)
    (phase_lt base 25 hb (by decide)) 8
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) _ entry25
  have q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,17,w.val] :=
    extended
  obtain ⟨a,aa,out25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9 := aa
  have q26 : (rows.getD (base+26) []).take 9=late26 w a := by
    change (rows.getD (base+26) []).take 9=
      (step 25 ((rows.getD (base+25) []).take 9) a.val).take 9 at out25
    change (rows.getD (base+26) []).take 9=
      (step 25 [8,12,10,1,1,7,15,17,w.val] a.val).take 9
    simpa only [q25] using out25
  obtain ⟨b,bb,out26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 9 := bb
  have q27 : (rows.getD (base+27) []).take 9=late27 w a b := by
    change (rows.getD (base+27) []).take 9=
      (step 26 ((rows.getD (base+26) []).take 9) b.val).take 9 at out26
    change (rows.getD (base+27) []).take 9=(step 26 (late26 w a) b.val).take 9
    simpa only [q26] using out26
  obtain ⟨c,cc,out27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9 := cc
  have q28 : (rows.getD (base+28) []).take 9=late28 w a b c := by
    change (rows.getD (base+28) []).take 9=
      (step 27 ((rows.getD (base+27) []).take 9) c.val).take 9 at out27
    change (rows.getD (base+28) []).take 9=(step 27 (late27 w a b) c.val).take 9
    simpa only [q27] using out27
  obtain ⟨d,dd,out28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9 := dd
  have q29 : (rows.getD (base+29) []).take 8=late29 w a b c d := by
    change (rows.getD (base+29) []).take 8=
      (step 28 ((rows.getD (base+28) []).take 9) d.val).take 8 at out28
    change (rows.getD (base+29) []).take 8=(step 28 (late28 w a b c) d.val).take 8
    simpa only [q28] using out28
  have gate25 := actual_gate width rows hc (base+25) 8
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    w.val a.val 1 wval.symm acut.symm cut25
  have value27 := take_value _ _ 9 8 (by decide) q27
  have gate27 := actual_gate width rows hc (base+27) 8
    (phase_lt base 27 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    _ c.val 1 value27 ccut.symm cut27
  have value28 := take_value _ _ 9 8 (by decide) q28
  have gate28 := actual_gate width rows hc (base+28) 8
    (phase_lt base 28 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    _ d.val 0 value28 dcut.symm cut28
  have actual29 := take_value _ _ 8 7 (by decide) q29
  have chosen := late_certificate w a b c d gate25 gate27 gate28
    (actual29.symm.trans value29)
  exact ⟨w,a,b,c,d,{
    wval := wval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q25 := q25
    q26 := q26
    q27 := q27
    q28 := q28
    q29 := q29
    selected := by simpa only [q26,q27,q28,q29] using chosen }⟩

structure EarlyActualProfile (rows : List (List Nat)) (base : Nat)
    (p : Fin 19) (a b c d : Fin 2) : Prop where
  pval : p.val=(rows.getD (base+21) []).getD 9 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,16,p.val]
  q22 : (rows.getD (base+22) []).take 10=early22 p a
  q23 : (rows.getD (base+23) []).take 10=early23 p a b
  q24 : (rows.getD (base+24) []).take 10=early24 p a b c
  q25 : (rows.getD (base+25) []).take 9=early25 p a b c d
  selected : EarlyProfile p.val a.val c.val
    ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
    ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9)

theorem caps_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,16])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 9=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1)
    (values25 : (rows.getD (base+25) []).getD 8 0=12 ∨
      (rows.getD (base+25) []).getD 8 0=16) :
    ∃ p : Fin 19, ∃ a b c d : Fin 2, EarlyActualProfile rows base p a b c d := by
  obtain ⟨p,pval,extended⟩ := caps_extend width rows hc (base+21)
    (phase_lt base 21 hb (by decide)) 9
    (Nat.lt_of_lt_of_le (by decide : 9<10) hw10) _ entry21
  have q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,16,p.val] :=
    extended
  obtain ⟨a,aa,out21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := aa
  have q22 : (rows.getD (base+22) []).take 10=early22 p a := by
    change (rows.getD (base+22) []).take 10=
      (step 21 ((rows.getD (base+21) []).take 10) a.val).take 10 at out21
    change (rows.getD (base+22) []).take 10=
      (step 21 [9,5,13,8,14,16,8,9,16,p.val] a.val).take 10
    simpa only [q21] using out21
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10 := bb
  have q23 : (rows.getD (base+23) []).take 10=early23 p a b := by
    change (rows.getD (base+23) []).take 10=
      (step 22 ((rows.getD (base+22) []).take 10) b.val).take 10 at out22
    change (rows.getD (base+23) []).take 10=(step 22 (early22 p a) b.val).take 10
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 := cc
  have q24 : (rows.getD (base+24) []).take 10=early24 p a b c := by
    change (rows.getD (base+24) []).take 10=
      (step 23 ((rows.getD (base+23) []).take 10) c.val).take 10 at out23
    change (rows.getD (base+24) []).take 10=(step 23 (early23 p a b) c.val).take 10
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10 := dd
  have q25 : (rows.getD (base+25) []).take 9=early25 p a b c d := by
    change (rows.getD (base+25) []).take 9=
      (step 24 ((rows.getD (base+24) []).take 10) d.val).take 9 at out24
    change (rows.getD (base+25) []).take 9=(step 24 (early24 p a b c) d.val).take 9
    simpa only [q24] using out24
  have gate21 := actual_gate width rows hc (base+21) 9
    (phase_lt base 21 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    p.val a.val 0 pval.symm acut.symm cut21
  have value23 := take_value _ _ 10 9 (by decide) q23
  have gate23 := actual_gate width rows hc (base+23) 9
    (phase_lt base 23 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    _ c.val 1 value23 ccut.symm cut23
  have actual25 := take_value _ _ 9 8 (by decide) q25
  have lateValues : (early25 p a b c d).getD 8 0=12 ∨
      (early25 p a b c d).getD 8 0=16 := by
    simpa only [actual25] using values25
  have chosen := early_certificate p a b c d gate21 gate23 lateValues
  exact ⟨p,a,b,c,d,{
    pval := pval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    selected := by simpa only [q22,q23,q24,q25] using chosen }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13ReturnSevenEleventh.OriginalProfile rows base k11
  fourteen : Terminal13CommonFourteenReturn.OriginalProfile rows base k11
  late : ∃ w : Fin 19, ∃ a b c d : Fin 2, LateActualProfile rows base w a b c d
  early : ∃ p : Fin 19, ∃ a b c d : Fin 2, EarlyActualProfile rows base p a b c d
  tenth17 : (rows.getD (base+17) []).getD 9 0=10
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=1
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=0
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=0
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=0
  q17 : (rows.getD (base+17) []).take 10=[10,7,6,8,16,16,8,10,17,10]
  q18 : (rows.getD (base+18) []).take 10=[1,15,12,17,13,13,18,1,16,1]
  q19 : (rows.getD (base+19) []).take 10=[6,7,9,11,12,8,13,10,8,8]
  q20 : (rows.getD (base+20) []).take 10=[12,15,9,3,5,18,7,1,17,17]
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,16,8]
  q22 : (rows.getD (base+22) []).take 10=[18,11,6,18,9,13,18,9,12,18]
  q23 : (rows.getD (base+23) []).take 10=[16,11,8,15,9,4,13,9,3,12]
  q24 : (rows.getD (base+24) []).take 10=[14,3,18,10,9,10,6,9,8,4]
  q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,17,12]
  q26 : (rows.getD (base+26) []).take 9=[17,5,1,3,2,15,11,16,5]
  q27 : (rows.getD (base+27) []).take 9=[14,13,6,4,5,8,8,9,12]
  q28 : (rows.getD (base+28) []).take 9=[9,7,13,8,10,16,17,9,4]
  q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,14]

theorem caps_original_ten_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior,ten,cut17,cut19⟩ :=
    Terminal13NineNineClosed.caps_original_tenth_ten_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have fourteen := (Terminal13CommonFourteenReturn.caps_original_fourteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth).2
  obtain ⟨x29,A29,B30,C31,D32,E33,common⟩ := fourteen.returned
  obtain ⟨v,A17,B18,C19,D20,middle⟩ := prior.middle
  have middleRows := middle_ten v.val A17.val B18.val C19.val D20.val
    _ _ _ _ middle.selected (middle.vval.trans ten) (middle.ccut.trans cut19)
  have q21nine : (rows.getD (base+21) []).take 9=[9,5,13,8,14,16,8,9,16] :=
    middleRows.2.2.2
  have value21 : (rows.getD (base+21) []).getD 8 0=16 :=
    take_value _ _ 9 8 (by decide) q21nine
  obtain ⟨z,A21,B22,C23,D24,E25,returned⟩ := prior.returned
  have returnRows := return_sixteen z.val A21.val C23.val E25.val
    _ _ _ _ returned.selected (returned.zval.trans value21)
  have entry25 : (rows.getD (base+25) []).take 8=[8,12,10,1,1,7,15,17] :=
    returnRows.2.2.2.2.2
  have inlet25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 8=1 :=
    returned.ecut.symm.trans returnRows.2.1
  obtain ⟨w,a25,b26,c27,d28,late⟩ := caps_late_profile
    width rows hc base hb (Nat.le_trans (by decide : 9≤12) hw)
    entry25 inlet25 prior.prior.cut27 prior.prior.cut28 common.value29
  have values25 : (rows.getD (base+25) []).getD 8 0=12 ∨
      (rows.getD (base+25) []).getD 8 0=16 := by
    rcases late.selected.1 with low | high
    · exact Or.inl (late.wval.symm.trans low.1)
    · exact Or.inr (late.wval.symm.trans high.1)
  obtain ⟨p,a21,b22,c23,d24,early⟩ := caps_early_profile
    width rows hc base hb (Nat.le_trans (by decide : 10≤12) hw)
    q21nine prior.cut21 prior.cut23 values25
  obtain ⟨pEight,aOne,cZero,q22,q23,q24,q25⟩ := early.selected
  have value25 : (rows.getD (base+25) []).getD 8 0=12 :=
    take_value _ _ 9 8 (by decide) q25
  have wTwelve : w.val=12 := late.wval.trans value25
  have lateLow : a25.val=0 ∧
      (rows.getD (base+26) []).take 9=[17,5,1,3,2,15,11,16,5] := by
    rcases late.selected.1 with low | high
    · exact low.2
    · have contradiction := wTwelve.symm.trans high.1
      omega
  exact ⟨hw,{
    prior := prior
    fourteen := fourteen
    late := ⟨w,a25,b26,c27,d28,late⟩
    early := ⟨p,a21,b22,c23,d24,early⟩
    tenth17 := ten
    cut17 := cut17
    cut19 := cut19
    cut21 := early.acut.symm.trans aOne
    cut23 := early.ccut.symm.trans cZero
    cut25 := late.acut.symm.trans lateLow.1
    cut27 := late.ccut.symm.trans late.selected.2.1
    q17 := by simpa only [middle.vval,ten] using middle.q17
    q18 := middleRows.1
    q19 := middleRows.2.1
    q20 := middleRows.2.2.1
    q21 := by simpa only [pEight] using early.q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    q26 := lateLow.2
    q27 := late.selected.2.2.1
    q28 := late.selected.2.2.2.1
    q29 := late.selected.2.2.2.2 }⟩

theorem caps_original_ten_fourteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    (rows.getD (base+21) []).getD 9 0=8 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=0 ∧
    (rows.getD (base+25) []).getD 8 0=12 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=0 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=0 := by
  have complete := caps_original_ten_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have p := complete.2
  have value21 : (rows.getD (base+21) []).getD 9 0=8 :=
    take_value _ _ 10 9 (by decide) p.q21
  have value25 : (rows.getD (base+25) []).getD 8 0=12 :=
    take_value _ _ 9 8 (by decide) p.q25
  exact ⟨value21,p.cut21,p.cut23,value25,p.cut25,p.cut27⟩

#print axioms caps_late_profile
#print axioms caps_early_profile
#print axioms caps_original_ten_fourteen_profile
#print axioms caps_original_ten_fourteen_ports
end W20ScalarT240.Terminal13TenFourteenNinth
