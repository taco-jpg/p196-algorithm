import P196.W20ScalarT240.Terminal13NineNineClosedAlgebra
import P196.W20ScalarT240.Terminal13NineNineSixActual
import P196.W20ScalarT240.Terminal13ReturnTenLow19ClosedActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13NineNineClosed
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

structure FirstActualProfile (rows : List (List Nat)) (base : Nat)
    (p : Fin 10) (a b c d e : Fin 2) : Prop where
  pval : p.val=(rows.getD (base+21) []).getD 10 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 11
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 11
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 11
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 11
  ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10
  q21 : (rows.getD (base+21) []).take 11=[9,5,13,8,14,16,8,9,13,6,p.val]
  q22 : (rows.getD (base+22) []).take 11=first22 p a
  q23 : (rows.getD (base+23) []).take 11=first23 p a b
  q24 : (rows.getD (base+24) []).take 11=first24 p a b c
  q25 : (rows.getD (base+25) []).take 10=first25 p a b c d
  selected : FirstProfile p.val a.val c.val e.val
    (first22 p a) (first23 p a b) (first24 p a b c) (first25 p a b c d)

theorem caps_phase21_eleventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (entry21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=1)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1) :
    ∃ p : Fin 10, ∃ a b c d e : Fin 2, FirstActualProfile rows base p a b c d e := by
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+21)
    (phase_lt base 21 hb (by decide)) 10
    (Nat.lt_of_lt_of_le (by decide : 10<11) hw11) _ entry21
  obtain ⟨a,aa,out21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 11 (by decide) hw11 11 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 11 := aa
  have gx := actual_gate width rows hc (base+21) 10
    (phase_lt base 21 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    x.val a.val 0 xval.symm acut.symm cut21
  have xp : x.val<10 := by omega
  let p : Fin 10 := ⟨x.val,xp⟩
  have pval : p.val=(rows.getD (base+21) []).getD 10 0 := xval
  have q21 : (rows.getD (base+21) []).take 11=[9,5,13,8,14,16,8,9,13,6,p.val] :=
    extended
  have q22 : (rows.getD (base+22) []).take 11=first22 p a := by
    change (rows.getD (base+22) []).take 11=
      (step 21 ((rows.getD (base+21) []).take 11) a.val).take 11 at out21
    change (rows.getD (base+22) []).take 11=
      (step 21 [9,5,13,8,14,16,8,9,13,6,p.val] a.val).take 11
    simpa only [q21] using out21
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 11 (by decide) hw11 11 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 11 := bb
  have q23 : (rows.getD (base+23) []).take 11=first23 p a b := by
    change (rows.getD (base+23) []).take 11=
      (step 22 ((rows.getD (base+22) []).take 11) b.val).take 11 at out22
    change (rows.getD (base+23) []).take 11=(step 22 (first22 p a) b.val).take 11
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 11 (by decide) hw11 11 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 11 := cc
  have q24 : (rows.getD (base+24) []).take 11=first24 p a b c := by
    change (rows.getD (base+24) []).take 11=
      (step 23 ((rows.getD (base+23) []).take 11) c.val).take 11 at out23
    change (rows.getD (base+24) []).take 11=(step 23 (first23 p a b) c.val).take 11
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 11 (by decide) hw11 10 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 11 := dd
  have q25 : (rows.getD (base+25) []).take 10=first25 p a b c d := by
    change (rows.getD (base+25) []).take 10=
      (step 24 ((rows.getD (base+24) []).take 11) d.val).take 10 at out24
    change (rows.getD (base+25) []).take 10=(step 24 (first24 p a b c) d.val).take 10
    simpa only [q24] using out24
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 10)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10 := rfl
  have gate21 : (p.val+a.val)/10=0 := gx
  have gate23 := actual_gate width rows hc (base+23) 10
    (phase_lt base 23 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
    ((first23 p a b).getD 10 0) c.val 1
    (take_value _ _ 11 10 (by decide) q23) ccut.symm cut23
  have gate25 := actual_gate width rows hc (base+25) 9
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<11) hw11)
    ((first25 p a b c d).getD 9 0) e.val 1
    (take_value _ _ 10 9 (by decide) q25) ecut.symm cut25
  exact ⟨p,a,b,c,d,e,{
    pval := pval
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
    selected := first_certificate p a b c d e gate21 gate23 gate25 }⟩

theorem caps_phase25_tenth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (i : Fin 2)
    (entry25 : (rows.getD (base+25) []).take 10=[8,12,10,1,1,7,15,13,6,9+i.val])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 9=1)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=0)
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1)
    (cut30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1) :
    False := by
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10
  obtain ⟨a,aa,out25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 10 := aa
  have q26 : (rows.getD (base+26) []).take 10=late26 i a := by
    change (rows.getD (base+26) []).take 10=
      (step 25 ((rows.getD (base+25) []).take 10) a.val).take 10 at out25
    change (rows.getD (base+26) []).take 10=(step 25 ([8,12,10,1,1,7,15,13,6,9+i.val]) a.val).take 10
    simpa only [entry25] using out25
  obtain ⟨b,bb,out26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 10 := bb
  have q27 : (rows.getD (base+27) []).take 10=late27 i a b := by
    change (rows.getD (base+27) []).take 10=
      (step 26 ((rows.getD (base+26) []).take 10) b.val).take 10 at out26
    change (rows.getD (base+27) []).take 10=(step 26 (late26 i a) b.val).take 10
    simpa only [q26] using out26
  obtain ⟨c,cc,out27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 10 := cc
  have q28 : (rows.getD (base+28) []).take 10=late28 i a b c := by
    change (rows.getD (base+28) []).take 10=
      (step 27 ((rows.getD (base+27) []).take 10) c.val).take 10 at out27
    change (rows.getD (base+28) []).take 10=(step 27 (late27 i a b) c.val).take 10
    simpa only [q27] using out27
  obtain ⟨d,dd,out28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 10 := dd
  have q29 : (rows.getD (base+29) []).take 9=late29 i a b c d := by
    change (rows.getD (base+29) []).take 9=
      (step 28 ((rows.getD (base+28) []).take 10) d.val).take 9 at out28
    change (rows.getD (base+29) []).take 9=(step 28 (late28 i a b c) d.val).take 9
    simpa only [q28] using out28
  obtain ⟨e,ee,out29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 9 (by decide) hw9 9 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 9 := ee
  have q30 : (rows.getD (base+30) []).take 9=late30 i a b c d e := by
    change (rows.getD (base+30) []).take 9=
      (step 29 ((rows.getD (base+29) []).take 9) e.val).take 9 at out29
    change (rows.getD (base+30) []).take 9=(step 29 (late29 i a b c d) e.val).take 9
    simpa only [q29] using out29
  obtain ⟨f,ff,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 9 (by decide) hw9 9 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 9 := ff
  have q31 : (rows.getD (base+31) []).take 9=late31 i a b c d e f := by
    change (rows.getD (base+31) []).take 9=
      (step 30 ((rows.getD (base+30) []).take 9) f.val).take 9 at out30
    change (rows.getD (base+31) []).take 9=(step 30 (late30 i a b c d e) f.val).take 9
    simpa only [q30] using out30
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 9,
    Nat.lt_succ_of_le (ports31.2.2.2.2.1 9)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 9 := rfl
  have gate25 := actual_gate width rows hc (base+25) 9
    (phase_lt base 25 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    (9+i.val) a.val 1 (take_value _ _ 10 9 (by decide) entry25) acut.symm cut25
  have gate27 := actual_gate width rows hc (base+27) 9
    (phase_lt base 27 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    ((late27 i a b).getD 9 0) c.val 0
    (take_value _ _ 10 9 (by decide) q27) ccut.symm cut27
  have gate29 := actual_gate width rows hc (base+29) 8
    (phase_lt base 29 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<10) hw10)
    ((late29 i a b c d).getD 8 0) e.val 1
    (take_value _ _ 9 8 (by decide) q29) ecut.symm cut29
  have gate30 := actual_gate width rows hc (base+30) 8
    (phase_lt base 30 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<10) hw10)
    ((late30 i a b c d e).getD 8 0) f.val 1
    (take_value _ _ 9 8 (by decide) q30) fcut.symm cut30
  have gate31 := actual_gate width rows hc (base+31) 8
    (phase_lt base 31 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<10) hw10)
    ((late31 i a b c d e f).getD 8 0) g.val 1
    (take_value _ _ 9 8 (by decide) q31) gcut.symm cut31
  exact late_excluded i a b c d e f g gate25 gate27 gate29 gate30 gate31

theorem caps_original_tenth_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) : False := by
  obtain ⟨hw,prior⟩ := Terminal13NineNineSix.caps_original_nine_six_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  obtain ⟨p,a,b,c,d,e,first⟩ := caps_phase21_eleventh_profile
    width rows hc base hb (Nat.le_trans (by decide : 11≤12) hw)
    prior.prior.prior.q21 prior.prior.cut21 prior.cut23 prior.prior.cut25
  have entry25 : (rows.getD (base+25) []).take 10=
      [8,12,10,1,1,7,15,13,6,9+c.val] :=
    first.q25.trans first.selected.2.2.2.2.2.2
  exact caps_phase25_tenth_excluded
    width rows hc base hb (Nat.le_trans (by decide : 10≤12) hw) c entry25
    prior.prior.cut25 prior.cut27 prior.cut29 prior.cut30 prior.cut31

theorem caps_original_tenth_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧
    Terminal13ReturnSevenEleventh.OriginalProfile rows base k11 ∧
    (rows.getD (base+17) []).getD 9 0=10 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 10=0 ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 10=1 := by
  obtain ⟨hw,prior,selected⟩ := Terminal13ReturnTenLow19Closed.caps_original_tenth_refined_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases selected with low | high
  · exact False.elim (caps_original_tenth_nine_excluded
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth low.1)
  · exact ⟨hw,prior,high⟩

#print axioms caps_phase21_eleventh_profile
#print axioms caps_phase25_tenth_excluded
#print axioms caps_original_tenth_nine_excluded
#print axioms caps_original_tenth_ten_profile
end W20ScalarT240.Terminal13NineNineClosed
