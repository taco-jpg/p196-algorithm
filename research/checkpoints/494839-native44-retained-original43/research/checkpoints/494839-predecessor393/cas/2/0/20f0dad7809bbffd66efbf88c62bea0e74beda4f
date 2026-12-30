import P196.W20ScalarT240.Terminal21ThirteenTenthFiveClosedAlgebra
import P196.W20ScalarT240.Terminal13ReturnNineNextActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal21ThirteenTenthFiveClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤29) : base+t<240 := by omega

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

theorem caps_phase25_ninth_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,4])
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1)
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0) :
    False := by
  obtain ⟨a,aa,out25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 9 (by decide) hw9 9 (by decide)
  have q26 : (rows.getD (base+26) []).take 9=four26 a := by
    change (rows.getD (base+26) []).take 9=
      (step 25 ((rows.getD (base+25) []).take 9) a.val).take 9 at out25
    change (rows.getD (base+26) []).take 9=
      (step 25 [8,12,10,1,1,7,15,13,4] a.val).take 9
    simpa only [entry25] using out25
  obtain ⟨b,bb,out26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 9 (by decide) hw9 9 (by decide)
  have q27 : (rows.getD (base+27) []).take 9=four27 a b := by
    change (rows.getD (base+27) []).take 9=
      (step 26 ((rows.getD (base+26) []).take 9) b.val).take 9 at out26
    change (rows.getD (base+27) []).take 9=(step 26 (four26 a) b.val).take 9
    simpa only [q26] using out26
  obtain ⟨c,cc,out27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9 := cc
  have q28 : (rows.getD (base+28) []).take 9=four28 a b c := by
    change (rows.getD (base+28) []).take 9=
      (step 27 ((rows.getD (base+27) []).take 9) c.val).take 9 at out27
    change (rows.getD (base+28) []).take 9=(step 27 (four27 a b) c.val).take 9
    simpa only [q27] using out27
  have ports28 := edge_ports width (base+28) _ _
    (actual_edge width rows hc (base+28) (phase_lt base 28 hb (by decide)))
  let d : Fin 2 := ⟨highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9,
    Nat.lt_succ_of_le (ports28.2.2.2.2.1 9)⟩
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 9 := rfl
  have gate27 := actual_gate width rows hc (base+27) 8
    (phase_lt base 27 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    ((four27 a b).getD 8 0) c.val 1
    (take_value _ _ 9 8 (by decide) q27) ccut.symm cut27
  have gate28 := actual_gate width rows hc (base+28) 8
    (phase_lt base 28 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    ((four28 a b c).getD 8 0) d.val 0
    (take_value _ _ 9 8 (by decide) q28) dcut.symm cut28
  exact four_excluded a b c d gate27 gate28

structure FirstActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,5]
  q22 : (rows.getD (base+22) []).take 10=first22 a
  q23 : (rows.getD (base+23) []).take 10=first23 a b
  q24 : (rows.getD (base+24) []).take 10=first24 a b c
  q25 : (rows.getD (base+25) []).take 9=first25 a b c d
  selected : FirstProfile a.val c.val
    ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
    ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9)

theorem caps_phase21_tenth_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,5])
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1) :
    ∃ a b c d : Fin 2, FirstActualProfile rows base a b c d := by
  obtain ⟨a,aa,out21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 10 := aa
  have q22 : (rows.getD (base+22) []).take 10=first22 a := by
    change (rows.getD (base+22) []).take 10=
      (step 21 ((rows.getD (base+21) []).take 10) a.val).take 10 at out21
    change (rows.getD (base+22) []).take 10=
      (step 21 [9,5,13,8,14,16,8,9,13,5] a.val).take 10
    simpa only [entry21] using out21
  obtain ⟨b,bb,out22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 10 := bb
  have q23 : (rows.getD (base+23) []).take 10=first23 a b := by
    change (rows.getD (base+23) []).take 10=
      (step 22 ((rows.getD (base+22) []).take 10) b.val).take 10 at out22
    change (rows.getD (base+23) []).take 10=(step 22 (first22 a) b.val).take 10
    simpa only [q22] using out22
  obtain ⟨c,cc,out23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10 := cc
  have q24 : (rows.getD (base+24) []).take 10=first24 a b c := by
    change (rows.getD (base+24) []).take 10=
      (step 23 ((rows.getD (base+23) []).take 10) c.val).take 10 at out23
    change (rows.getD (base+24) []).take 10=(step 23 (first23 a b) c.val).take 10
    simpa only [q23] using out23
  obtain ⟨d,dd,out24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 10 := dd
  have q25 : (rows.getD (base+25) []).take 9=first25 a b c d := by
    change (rows.getD (base+25) []).take 9=
      (step 24 ((rows.getD (base+24) []).take 10) d.val).take 9 at out24
    change (rows.getD (base+25) []).take 9=(step 24 (first24 a b c) d.val).take 9
    simpa only [q24] using out24
  have gate23 := actual_gate width rows hc (base+23) 9
    (phase_lt base 23 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
    ((first23 a b).getD 9 0) c.val 1
    (take_value _ _ 10 9 (by decide) q23) ccut.symm cut23
  have chosen := first_certificate a b c d gate23
  have selected : FirstProfile a.val c.val
      ((rows.getD (base+22) []).take 10) ((rows.getD (base+23) []).take 10)
      ((rows.getD (base+24) []).take 10) ((rows.getD (base+25) []).take 9) := by
    simpa only [q22,q23,q24,q25] using chosen
  exact ⟨a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q21 := entry21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    selected := selected }⟩

theorem caps_phase21_tenth_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,5])
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 9=1)
    (cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 8=1)
    (cut28 : highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 8=0) :
    False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase21_tenth_five_profile
    width rows hc base hb hw10 entry21 cut23
  have q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,4] :=
    p.selected.2.2.2.2.2
  exact caps_phase25_ninth_four_excluded width rows hc base hb
    (Nat.le_trans (by decide : 9≤10) hw10) q25 cut27 cut28

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13ReturnNineNext.OriginalProfile rows base k11
  eleventh17 : (rows.getD (base+17) []).getD 10 0=9
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=1
  q21 : (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6]

theorem caps_original_nine_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9)
    (eleven : (rows.getD (base+17) []).getD 10 0=9) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13ReturnNineNext.caps_original_nine_next_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤12) hw
  have future :
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=1 ∧
      (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6] := by
    rcases prior.future21 with first | second
    · obtain ⟨c,ccut,q21⟩ := first.2
      have nonzero : c.val≠0 := by
        intro zero
        have entry21 : (rows.getD (base+21) []).take 10=
            [9,5,13,8,14,16,8,9,13,5] := by
          simpa only [zero] using q21
        exact caps_phase21_tenth_five_excluded width rows hc base hb hw10
          entry21 prior.prior.cut23 prior.prior.prior.cut27 prior.prior.prior.cut28
      have one : c.val=1 := by
        have bound := c.isLt
        omega
      have entry21 : (rows.getD (base+21) []).take 10=
          [9,5,13,8,14,16,8,9,13,6] := by
        simpa only [one] using q21
      exact ⟨ccut.symm.trans one,entry21⟩
    · have impossible : (9 : Nat)=10 := eleven.symm.trans second.1
      omega
  exact ⟨hw,{
    prior := prior
    eleventh17 := eleven
    cut19 := future.1
    q21 := future.2 }⟩

theorem caps_original_nine_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9)
    (eleven : (rows.getD (base+17) []).getD 10 0=9) :
    12≤width ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 11=1 ∧
    (rows.getD (base+21) []).take 10=[9,5,13,8,14,16,8,9,13,6] := by
  obtain ⟨hw,p⟩ := caps_original_nine_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine eleven
  exact ⟨hw,p.cut19,p.q21⟩

#print axioms caps_phase25_ninth_four_excluded
#print axioms caps_phase21_tenth_five_profile
#print axioms caps_phase21_tenth_five_excluded
#print axioms caps_original_nine_nine_profile
#print axioms caps_original_nine_nine_ports
end W20ScalarT240.Terminal21ThirteenTenthFiveClosed
