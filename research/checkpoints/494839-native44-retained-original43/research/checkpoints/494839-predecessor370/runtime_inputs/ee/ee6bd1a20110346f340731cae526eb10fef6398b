import P196.W20ScalarT240.Terminal33NineFourClosed

namespace W20ScalarT240.Terminal33NineNineClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward Terminal33NineFourFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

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

private theorem nine_gate_zero (a : Fin 2) (h : (9+a.val)/10=0) : a=0 := by
  apply Fin.ext
  have bound := a.isLt
  change a.val=0
  omega

theorem nine_to_four_row :
    (step 33 [10,1,2,11,9,9] 0).take 6=row34 0 := by
  rfl

theorem caps_phase34_nine_coalesced_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry33 : (rows.getD (base+33) []).take 4=[10,1,2,11])
    (entry34 : (rows.getD (base+34) []).take 6=[1,3,5,2,9,9]) : False := by
  obtain ⟨z,j,B,C,D,future⟩ := Terminal41HighFourthFuture.caps_phase33_high41_profile
    width rows hc base hb entry33
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have q34 : (rows.getD (base+34) []).take 6=row34 0 := entry34
  obtain ⟨b,bb,forward34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 6 := bb
  have q35 : (rows.getD (base+35) []).take 6=row35 0 b := by
    change (rows.getD (base+35) []).take 6=
      (step 34 ((rows.getD (base+34) []).take 6) b.val).take 6 at forward34
    change (rows.getD (base+35) []).take 6=(step 34 (row34 0) b.val).take 6
    simpa only [q34] using forward34
  obtain ⟨c,cc,forward35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6 := cc
  have q36 : (rows.getD (base+36) []).take 6=row36 0 b c := by
    change (rows.getD (base+36) []).take 6=
      (step 35 ((rows.getD (base+35) []).take 6) c.val).take 6 at forward35
    change (rows.getD (base+36) []).take 6=(step 35 (row35 0 b) c.val).take 6
    simpa only [q35] using forward35
  obtain ⟨d,dd,forward36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6 := dd
  have q37 : (rows.getD (base+37) []).take 5=row37 0 b c d := by
    change (rows.getD (base+37) []).take 5=
      (step 36 ((rows.getD (base+36) []).take 6) d.val).take 5 at forward36
    change (rows.getD (base+37) []).take 5=(step 36 (row36 0 b c) d.val).take 5
    simpa only [q36] using forward36
  obtain ⟨e,ee,forward37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 5 (by decide) hw5 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5 := ee
  have q38 : (rows.getD (base+38) []).take 5=row38 0 b c d e := by
    change (rows.getD (base+38) []).take 5=
      (step 37 ((rows.getD (base+37) []).take 5) e.val).take 5 at forward37
    change (rows.getD (base+38) []).take 5=(step 37 (row37 0 b c d) e.val).take 5
    simpa only [q37] using forward37
  obtain ⟨f,ff,forward38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 5 := ff
  have q39 : (rows.getD (base+39) []).take 5=row39 0 b c d e f := by
    change (rows.getD (base+39) []).take 5=
      (step 38 ((rows.getD (base+38) []).take 5) f.val).take 5 at forward38
    change (rows.getD (base+39) []).take 5=(step 38 (row38 0 b c d e) f.val).take 5
    simpa only [q38] using forward38
  obtain ⟨g,gg,forward39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 5 (by decide) hw5 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5 := gg
  have q40 : (rows.getD (base+40) []).take 5=row40 0 b c d e f g := by
    change (rows.getD (base+40) []).take 5=
      (step 39 ((rows.getD (base+39) []).take 5) g.val).take 5 at forward39
    change (rows.getD (base+40) []).take 5=(step 39 (row39 0 b c d e f) g.val).take 5
    simpa only [q39] using forward39
  obtain ⟨h,hh,forward40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 5 (by decide) hw5 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5 := hh
  have q41 : (rows.getD (base+41) []).take 4=row41 0 b c d e f g h := by
    change (rows.getD (base+41) []).take 4=
      (step 40 ((rows.getD (base+40) []).take 5) h.val).take 4 at forward40
    change (rows.getD (base+41) []).take 4=(step 40 (row40 0 b c d e f g) h.val).take 4
    simpa only [q40] using forward40
  have value34 := take_value _ _ 6 5 (by decide) q34
  have value35 := take_value _ _ 6 5 (by decide) q35
  have value41 := take_value _ _ 4 3 (by decide) q41
  have gate34 := actual_gate width rows hc (base+34) 5
    (phase_lt base 34 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((row34 0).getD 5 0) b.val 1 value34 bcut.symm future.prior.prior.cut34
  have gate35 := actual_gate width rows hc (base+35) 5
    (phase_lt base 35 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((row35 0 b).getD 5 0) c.val 0 value35 ccut.symm future.prior.prior.cut35
  have coarse41 : (row41 0 b c d e f g h).take 3=[2,4,5] := by
    rw [←q41,List.take_take]
    exact future.prior.q41
  have gate41 := actual_gate width rows hc (base+41) 3
    (phase_lt base 41 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 3<6) hw6)
    ((row41 0 b c d e f g h).getD 3 0) j.val 1
    value41 future.acut.symm future.prior.cut41_three
  have selected := certificate 0 b c d e f g h j gate34 gate35 coarse41 gate41
  have actual_profile : Profile 0 b.val c.val d.val e.val g.val h.val j.val
      ((rows.getD (base+34) []).take 6) ((rows.getD (base+35) []).take 6)
      ((rows.getD (base+36) []).take 6) ((rows.getD (base+37) []).take 5)
      ((rows.getD (base+38) []).take 5) ((rows.getD (base+39) []).take 5)
      ((rows.getD (base+40) []).take 5) ((rows.getD (base+41) []).take 4) := by
    simpa only [q34,q35,q36,q37,q38,q39,q40,q41] using selected
  obtain ⟨_zero,_one,cZero,_fixed34,fixed35,fixed36,branches⟩ := actual_profile
  rcases branches with low | high
  · obtain ⟨dZero,eZero,_gZero,_q37,_q38,_q39,_q40,_q41⟩ := low
    exact Terminal33NineFourClosed.caps_phase36_nine_low_dead_excluded
      width rows hc base hb hw6 fixed35 fixed36
      (ccut.symm.trans cZero) (dcut.symm.trans dZero) (ecut.symm.trans eZero)
  · obtain ⟨dOne,eOne,_gOne,_jOne,_q37,_q38,_q39,_q40,_q41⟩ := high
    exact Terminal33NineFourFuture.caps_phase36_nine_trap_excluded
      width rows hc base hb hw6 fixed36
      (dcut.symm.trans dOne) (ecut.symm.trans eOne)

theorem caps_phase33_nine_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,9]) : False := by
  have entry4 : (rows.getD (base+33) []).take 4=[10,1,2,11] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  have prior := Terminal33HighRefined.caps_phase33_high_refined_profile
    width rows hc base hb entry4
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6 := aa
  have value33 : (rows.getD (base+33) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry
  have gate33 := actual_gate width rows hc (base+33) 5
    (phase_lt base 33 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    9 a.val 0 value33 acut.symm prior.cut33
  have aZero : a=0 := nine_gate_zero a gate33
  have q34 : (rows.getD (base+34) []).take 6=[1,3,5,2,9,9] := by
    change (rows.getD (base+34) []).take 6=
      (step 33 ((rows.getD (base+33) []).take 6) a.val).take 6 at forward33
    rw [entry,aZero] at forward33
    exact forward33.trans nine_to_four_row
  exact caps_phase34_nine_coalesced_excluded width rows hc base hb hw6 entry4 q34

#print axioms nine_to_four_row
#print axioms caps_phase34_nine_coalesced_excluded
#print axioms caps_phase33_nine_nine_excluded
end W20ScalarT240.Terminal33NineNineClosed
