import P196.W20ScalarT240.Terminal13NineTenClosedAlgebra
import P196.W20ScalarT240.Terminal13NineTenReturnActual
import P196.W20ScalarT240.Terminal33NineEightFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.Terminal13LowSevenNine
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13NineTenClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤39) : base+t<240 := by omega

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

theorem caps_phase30_equal_eighth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9])
    (q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1)
    (same : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8) :
    False := by
  have edge29 := actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide))
  have edge30 := actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide))
  have next29 : (base+29+1)%240=base+30 := by omega
  have next30 : (base+30+1)%240=base+31 := by omega
  rw [next29] at edge29
  rw [next30] at edge30
  have pred30 : base+30-1=base+29 := by omega
  have edgeA : edgeB width (base+30-1) (rows.getD (base+29) [])
      (rows.getD (base+30) [])=true := by
    simpa only [pred30] using edge29
  have clockA : clock (base+30-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceA : advance (base+30-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+30)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advanceB : advance (base+30)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l29 : Fin 2 := ⟨leftLow (base+29) (cut (base+29)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low29actual : lowCarryAt (rows.getD (base+29) [])
      (leftLow (base+29) (cut (base+29))) 8=0 := by
    unfold lowCarryAt
    rw [q29]
    exact low29 l29
  have lowA : lowCarryAt (rows.getD (base+29) [])
      (leftLow (base+30-1) (cut (base+30-1))) 8=0 := by
    simpa only [pred30] using low29actual
  have highA : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+30-1)) 8=1 := by
    simpa only [pred30] using cut29
  let l30 : Fin 2 := ⟨leftLow (base+30) (cut (base+30)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have lowB : lowCarryAt (rows.getD (base+30) [])
      (leftLow (base+30) (cut (base+30))) 8=1 := by
    unfold lowCarryAt
    rw [q30]
    exact low30 l30
  have ports30 := edge_ports width (base+30) _ _ edge30
  have bit : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=0 ∨
      highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1 := by
    have bound := ports30.2.2.2.2.1 8
    omega
  have value30 : (rows.getD (base+30) []).getD 7 0=9 :=
    take_value _ _ 8 7 (by decide) q30
  have digit := highDigitAt_eq (rows.getD (base+30) []) (scalarCarry (base+30)) 7
    (by rw [ports30.1]; omega)
  rcases bit with zero | one
  · have cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=0 :=
      same.symm.trans zero
    have highC : highCarryAt (rows.getD (base+31) [])
        (scalarCarry ((base+30+1)%240)) 8=0 := by
      simpa only [next30] using cut31
    have prev : highDigitAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7=9 := by
      rw [value30,zero] at digit
      exact digit
    exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+30)
      (rows.getD (base+29) []) (rows.getD (base+30) []) (rows.getD (base+31) [])
      edgeA edge30 clockA advanceA clockB advanceB 8 (by decide) hw8
      lowB zero highC prev
  · have cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1 :=
      same.symm.trans one
    have highC : highCarryAt (rows.getD (base+31) [])
        (scalarCarry ((base+30+1)%240)) 8=1 := by
      simpa only [next30] using cut31
    have prev : highDigitAt (rows.getD (base+30) []) (scalarCarry (base+30)) 7=0 := by
      rw [value30,one] at digit
      exact digit
    exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+30)
      (rows.getD (base+29) []) (rows.getD (base+30) []) (rows.getD (base+31) [])
      edgeA edge30 clockA advanceA clockB advanceB 8 (by decide) hw8
      lowA highA lowB one highC prev

theorem caps_phase30_eighth_sum
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9])
    (q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1) :
    highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8+
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1 := by
  have ports30 := edge_ports width (base+30) _ _
    (actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide)))
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  have bound30 := ports30.2.2.2.2.1 8
  have bound31 := ports31.2.2.2.2.1 8
  have different :
      highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8≠
      highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := by
    intro same
    exact caps_phase30_equal_eighth_excluded width rows hc base hb hw8 q29 q30 cut29 same
  omega

structure FirstActualProfile (rows : List (List Nat)) (base : Nat)
    (i a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 7
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 7
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 7
  q33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,12+i.val]
  q34 : (rows.getD (base+34) []).take 7=first34 i a
  q35 : (rows.getD (base+35) []).take 7=first35 i a b
  q36 : (rows.getD (base+36) []).take 7=first36 i a b c
  q37 : (rows.getD (base+37) []).take 6=first37 i a b c d
  high35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=1

theorem caps_first_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (i : Fin 2)
    (entry33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,12+i.val]) :
    ∃ a b c d : Fin 2, FirstActualProfile rows base i a b c d := by
  obtain ⟨a,aa,out33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 7 (by decide) hw7 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7 := aa
  have q34 : (rows.getD (base+34) []).take 7=first34 i a := by
    change (rows.getD (base+34) []).take 7=
      (step 33 ((rows.getD (base+33) []).take 7) a.val).take 7 at out33
    change (rows.getD (base+34) []).take 7=(step 33 ([10,1,2,11,9,8,12+i.val]) a.val).take 7
    simpa only [entry33] using out33
  obtain ⟨b,bb,out34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 7 (by decide) hw7 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 7 := bb
  have q35 : (rows.getD (base+35) []).take 7=first35 i a b := by
    change (rows.getD (base+35) []).take 7=
      (step 34 ((rows.getD (base+34) []).take 7) b.val).take 7 at out34
    change (rows.getD (base+35) []).take 7=(step 34 (first34 i a) b.val).take 7
    simpa only [q34] using out34
  obtain ⟨c,cc,out35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 7 (by decide) hw7 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 7 := cc
  have q36 : (rows.getD (base+36) []).take 7=first36 i a b c := by
    change (rows.getD (base+36) []).take 7=
      (step 35 ((rows.getD (base+35) []).take 7) c.val).take 7 at out35
    change (rows.getD (base+36) []).take 7=(step 35 (first35 i a b) c.val).take 7
    simpa only [q35] using out35
  obtain ⟨d,dd,out36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 7 := dd
  have q37 : (rows.getD (base+37) []).take 6=first37 i a b c d := by
    change (rows.getD (base+37) []).take 6=
      (step 36 ((rows.getD (base+36) []).take 7) d.val).take 6 at out36
    change (rows.getD (base+37) []).take 6=(step 36 (first36 i a b c) d.val).take 6
    simpa only [q36] using out36
  have rec35 := actual_gate width rows hc (base+35) 6
    (phase_lt base 35 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
    ((first35 i a b).getD 6 0) c.val
    (highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6)
    (take_value _ _ 7 6 (by decide) q35) ccut.symm rfl
  have high35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=1 :=
    rec35.symm.trans (first_high35 i a b c)
  exact ⟨a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q33 := entry33
    q34 := q34
    q35 := q35
    q36 := q36
    q37 := q37
    high35 := high35 }⟩

theorem caps_phase37_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (d : Fin 2)
    (entry37 : (rows.getD (base+37) []).take 6=[12,15,13,10,13,8+d.val])
    (cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0)
    (cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5=0) :
    False := by
  obtain ⟨e,ee,out37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 6 := ee
  have q38 : (rows.getD (base+38) []).take 6=last38 d e := by
    change (rows.getD (base+38) []).take 6=
      (step 37 ((rows.getD (base+37) []).take 6) e.val).take 6 at out37
    change (rows.getD (base+38) []).take 6=(step 37 [12,15,13,10,13,8+d.val] e.val).take 6
    simpa only [entry37] using out37
  obtain ⟨f,ff,out38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 6 (by decide) hw6 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 6 := ff
  have q39 : (rows.getD (base+39) []).take 6=last39 d e f := by
    change (rows.getD (base+39) []).take 6=
      (step 38 ((rows.getD (base+38) []).take 6) f.val).take 6 at out38
    change (rows.getD (base+39) []).take 6=(step 38 (last38 d e) f.val).take 6
    simpa only [q38] using out38
  have ports39 := edge_ports width (base+39) _ _
    (actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 6,
    Nat.lt_succ_of_le (ports39.2.2.2.2.1 6)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 6 := rfl
  have gate37 := actual_gate width rows hc (base+37) 5
    (phase_lt base 37 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    (8+d.val) e.val 0 (take_value _ _ 6 5 (by decide) entry37) ecut.symm cut37
  have gate39 := actual_gate width rows hc (base+39) 5
    (phase_lt base 39 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((last39 d e f).getD 5 0) g.val 0
    (take_value _ _ 6 5 (by decide) q39) gcut.symm cut39
  exact last_excluded d e f g gate37 gate39

theorem caps_phase33_seventh_twelve_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (i : Fin 2)
    (entry33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,12+i.val]) :
    False := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨a,b,c,d,first⟩ := caps_first_profile width rows hc base hb hw7 i entry33
  have entry6 : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8] := by
    have cropped := congrArg (List.take 6) entry33
    simpa only [List.take_take] using cropped
  have prior := Terminal33NineEightFuture.caps_phase33_nine_eight_profile
    width rows hc base hb hw6 entry6
  obtain ⟨oldA,oldB,oldC,oldD,oldE,oldF,oldG,oldH,oldJ,history⟩ := prior.transport
  have oldCone : oldC.val=1 := history.ccut.trans first.high35
  have oldZeros := previous_high_ports oldA.val oldC.val oldE.val oldG.val oldH.val oldJ.val
    _ _ _ _ _ _ _ _ history.selected oldCone
  have cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0 :=
    history.ecut.symm.trans oldZeros.1
  have cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5=0 :=
    history.gcut.symm.trans oldZeros.2
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  let E37 : Fin 2 := ⟨highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 6,
    Nat.lt_succ_of_le (ports37.2.2.2.2.1 6)⟩
  have Ecut : E37.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 6 := rfl
  have gate37 := actual_gate width rows hc (base+37) 5
    (phase_lt base 37 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((first37 i a b c d).getD 5 0) E37.val 0
    (take_value _ _ 6 5 (by decide) first.q37) Ecut.symm cut37
  have chosen := first_certificate i a b c d E37 gate37
  have q37 : (rows.getD (base+37) []).take 6=[12,15,13,10,13,8+d.val] :=
    first.q37.trans chosen.2.2.2.2.2.2
  exact caps_phase37_eight_nine_excluded width rows hc base hb hw6 d q37 cut37 cut39

theorem caps_original_nine_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9)
    (eleven : (rows.getD (base+17) []).getD 10 0=10) : False := by
  obtain ⟨hw,prior⟩ := Terminal13NineTenReturn.caps_original_nine_ten_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine eleven
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤12) hw
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤12) hw
  have sum := caps_phase30_eighth_sum width rows hc base hb hw8
    prior.q29 prior.q30 prior.cut29
  obtain ⟨f,fcut,entry31⟩ := prior.future31
  obtain ⟨g,gg,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 8 (by decide) hw8 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := gg
  have q32 : (rows.getD (base+32) []).take 8=return32 f g := by
    change (rows.getD (base+32) []).take 8=
      (step 31 ((rows.getD (base+31) []).take 8) g.val).take 8 at out31
    change (rows.getD (base+32) []).take 8=
      (step 31 [8,10,9,15,8,10,8,6+f.val] g.val).take 8
    simpa only [entry31] using out31
  obtain ⟨h,hh,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 8 (by decide) hw8 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8 := hh
  have q33 : (rows.getD (base+33) []).take 7=return33 f g h := by
    change (rows.getD (base+33) []).take 7=
      (step 32 ((rows.getD (base+32) []).take 8) h.val).take 7 at out32
    change (rows.getD (base+33) []).take 7=(step 32 (return32 f g) h.val).take 7
    simpa only [q32] using out32
  have opposite : f.val+g.val=1 := by
    rw [fcut,gcut]
    exact sum
  have selected := return_certificate f g h opposite
  have entry33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,12+f.val] :=
    q33.trans selected.2
  exact caps_phase33_seventh_twelve_thirteen_excluded
    width rows hc base hb hw7 f entry33

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13ReturnNineNext.OriginalProfile rows base k11
  eleventh17 : (rows.getD (base+17) []).getD 10 0=9

theorem caps_original_nine_profile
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
  obtain ⟨hw,prior⟩ := Terminal13ReturnNineNext.caps_original_nine_next_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have eleven : (rows.getD (base+17) []).getD 10 0=9 := by
    rcases prior.source17 with nine11 | ten11
    · exact nine11
    · exact False.elim (caps_original_nine_ten_excluded
        width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine ten11)
  exact ⟨hw,{ prior := prior, eleventh17 := eleven }⟩

theorem caps_original_nine_eleventh_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    (rows.getD (base+17) []).getD 10 0=9 := by
  exact (caps_original_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine).2.eleventh17

#print axioms caps_phase30_equal_eighth_excluded
#print axioms caps_phase30_eighth_sum
#print axioms caps_first_profile
#print axioms caps_phase37_eight_nine_excluded
#print axioms caps_phase33_seventh_twelve_thirteen_excluded
#print axioms caps_original_nine_ten_excluded
#print axioms caps_original_nine_profile
#print axioms caps_original_nine_eleventh_nine
end W20ScalarT240.Terminal13NineTenClosed
