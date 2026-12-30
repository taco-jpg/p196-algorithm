import P196.W20ScalarT240.Terminal33OneTenFutureAlgebra
import P196.W20ScalarT240.Terminal29NineFifthActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal33OneTenFuture
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem second_zero (u v : Nat) (same : 1+4*u+2*v=1) : u=0 ∧ v=0 := by
  omega

private theorem eleven_zero (u : Nat) (same : 11+4*u=11) : u=0 := by omega

private theorem bit_zero (w : Fin 2) (hn : w.val≠1) : w.val=0 := by
  have bound := w.isLt
  omega

private theorem actual33_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1,10]) :
    Terminal29NineFifth.Retained33 rows base ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=0 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=0 := by
  have small : (rows.getD (base+33) []).take 3=[10,1,1] := by
    have crop := congrArg (List.take 3) entry
    simpa only [List.take_take] using crop
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have retained : Terminal29NineFifth.Retained33 rows base := ⟨u,v,x,a,b,c,d,h,p⟩
  have same := p.q33.symm.trans small
  have second := congrArg (fun q : List Nat => q.getD 1 0) same
  change 1+4*u.val+2*v.val=1 at second
  obtain ⟨uz,vz⟩ := second_zero u.val v.val second
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change x.val=1 at third
  have profile : Terminal33TripleFuture.Profile 0 0 1 a.val c.val h.val
      ((rows.getD (base+34) []).take 3) ((rows.getD (base+35) []).take 3)
      ((rows.getD (base+36) []).take 3) ((rows.getD (base+37) []).take 2) := by
    simpa only [uz,vz,third] using p.reduced
  obtain ⟨ao,cz,hz⟩ :=
    Terminal29NineFifth.one_two_ports 0 a.val c.val h.val _ _ _ _ profile
  exact ⟨retained,p.acut.symm.trans ao,p.ccut.symm.trans cz,p.hcut.symm.trans hz⟩

structure Transport (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4
  q33 : (rows.getD (base+33) []).take 4=[10,1,1,10]
  q34 : (rows.getD (base+34) []).take 4=row34 a
  q35 : (rows.getD (base+35) []).take 4=row35 a b
  q36 : (rows.getD (base+36) []).take 4=row36 a b c
  q37 : (rows.getD (base+37) []).take 3=row37 a b c d

private theorem actual_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1,10]) :
    ∃ a b c d : Fin 2, Transport rows base a b c d := by
  have hw4 := Terminal25WidthBoundary.caps_width_four width rows hc
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw4 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4 := aa
  have q34 : (rows.getD (base+34) []).take 4=row34 a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at forward33
    simpa only [entry,row34] using forward33
  obtain ⟨b,bb,forward34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) hw4 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4 := bb
  have q35 : (rows.getD (base+35) []).take 4=row35 a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at forward34
    simpa only [q34,row35] using forward34
  obtain ⟨c,cc,forward35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) hw4 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4 := cc
  have q36 : (rows.getD (base+36) []).take 4=row36 a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at forward35
    simpa only [q35,row36] using forward35
  obtain ⟨d,dd,forward36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw4 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4 := dd
  have q37 : (rows.getD (base+37) []).take 3=row37 a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at forward36
    simpa only [q36,row37] using forward36
  exact ⟨a,b,c,d,acut,bcut,ccut,dcut,entry,q34,q35,q36,q37⟩

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+36)-1=base+35 ∧ (base+35+1)%240=base+36 ∧
    (base+36+1)%240=base+37 ∧ base+35<240 ∧ base+36<240 ∧
    clock ((base+36)-1)=0 ∧ advance ((base+36)-1)≠1 ∧
    clock (base+36)=1 ∧ advance (base+36)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low35_zero (l : Nat) (hl : l≤1) : (norm [6,4,6,4] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem low36_one (l : Nat) (hl : l≤1) : (norm [13,8,12,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

private theorem actual_dead_end
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q35 : (rows.getD (base+35) []).take 4=[6,4,6,4])
    (q36 : (rows.getD (base+36) []).take 4=[13,8,12,9])
    (cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=1)
    (cut36 : highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4=1)
    (cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=1) : False := by
  have hw4 := Terminal25WidthBoundary.caps_width_four width rows hc
  obtain ⟨prev,next35,next36,lt35,lt36,clockA,advanceA,clockB,advanceB⟩ := moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+35) lt35
  have edgeA : edgeB width ((base+36)-1) (rows.getD (base+35) [])
      (rows.getD (base+36) [])=true := by simpa only [prev,next35] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+36) lt36
  have edgeB' : edgeB width (base+36) (rows.getD (base+36) [])
      (rows.getD (base+37) [])=true := by simpa only [next36] using edgeB0
  have lowA : lowCarryAt (rows.getD (base+35) [])
      (leftLow ((base+36)-1) (cut ((base+36)-1))) 4=0 := by
    change (norm ((rows.getD (base+35) []).take 4)
      (leftLow ((base+36)-1) (cut ((base+36)-1)))).2=0
    rw [q35]
    exact low35_zero _ (leftLow_le_one _ _)
  have highA : highCarryAt (rows.getD (base+35) []) (scalarCarry ((base+36)-1)) 4=1 := by
    simpa only [prev] using cut35
  have lowB : lowCarryAt (rows.getD (base+36) [])
      (leftLow (base+36) (cut (base+36))) 4=1 := by
    change (norm ((rows.getD (base+36) []).take 4)
      (leftLow (base+36) (cut (base+36)))).2=1
    rw [q36]
    exact low36_one _ (leftLow_le_one _ _)
  have highC : highCarryAt (rows.getD (base+37) [])
      (scalarCarry ((base+36+1)%240)) (4-1)=1 := by
    simpa only [next36] using cut37
  have ports := edge_ports width (base+36) _ _ edgeB'
  have value : (rows.getD (base+36) []).getD 3 0=9 :=
    take_value _ [13,8,12,9] 4 3 (by decide) q36
  have previous : highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) (4-1)=0 := by
    change highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 3=0
    rw [highDigitAt_eq _ _ 3 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw4)]
    change ((rows.getD (base+36) []).getD 3 0+
      highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4)%10=0
    rw [value,cut36]
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+36)
    (rows.getD (base+35) []) (rows.getD (base+36) []) (rows.getD (base+37) [])
    edgeA edgeB' clockA advanceA clockB advanceB 4 (by decide) hw4
    lowA highA lowB cut36 highC previous

private theorem actual_low_three_port
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+37) []).take 3=[12,11,3]) :
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=1 := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have same := p.q37.symm.trans entry
  have second := congrArg (fun q : List Nat => q.getD 1 0) same
  change 11+4*u.val=11 at second
  have uz := eleven_zero u.val second
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change x.val=3 at third
  have profile : Terminal37TripleFuture.Profile 0 3 a.val b.val c.val v.val w.val
      ((rows.getD (base+38) []).take 3) ((rows.getD (base+39) []).take 3)
      ((rows.getD (base+40) []).take 3) ((rows.getD (base+41) []).take 2) := by
    simpa only [uz,third] using p.reduced
  exact p.acut.symm.trans (low_three_port a.val b.val c.val v.val w.val _ _ _ _ profile)

def Retained37 (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ u : Fin 2, ∃ x : Fin 19, ∃ a b c d v w : Fin 2,
    Terminal37TripleFuture.ActualProfile rows base u x a b c d v w

structure LateProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Retained37 rows base
  q37 : (rows.getD (base+37) []).take 3=[12,11,9]
  q38 : (rows.getD (base+38) []).take 3=[6,3,9]
  q39 : (rows.getD (base+39) []).take 3=[10,9,13]
  q40 : (rows.getD (base+40) []).take 3=[2,0,7]
  q41 : (rows.getD (base+41) []).take 2=[2,7]
  cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0
  cut38 : highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3=1
  cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=0
  cut41 : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1
  cut43 : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0

private theorem actual_late
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+37) []).take 3=[12,11,9]) : LateProfile rows base := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have same := p.q37.symm.trans entry
  have second := congrArg (fun q : List Nat => q.getD 1 0) same
  change 11+4*u.val=11 at second
  have uz := eleven_zero u.val second
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change x.val=9 at third
  have profile : Terminal37TripleFuture.Profile 0 9 a.val b.val c.val v.val w.val
      ((rows.getD (base+38) []).take 3) ((rows.getD (base+39) []).take 3)
      ((rows.getD (base+40) []).take 3) ((rows.getD (base+41) []).take 2) := by
    simpa only [uz,third] using p.reduced
  obtain ⟨az,bo,vo,wc,q38,q39,q40,q41⟩ :=
    low_nine_future a.val b.val c.val v.val w.val _ _ _ _ profile
  have wz : w.val=0 := bit_zero w (by
    intro wo
    exact Terminal37TripleFuture.caps_phase41_cuts_not_both_one width rows hc base hb
      ⟨p.vcut.symm.trans vo,p.wcut.symm.trans wo⟩)
  have cz : c.val=0 := wc.symm.trans wz
  exact {
    prior := ⟨u,x,a,b,c,d,v,w,p⟩
    q37 := entry
    q38 := q38
    q39 := q39
    q40 := by simpa only [cz] using q40
    q41 := by simpa only [cz] using q41
    cut37 := p.acut.symm.trans az
    cut38 := p.bcut.symm.trans bo
    cut39 := p.ccut.symm.trans cz
    cut41 := p.vcut.symm.trans vo
    cut43 := p.wcut.symm.trans wz }

structure ActualProfile (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  prior33 : Terminal29NineFifth.Retained33 rows base
  transport : Transport rows base a b c d
  azero : a.val=0
  czero : c.val=0
  q34 : (rows.getD (base+34) []).take 4=[1,3,3,0]
  q35 : (rows.getD (base+35) []).take 4=[6,4,6,3]
  q36 : (rows.getD (base+36) []).take 4=[13,8,12,6]
  q37 : (rows.getD (base+37) []).take 3=[12,11,9]
  late : LateProfile rows base

theorem caps_phase33_one_ten_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1,10]) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  obtain ⟨prior33,_cut33,_cut35,cut37⟩ := actual33_ports width rows hc base hb entry
  obtain ⟨a,b,c,d,p⟩ := actual_rows width rows hc base hb entry
  have cover := Terminal37TripleFuture.caps_phase37_third_cover width rows hc base hb
  rw [cut37,take_value _ (row37 a b c d) 3 2 (by decide) p.q37] at cover
  have selected : TraceProfile a.val c.val d.val
      ((rows.getD (base+34) []).take 4) ((rows.getD (base+35) []).take 4)
      ((rows.getD (base+36) []).take 4) ((rows.getD (base+37) []).take 3) := by
    rw [p.q34,p.q35,p.q36,p.q37]
    exact certificate a b c d cover
  rcases selected with good | bad
  · obtain ⟨az,cz,q34,q35,q36,q37⟩ := good
    exact ⟨a,b,c,d,prior33,p,az,cz,q34,q35,q36,q37,
      actual_late width rows hc base hb q37⟩
  · obtain ⟨_ao,co,do_,q35,q36,q37⟩ := bad
    exact False.elim (actual_dead_end width rows hc base hb q35 q36
      (p.ccut.symm.trans co) (p.dcut.symm.trans do_)
      (actual_low_three_port width rows hc base hb q37))

theorem caps_phase33_one_ten_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1,10]) :
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=0 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0 ∧
    highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3=1 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=0 ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=0 ∧
    (rows.getD (base+41) []).take 2=[2,7] := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase33_one_ten_future width rows hc base hb entry
  exact ⟨p.transport.acut.symm.trans p.azero,p.transport.ccut.symm.trans p.czero,
    p.late.cut37,p.late.cut38,p.late.cut39,p.late.cut41,p.late.cut43,p.late.q41⟩

theorem caps_phase25_one_middle_low_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Fin 3)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5+z.val])
    (low : (rows.getD (base+29) []).getD 4 0=4 ∨ (rows.getD (base+29) []).getD 4 0=9) :
    6≤width ∧ ∃ a b c d : Fin 2,
      Terminal29NineFifth.MiddleProfile rows base z a b c d ∧
      ∃ e f g h : Fin 2, ActualProfile rows base e f g h := by
  obtain ⟨hw,a,b,c,d,p⟩ := Terminal29NineFifth.caps_phase25_one_middle_profile width rows hc base hb z entry
  obtain ⟨e,f,g,h,later⟩ :=
    caps_phase33_one_ten_future width rows hc base hb (p.low_branch low).2.2.2
  exact ⟨hw,a,b,c,d,p,e,f,g,h,later⟩

#print axioms caps_phase33_one_ten_future
#print axioms caps_phase33_one_ten_return
#print axioms caps_phase25_one_middle_low_future
end W20ScalarT240.Terminal33OneTenFuture
