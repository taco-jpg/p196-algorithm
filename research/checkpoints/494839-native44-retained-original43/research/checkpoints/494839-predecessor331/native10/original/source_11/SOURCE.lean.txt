import P196.W20ScalarT240.Terminal33TwoElevenFutureAlgebra
import P196.W20ScalarT240.Terminal29NineFifthActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.Terminal37HighThird

namespace W20ScalarT240.Terminal33TwoElevenFuture
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem second_zero (u v : Nat) (same : 1+4*u+2*v=1) : u=0 ∧ v=0 := by
  omega

private theorem fifteen_one (u : Nat) (same : 11+4*u=15) : u=1 := by omega

private theorem actual33_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    Terminal29NineFifth.Retained33 rows base ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=0 ∧
    highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1 := by
  have small : (rows.getD (base+33) []).take 3=[10,1,2] := by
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
  change x.val=2 at third
  have profile : Terminal33TripleFuture.Profile 0 0 2 a.val c.val h.val
      ((rows.getD (base+34) []).take 3) ((rows.getD (base+35) []).take 3)
      ((rows.getD (base+36) []).take 3) ((rows.getD (base+37) []).take 2) := by
    simpa only [uz,vz,third] using p.reduced
  obtain ⟨ao,cz,hz⟩ :=
    Terminal29NineFifth.one_two_ports 1 a.val c.val h.val _ _ _ _ profile
  exact ⟨retained,p.acut.symm.trans ao,p.ccut.symm.trans cz,p.hcut.symm.trans hz⟩

structure Transport (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4
  q33 : (rows.getD (base+33) []).take 4=[10,1,2,11]
  q34 : (rows.getD (base+34) []).take 4=row34 a
  q35 : (rows.getD (base+35) []).take 4=row35 a b
  q36 : (rows.getD (base+36) []).take 4=row36 a b c
  q37 : (rows.getD (base+37) []).take 3=row37 a b c d

private theorem actual_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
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

def Retained37 (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ u : Fin 2, ∃ x : Fin 19, ∃ a b c d v w : Fin 2,
    Terminal37TripleFuture.ActualProfile rows base u x a b c d v w

structure LateProfile (rows : List (List Nat)) (base : Nat) (k : Fin 2) : Prop where
  prior : Retained37 rows base
  q37 : (rows.getD (base+37) []).take 3=[12,15,13]
  q38 : (rows.getD (base+38) []).take 3=[6,12,8]
  q39 : (rows.getD (base+39) []).take 3=[10,9,11]
  q40 : (rows.getD (base+40) []).take 3=[2,0,3+k.val]
  q41 : (rows.getD (base+41) []).take 2=[2,3+k.val]
  cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=1
  cut41 : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0
  kcut39 : k.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3
  kcut43 : k.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2

private theorem actual_late
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+37) []).take 3=[12,15,13]) :
    ∃ k : Fin 2, LateProfile rows base k := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have same := p.q37.symm.trans entry
  have second := congrArg (fun q : List Nat => q.getD 1 0) same
  change 11+4*u.val=15 at second
  have uo := fifteen_one u.val second
  have third := congrArg (fun q : List Nat => q.getD 2 0) same
  change x.val=13 at third
  have profile : Terminal37TripleFuture.Profile 1 13 a.val b.val c.val v.val w.val
      ((rows.getD (base+38) []).take 3) ((rows.getD (base+39) []).take 3)
      ((rows.getD (base+40) []).take 3) ((rows.getD (base+41) []).take 2) := by
    simpa only [uo,third] using p.reduced
  obtain ⟨ao,vz,wc,q38,q39,q40,q41⟩ :=
    high_thirteen_future a.val b.val c.val v.val w.val _ _ _ _ profile
  exact ⟨c,{
    prior := ⟨u,x,a,b,c,d,v,w,p⟩
    q37 := entry
    q38 := q38
    q39 := q39
    q40 := q40
    q41 := q41
    cut37 := p.acut.symm.trans ao
    cut41 := p.vcut.symm.trans vz
    kcut39 := p.ccut
    kcut43 := wc.symm.trans p.wcut }⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat) (a b c d k : Fin 2) : Prop where
  prior33 : Terminal29NineFifth.Retained33 rows base
  transport : Transport rows base a b c d
  cut33three : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1
  cut35three : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=0
  cut37two : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=1
  azero : a.val=0
  cone : c.val=1
  q34 : (rows.getD (base+34) []).take 4=[1,3,5,2]
  q35 : (rows.getD (base+35) []).take 4=[6,4,8,7]
  q36 : (rows.getD (base+36) []).take 4=[13,8,16,15]
  q37 : (rows.getD (base+37) []).take 3=[12,15,13]
  late : LateProfile rows base k

theorem caps_phase33_two_eleven_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ∃ a b c d k : Fin 2, ActualProfile rows base a b c d k := by
  obtain ⟨prior33,cut33,cut35,cut37⟩ := actual33_ports width rows hc base hb entry
  obtain ⟨a,b,c,d,p⟩ := actual_rows width rows hc base hb entry
  have value := Terminal37HighThird.caps_phase37_high_third_thirteen width rows hc base hb cut37
  have later : (row37 a b c d).getD 2 0=13 :=
    (take_value _ (row37 a b c d) 3 2 (by decide) p.q37).symm.trans value
  have selected : TraceProfile a.val c.val
      ((rows.getD (base+34) []).take 4) ((rows.getD (base+35) []).take 4)
      ((rows.getD (base+36) []).take 4) ((rows.getD (base+37) []).take 3) := by
    rw [p.q34,p.q35,p.q36,p.q37]
    exact certificate a b c d later
  obtain ⟨az,co,q34,q35,q36,q37⟩ := selected
  obtain ⟨k,late⟩ := actual_late width rows hc base hb q37
  exact ⟨a,b,c,d,k,prior33,p,cut33,cut35,cut37,az,co,q34,q35,q36,q37,late⟩

theorem caps_phase33_two_eleven_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ∃ k : Fin 2,
      highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0 ∧
      highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=1 ∧
      highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=1 ∧
      highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0 ∧
      highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=k.val ∧
      highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=k.val ∧
      (rows.getD (base+41) []).take 2=[2,3+k.val] := by
  obtain ⟨a,b,c,d,k,p⟩ := caps_phase33_two_eleven_future width rows hc base hb entry
  exact ⟨k,p.transport.acut.symm.trans p.azero,p.transport.ccut.symm.trans p.cone,
    p.late.cut37,p.late.cut41,p.late.kcut39.symm,p.late.kcut43.symm,p.late.q41⟩

theorem caps_phase25_one_middle_high_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Fin 3)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,5+z.val])
    (high : (rows.getD (base+29) []).getD 4 0=8) :
    6≤width ∧ ∃ a b c d : Fin 2,
      Terminal29NineFifth.MiddleProfile rows base z a b c d ∧
      ∃ e f g h k : Fin 2, ActualProfile rows base e f g h k := by
  obtain ⟨hw,a,b,c,d,p⟩ := Terminal29NineFifth.caps_phase25_one_middle_profile width rows hc base hb z entry
  obtain ⟨e,f,g,h,k,later⟩ :=
    caps_phase33_two_eleven_future width rows hc base hb (p.high_branch high).2.1
  exact ⟨hw,a,b,c,d,p,e,f,g,h,k,later⟩

#print axioms caps_phase33_two_eleven_future
#print axioms caps_phase33_two_eleven_return
#print axioms caps_phase25_one_middle_high_future
end W20ScalarT240.Terminal33TwoElevenFuture
