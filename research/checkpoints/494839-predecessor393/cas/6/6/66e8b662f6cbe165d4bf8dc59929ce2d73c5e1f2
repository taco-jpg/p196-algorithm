import P196.W20ScalarT240.Terminal33NineFourFutureAlgebra
import P196.W20ScalarT240.Terminal17ReturnSevenFourteenActual
import P196.W20ScalarT240.Terminal41HighFourthFutureActual
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal33NineFourFuture
open ColumnNormalization Terminal76Boundary ActualPrefixForward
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

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+40-1=base+39 ∧ (base+39+1)%240=base+40 ∧
    (base+40+1)%240=base+41 ∧
    clock (base+40-1)=0 ∧ advance (base+40-1)≠1 ∧
    clock (base+40)=1 ∧ advance (base+40)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase40_nine_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (q39 : (rows.getD (base+39) []).take 5=[10,9,11,10,9])
    (q40 : (rows.getD (base+40) []).take 5=[2,0,4,1,9])
    (h39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5=0)
    (h40 : highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5=0)
    (h41 : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4=0) : False := by
  obtain ⟨prev,next39,next40,clockA,advanceA,clockB,advanceB⟩ := moving_phases base hb
  have raw39 := actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide))
  have edgeA : edgeB width (base+40-1) (rows.getD (base+39) [])
      (rows.getD (base+40) [])=true := by simpa only [prev,next39] using raw39
  have raw40 := actual_edge width rows hc (base+40) (phase_lt base 40 hb (by decide))
  have edgeB' : edgeB width (base+40) (rows.getD (base+40) [])
      (rows.getD (base+41) [])=true := by simpa only [next40] using raw40
  have lowA : lowCarryAt (rows.getD (base+39) [])
      (leftLow (base+39) (cut (base+39))) 5=1 := by
    change (norm ((rows.getD (base+39) []).take 5)
      (leftLow (base+39) (cut (base+39)))).2=1
    rw [q39]
    exact low39_exit _ (leftLow_le_one _ _)
  have lowB : lowCarryAt (rows.getD (base+40) [])
      (leftLow (base+40) (cut (base+40))) 5=0 := by
    change (norm ((rows.getD (base+40) []).take 5)
      (leftLow (base+40) (cut (base+40)))).2=0
    rw [q40]
    exact low40_exit _ (leftLow_le_one _ _)
  have ports40 := edge_ports width (base+40) _ _ edgeB'
  have value40 : (rows.getD (base+40) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q40
  have prevB : highDigitAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4=9 := by
    rw [highDigitAt_eq _ _ 4
      (by rw [ports40.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)]
    change ((rows.getD (base+40) []).getD 4 0+
      highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5)%10=9
    rw [value40,h40]
  exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+40)
    (rows.getD (base+39) []) (rows.getD (base+40) []) (rows.getD (base+41) [])
    edgeA edgeB' clockA advanceA clockB advanceB 5 (by decide) hw5
    (by simpa only [prev] using lowA) (by simpa only [prev] using h39)
    lowB h40 (by simpa only [next40] using h41) prevB

theorem caps_phase40_nine_trap_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (q40 : (rows.getD (base+40) []).take 5=[2,0,4,1,9])
    (h40 : highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5=1)
    (h41 : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4=1) : False := by
  obtain ⟨prev,next39,next40,clockA,advanceA,clockB,advanceB⟩ := moving_phases base hb
  have raw39 := actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide))
  have edgeA : edgeB width (base+40-1) (rows.getD (base+39) [])
      (rows.getD (base+40) [])=true := by simpa only [prev,next39] using raw39
  have raw40 := actual_edge width rows hc (base+40) (phase_lt base 40 hb (by decide))
  have edgeB' : edgeB width (base+40) (rows.getD (base+40) [])
      (rows.getD (base+41) [])=true := by simpa only [next40] using raw40
  have lowB : lowCarryAt (rows.getD (base+40) [])
      (leftLow (base+40) (cut (base+40))) 5=0 := by
    change (norm ((rows.getD (base+40) []).take 5)
      (leftLow (base+40) (cut (base+40)))).2=0
    rw [q40]
    exact low40_exit _ (leftLow_le_one _ _)
  have ports40 := edge_ports width (base+40) _ _ edgeB'
  have value40 : (rows.getD (base+40) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q40
  have prevB : highDigitAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4=0 := by
    rw [highDigitAt_eq _ _ 4
      (by rw [ports40.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)]
    change ((rows.getD (base+40) []).getD 4 0+
      highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5)%10=0
    rw [value40,h40]
  exact MovingColumnTrap.moving_no_trap width (base+40)
    (rows.getD (base+39) []) (rows.getD (base+40) []) (rows.getD (base+41) [])
    edgeA edgeB' clockA advanceA clockB advanceB 5 (by decide) hw5
    lowB h40 (by simpa only [next40] using h41) prevB

private theorem moving36_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+36-1=base+35 ∧ (base+35+1)%240=base+36 ∧
    (base+36+1)%240=base+37 ∧
    clock (base+36-1)=0 ∧ advance (base+36-1)≠1 ∧
    clock (base+36)=1 ∧ advance (base+36)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase36_nine_trap_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q36 : (rows.getD (base+36) []).take 6=[13,8,16,15,4,9])
    (h36 : highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6=1)
    (h37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=1) : False := by
  obtain ⟨prev,next35,next36,clockA,advanceA,clockB,advanceB⟩ := moving36_phases base hb
  have raw35 := actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide))
  have edgeA : edgeB width (base+36-1) (rows.getD (base+35) [])
      (rows.getD (base+36) [])=true := by simpa only [prev,next35] using raw35
  have raw36 := actual_edge width rows hc (base+36) (phase_lt base 36 hb (by decide))
  have edgeB' : edgeB width (base+36) (rows.getD (base+36) [])
      (rows.getD (base+37) [])=true := by simpa only [next36] using raw36
  have lowB : lowCarryAt (rows.getD (base+36) [])
      (leftLow (base+36) (cut (base+36))) 6=0 := by
    change (norm ((rows.getD (base+36) []).take 6)
      (leftLow (base+36) (cut (base+36)))).2=0
    rw [q36]
    exact low36_exit _ (leftLow_le_one _ _)
  have ports36 := edge_ports width (base+36) _ _ edgeB'
  have value36 : (rows.getD (base+36) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q36
  have prevB : highDigitAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5=0 := by
    rw [highDigitAt_eq _ _ 5
      (by rw [ports36.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)]
    change ((rows.getD (base+36) []).getD 5 0+
      highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6)%10=0
    rw [value36,h36]
  exact MovingColumnTrap.moving_no_trap width (base+36)
    (rows.getD (base+35) []) (rows.getD (base+36) []) (rows.getD (base+37) [])
    edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw6
    lowB h36 (by simpa only [next36] using h37) prevB

structure Transport (rows : List (List Nat)) (base : Nat)
    (a b c d e f g h j : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 6
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6
  ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5
  fcut : f.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 5
  gcut : g.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5
  hcut : h.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5
  jcut : j.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4
  q33 : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]
  q34 : (rows.getD (base+34) []).take 6=row34 a
  q35 : (rows.getD (base+35) []).take 6=row35 a b
  q36 : (rows.getD (base+36) []).take 6=row36 a b c
  q37 : (rows.getD (base+37) []).take 5=row37 a b c d
  q38 : (rows.getD (base+38) []).take 5=row38 a b c d e
  q39 : (rows.getD (base+39) []).take 5=row39 a b c d e f
  q40 : (rows.getD (base+40) []).take 5=row40 a b c d e f g
  q41 : (rows.getD (base+41) []).take 4=row41 a b c d e f g h
  selected : Profile a.val b.val c.val d.val e.val g.val h.val j.val
    ((rows.getD (base+34) []).take 6) ((rows.getD (base+35) []).take 6)
    ((rows.getD (base+36) []).take 6) ((rows.getD (base+37) []).take 5)
    ((rows.getD (base+38) []).take 5) ((rows.getD (base+39) []).take 5)
    ((rows.getD (base+40) []).take 5) ((rows.getD (base+41) []).take 4)

def Route (rows : List (List Nat)) (base : Nat) : Prop :=
  (highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6=0 ∧
   highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5=0 ∧
   highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5=0 ∧
   highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5=1 ∧
   highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4=0 ∧
   (rows.getD (base+37) []).take 5=[12,15,13,10,13] ∧
   (rows.getD (base+41) []).take 4=[2,4,5,11] ∧
   highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4=1 ∧
   (rows.getD (base+43) []).getD 3 0=4 ∧
   (rows.getD (base+45) []).getD 2 0=2)

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  transport : ∃ a b c d e f g h j : Fin 2, Transport rows base a b c d e f g h j
  future : ∃ z : Fin 19, ∃ j B C D : Fin 2,
    Terminal41HighFourthFuture.ActualProfile rows base z j B C D
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6=0
  cut34 : highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 6=1
  cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6=0
  route : Route rows base

theorem caps_phase33_nine_four_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]) :
    ∃ a b c d e f g h j : Fin 2, ∃ z : Fin 19, ∃ B C D : Fin 2,
      Transport rows base a b c d e f g h j ∧
      Terminal41HighFourthFuture.ActualProfile rows base z j B C D := by
  have entry4 : (rows.getD (base+33) []).take 4=[10,1,2,11] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  obtain ⟨z,j,B,C,D,future⟩ := Terminal41HighFourthFuture.caps_phase33_high41_profile
    width rows hc base hb entry4
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6 := aa
  have q34 : (rows.getD (base+34) []).take 6=row34 a := by
    change (rows.getD (base+34) []).take 6=
      (step 33 ((rows.getD (base+33) []).take 6) a.val).take 6 at forward33
    change (rows.getD (base+34) []).take 6=(step 33 ([10,1,2,11,9,4]) a.val).take 6
    simpa only [entry] using forward33
  obtain ⟨b,bb,forward34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 6 := bb
  have q35 : (rows.getD (base+35) []).take 6=row35 a b := by
    change (rows.getD (base+35) []).take 6=
      (step 34 ((rows.getD (base+34) []).take 6) b.val).take 6 at forward34
    change (rows.getD (base+35) []).take 6=(step 34 (row34 a) b.val).take 6
    simpa only [q34] using forward34
  obtain ⟨c,cc,forward35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 6 := cc
  have q36 : (rows.getD (base+36) []).take 6=row36 a b c := by
    change (rows.getD (base+36) []).take 6=
      (step 35 ((rows.getD (base+35) []).take 6) c.val).take 6 at forward35
    change (rows.getD (base+36) []).take 6=(step 35 (row35 a b) c.val).take 6
    simpa only [q35] using forward35
  obtain ⟨d,dd,forward36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 6 := dd
  have q37 : (rows.getD (base+37) []).take 5=row37 a b c d := by
    change (rows.getD (base+37) []).take 5=
      (step 36 ((rows.getD (base+36) []).take 6) d.val).take 5 at forward36
    change (rows.getD (base+37) []).take 5=(step 36 (row36 a b c) d.val).take 5
    simpa only [q36] using forward36
  obtain ⟨e,ee,forward37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 5 (by decide) hw5 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 5 := ee
  have q38 : (rows.getD (base+38) []).take 5=row38 a b c d e := by
    change (rows.getD (base+38) []).take 5=
      (step 37 ((rows.getD (base+37) []).take 5) e.val).take 5 at forward37
    change (rows.getD (base+38) []).take 5=(step 37 (row37 a b c d) e.val).take 5
    simpa only [q37] using forward37
  obtain ⟨f,ff,forward38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 5 := ff
  have q39 : (rows.getD (base+39) []).take 5=row39 a b c d e f := by
    change (rows.getD (base+39) []).take 5=
      (step 38 ((rows.getD (base+38) []).take 5) f.val).take 5 at forward38
    change (rows.getD (base+39) []).take 5=(step 38 (row38 a b c d e) f.val).take 5
    simpa only [q38] using forward38
  obtain ⟨g,gg,forward39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 5 (by decide) hw5 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 5 := gg
  have q40 : (rows.getD (base+40) []).take 5=row40 a b c d e f g := by
    change (rows.getD (base+40) []).take 5=
      (step 39 ((rows.getD (base+39) []).take 5) g.val).take 5 at forward39
    change (rows.getD (base+40) []).take 5=(step 39 (row39 a b c d e f) g.val).take 5
    simpa only [q39] using forward39
  obtain ⟨h,hh,forward40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 5 (by decide) hw5 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 5 := hh
  have q41 : (rows.getD (base+41) []).take 4=row41 a b c d e f g h := by
    change (rows.getD (base+41) []).take 4=
      (step 40 ((rows.getD (base+40) []).take 5) h.val).take 4 at forward40
    change (rows.getD (base+41) []).take 4=(step 40 (row40 a b c d e f g) h.val).take 4
    simpa only [q40] using forward40
  have value34 := take_value _ _ 6 5 (by decide) q34
  have value35 := take_value _ _ 6 5 (by decide) q35
  have value41 := take_value _ _ 4 3 (by decide) q41
  have gate34 := actual_gate width rows hc (base+34) 5
    (phase_lt base 34 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((row34 a).getD 5 0) b.val 1 value34 bcut.symm future.prior.prior.cut34
  have gate35 := actual_gate width rows hc (base+35) 5
    (phase_lt base 35 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
    ((row35 a b).getD 5 0) c.val 0 value35 ccut.symm future.prior.prior.cut35
  have coarse41 : (row41 a b c d e f g h).take 3=[2,4,5] := by
    rw [←q41,List.take_take]
    exact future.prior.q41
  have gate41 := actual_gate width rows hc (base+41) 3
    (phase_lt base 41 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 3<6) hw6)
    ((row41 a b c d e f g h).getD 3 0) j.val 1
    value41 future.acut.symm future.prior.cut41_three
  have selected := certificate a b c d e f g h j gate34 gate35 coarse41 gate41
  refine ⟨a,b,c,d,e,f,g,h,j,z,B,C,D,?_,future⟩
  exact {
    acut := acut,bcut := bcut,ccut := ccut,dcut := dcut,
    ecut := ecut,fcut := fcut,gcut := gcut,hcut := hcut,jcut := future.acut,
    q33 := entry,q34 := q34,q35 := q35,q36 := q36,q37 := q37,
    q38 := q38,q39 := q39,q40 := q40,q41 := q41,
    selected := by simpa only [q34,q35,q36,q37,q38,q39,q40,q41] using selected }

theorem caps_phase33_nine_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]) :
    RefinedProfile rows base := by
  obtain ⟨a,b,c,d,e,f,g,h,j,z,B,C,D,transported,future⟩ :=
    caps_phase33_nine_four_transport width rows hc base hb hw6 entry
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have value43 := take_value _ _ 4 3 (by decide) future.q43
  have value45 := take_value _ _ 3 2 (by decide) future.q45
  have actualPort : Terminal41HighFourthFuture.Port
      ((rows.getD (base+41) []).getD 3 0)
      (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4)
      (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4)
      ((rows.getD (base+43) []).getD 3 0)
      ((rows.getD (base+45) []).getD 2 0) := by
    simpa only [future.zval,future.acut,future.ccut,←value43,←value45] using future.selected
  obtain ⟨a0,b1,c0,q34,q35,q36,branches⟩ := transported.selected
  have route : Route rows base := by
    rcases branches with low | high
    · obtain ⟨d0,e0,g0,q37,q38,q39,q40,q41⟩ := low
      have hOne : h.val=1 := by
        rcases bit_cases h.val (Nat.le_of_lt_succ h.isLt) with hZero | hOne
        · have fourth41 : (rows.getD (base+41) []).getD 3 0=10 := by
            have value := take_value _ _ 4 3 (by decide) q41
            simpa only [hZero,Nat.add_zero] using value
          have cut41zero : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4=0 :=
            ten_inlet _ _ _ _ (by simpa only [fourth41] using actualPort)
          exact False.elim (caps_phase40_nine_low_dead_excluded width rows hc base hb hw5
            q39 q40 (transported.gcut.symm.trans g0) (transported.hcut.symm.trans hZero) cut41zero)
        · exact hOne
      have jZero : j.val=0 := by
        rcases bit_cases j.val (Nat.le_of_lt_succ j.isLt) with jZero | jOne
        · exact jZero
        · exact False.elim (caps_phase40_nine_trap_excluded width rows hc base hb hw5 q40
            (transported.hcut.symm.trans hOne) (transported.jcut.symm.trans jOne))
      have fixed41 : (rows.getD (base+41) []).take 4=[2,4,5,11] := by
        simpa only [hOne] using q41
      have fourth41 : (rows.getD (base+41) []).getD 3 0=11 :=
        take_value _ _ 4 3 (by decide) fixed41
      have cut41zero : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4=0 :=
        transported.jcut.symm.trans jZero
      have late := eleven_zero _ _ _
        (by simpa only [fourth41,cut41zero] using actualPort)
      exact ⟨transported.dcut.symm.trans d0,transported.ecut.symm.trans e0,
        transported.gcut.symm.trans g0,transported.hcut.symm.trans hOne,cut41zero,
        q37,fixed41,late.1,late.2.1,late.2.2⟩
    · obtain ⟨d1,e1,g1,j1,q37,q38,q39,q40,q41⟩ := high
      exact False.elim (caps_phase36_nine_trap_excluded width rows hc base hb hw6 q36
        (transported.dcut.symm.trans d1) (transported.ecut.symm.trans e1))
  exact {
    transport := ⟨a,b,c,d,e,f,g,h,j,transported⟩,
    future := ⟨z,j,B,C,D,future⟩,
    cut33 := transported.acut.symm.trans a0,
    cut34 := transported.bcut.symm.trans b1,
    cut35 := transported.ccut.symm.trans c0,
    route := route }

theorem caps_phase33_nine_four_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,4]) :
    RefinedProfile rows base ∧
    (rows.getD (base+41) []).take 4=[2,4,5,11] ∧
    (rows.getD (base+45) []).getD 2 0=2 := by
  have p := caps_phase33_nine_four_profile width rows hc base hb hw6 entry
  obtain ⟨_,_,_,_,_,_,q41,_,_,third45⟩ := p.route
  exact ⟨p,q41,third45⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal17ReturnSevenFourteen.OriginalProfile rows base k11
  future : RefinedProfile rows base

theorem caps_original_seven_fourteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7)
    (hseven25 : (rows.getD (base+25) []).getD 6 0=14) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal17ReturnSevenFourteen.caps_original_seven_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 hseven25
  have future := caps_phase33_nine_four_profile width rows hc base hb
    (Nat.le_trans (by decide : 6≤11) hw) prior.q33
  exact ⟨hw,{prior := prior,future := future}⟩

theorem caps_original_seven_fourteen_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7)
    (hseven25 : (rows.getD (base+25) []).getD 6 0=14) :
    11≤width ∧ OriginalProfile rows base k11 ∧ Route rows base := by
  obtain ⟨hw,p⟩ := caps_original_seven_fourteen_future
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25 hseven25
  exact ⟨hw,p,p.future.route⟩

#print axioms caps_phase36_nine_trap_excluded
#print axioms caps_phase40_nine_low_dead_excluded
#print axioms caps_phase40_nine_trap_excluded
#print axioms caps_phase33_nine_four_transport
#print axioms caps_phase33_nine_four_profile
#print axioms caps_phase33_nine_four_ports
#print axioms caps_original_seven_fourteen_future
#print axioms caps_original_seven_fourteen_future_ports
end W20ScalarT240.Terminal33NineFourFuture
