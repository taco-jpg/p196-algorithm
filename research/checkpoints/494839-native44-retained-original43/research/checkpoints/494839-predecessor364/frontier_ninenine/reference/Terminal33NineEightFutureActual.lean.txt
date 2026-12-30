import P196.W20ScalarT240.Terminal33NineEightFutureAlgebra
import P196.W20ScalarT240.Terminal25FifteenEighthActual
import P196.W20ScalarT240.Terminal33NineFourFutureActual
import P196.W20ScalarT240.Terminal45NineSevenFourClosed

namespace W20ScalarT240.Terminal33NineEightFuture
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

private theorem bit_cases (v : Fin 2) : v.val=0 ∨ v.val=1 := by
  have h := v.isLt
  omega

def FinalPort (z j c y x : Nat) : Prop :=
  ((((z=9 ∧ j=1) ∨ (z=10 ∧ j=0)) ∧ y=2 ∧
      ((x=6 ∧ c=0) ∨ (x=7 ∧ c=1))) ∨
   (z=11 ∧ j=0 ∧ c=1 ∧ y=4 ∧ x=2))

private theorem select_port (z j c y x : Nat)
    (p : Terminal41HighFourthFuture.Port z j c y x)
    (values : z∈[9,10,11]) (eleven : z=11 → j=0) (not_four : x≠4) :
    FinalPort z j c y x := by
  simp only [Terminal41HighFourthFuture.Port,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  unfold FinalPort
  omega

private theorem final_values (z j c y x : Nat) (p : FinalPort z j c y x) :
    x∈[2,6,7] := by
  simp only [FinalPort] at p
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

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
  q33 : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8]
  q34 : (rows.getD (base+34) []).take 6=row34 a
  q35 : (rows.getD (base+35) []).take 6=row35 a b
  q36 : (rows.getD (base+36) []).take 6=row36 a b c
  q37 : (rows.getD (base+37) []).take 5=row37 a b c d
  q38 : (rows.getD (base+38) []).take 5=row38 a b c d e
  q39 : (rows.getD (base+39) []).take 5=row39 a b c d e f
  q40 : (rows.getD (base+40) []).take 5=row40 a b c d e f g
  q41 : (rows.getD (base+41) []).take 4=row41 a b c d e f g h
  selected : Profile a.val c.val e.val g.val h.val j.val
    ((rows.getD (base+34) []).take 6) ((rows.getD (base+35) []).take 6)
    ((rows.getD (base+36) []).take 6) ((rows.getD (base+37) []).take 5)
    ((rows.getD (base+38) []).take 5) ((rows.getD (base+39) []).take 5)
    ((rows.getD (base+40) []).take 5) ((rows.getD (base+41) []).take 4)

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  future : ∃ z : Fin 19, ∃ j b c d : Fin 2,
    Terminal41HighFourthFuture.ActualProfile rows base z j b c d
  transport : ∃ a b c d e f g h j : Fin 2, Transport rows base a b c d e f g h j
  selected : FinalPort
    ((rows.getD (base+41) []).getD 3 0)
    (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4)
    (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4)
    ((rows.getD (base+43) []).getD 3 0)
    ((rows.getD (base+45) []).getD 2 0)
  third45 : (rows.getD (base+45) []).getD 2 0∈[2,6,7]

theorem caps_phase33_nine_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+33) []).take 6=[10,1,2,11,9,8]) :
    ActualProfile rows base := by
  have entry4 : (rows.getD (base+33) []).take 4=[10,1,2,11] := by
    have cropped := congrArg (List.take 4) entry
    simpa only [List.take_take] using cropped
  obtain ⟨z,j,B,C,D,future⟩ := Terminal41HighFourthFuture.caps_phase33_high41_profile
    width rows hc base hb entry4
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have q33 := entry
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 6 := aa
  have q34 : (rows.getD (base+34) []).take 6=row34 a := by
    change (rows.getD (base+34) []).take 6=
      (step 33 ((rows.getD (base+33) []).take 6) a.val).take 6 at forward33
    change (rows.getD (base+34) []).take 6=(step 33 ([10,1,2,11,9,8]) a.val).take 6
    simpa only [q33] using forward33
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
  have coarse41 : (row41 a b c d e f g h).take 3=[2,4,5] := by
    rw [←q41,List.take_take]
    exact future.prior.q41
  have gate41 := actual_gate width rows hc (base+41) 3
    (phase_lt base 41 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 3<6) hw6)
    ((row41 a b c d e f g h).getD 3 0) j.val 1
    (take_value _ _ 4 3 (by decide) q41) future.acut.symm future.prior.cut41_three
  have pure_profile := certificate a b c d e f g h j coarse41 gate41
  have selected : Profile a.val c.val e.val g.val h.val j.val
      ((rows.getD (base+34) []).take 6) ((rows.getD (base+35) []).take 6)
      ((rows.getD (base+36) []).take 6) ((rows.getD (base+37) []).take 5)
      ((rows.getD (base+38) []).take 5) ((rows.getD (base+39) []).take 5)
      ((rows.getD (base+40) []).take 5) ((rows.getD (base+41) []).take 4) := by
    simpa only [q34,q35,q36,q37,q38,q39,q40,q41] using pure_profile
  have transported : Transport rows base a b c d e f g h j := {
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    jcut := future.acut
    q33 := entry
    q34 := q34
    q35 := q35
    q36 := q36
    q37 := q37
    q38 := q38
    q39 := q39
    q40 := q40
    q41 := q41
    selected := selected }
  have values : z.val∈[9,10,11] := by
    have result := fourth_values a.val c.val e.val g.val h.val j.val _ _ _ _ _ _ _ _
      selected (Nat.le_of_lt_succ h.isLt)
    rw [future.q41] at result
    exact result
  have eleven : z.val=11 → j.val=0 := by
    intro hz
    have word : ((rows.getD (base+41) []).take 4).getD 3 0=11 := by
      rw [future.q41]
      exact hz
    have pre := eleven_preimage a.val c.val e.val g.val h.val j.val _ _ _ _ _ _ _ _
      selected word
    rcases bit_cases j with zero | one
    · exact zero
    · exact False.elim (Terminal33NineFourFuture.caps_phase40_nine_trap_excluded
        width rows hc base hb hw5 pre.2
        (hcut.symm.trans pre.1) (future.acut.symm.trans one))
  have not_four : (rows.getD (base+45) []).getD 2 0≠4 := by
    intro four
    have ports45 := edge_ports width (base+45) _ _
      (actual_edge width rows hc (base+45) (phase_lt base 45 hb (by decide)))
    have entry45 : (rows.getD (base+45) []).take 3=[9,7,4] := by
      rw [take_succ_getD _ 2
        (by rw [ports45.1]; exact Nat.lt_of_lt_of_le (by decide : 2<6) hw6),
        future.prior.q45,four]
      rfl
    exact Terminal45NineSevenFourClosed.caps_phase45_nine_seven_four_excluded
      width rows hc base hb entry45
  have value43 := take_value _ _ 4 3 (by decide) future.q43
  have value45 := take_value _ _ 3 2 (by decide) future.q45
  have pure_not_four :
      (Terminal41HighFourthFuture.row45 z j B C D).getD 2 0≠4 := by
    intro four
    exact not_four (value45.trans four)
  have chosen := select_port z.val j.val C.val
    ((Terminal41HighFourthFuture.row43 z j B).getD 3 0)
    ((Terminal41HighFourthFuture.row45 z j B C D).getD 2 0)
    future.selected values eleven pure_not_four
  have physical : FinalPort
      ((rows.getD (base+41) []).getD 3 0)
      (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4)
      (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4)
      ((rows.getD (base+43) []).getD 3 0)
      ((rows.getD (base+45) []).getD 2 0) := by
    simpa only [future.zval,future.acut,future.ccut,←value43,←value45] using chosen
  exact {
    future := ⟨z,j,B,C,D,future⟩
    transport := ⟨a,b,c,d,e,f,g,h,j,transported⟩
    selected := physical
    third45 := final_values _ _ _ _ _ physical }

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal25FifteenEighth.OriginalProfile rows base k11
  future : ActualProfile rows base

theorem caps_original_nine_eight_profile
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
  exact ⟨hw,{
    prior := prior
    future := caps_phase33_nine_eight_profile width rows hc base hb
      (Nat.le_trans (by decide : 6≤12) hw) prior.q33 }⟩

theorem caps_original_phase45_two_six_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧
    (rows.getD (base+45) []).getD 2 0∈[2,6,7] ∧
    FinalPort
      ((rows.getD (base+41) []).getD 3 0)
      (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4)
      (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4)
      ((rows.getD (base+43) []).getD 3 0)
      ((rows.getD (base+45) []).getD 2 0) := by
  obtain ⟨hw,p⟩ := caps_original_nine_eight_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,p.future.third45,p.future.selected⟩

theorem caps_original_phase45_three_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (three : (rows.getD (base+45) []).getD 2 0=3) : False := by
  have values := (caps_original_phase45_two_six_seven
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth).2.1
  have bad : (3:Nat)∈[2,6,7] := by simpa only [three] using values
  exact (by decide : ¬ (3:Nat)∈[2,6,7]) bad

#print axioms caps_phase33_nine_eight_profile
#print axioms caps_original_nine_eight_profile
#print axioms caps_original_phase45_two_six_seven
#print axioms caps_original_phase45_three_excluded
end W20ScalarT240.Terminal33NineEightFuture
