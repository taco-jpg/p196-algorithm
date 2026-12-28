import P196.W20ScalarT240.Terminal17FifteenFutureAlgebra
import P196.W20ScalarT240.Terminal17HighSixthActual
import P196.W20ScalarT240.Terminal25TenFullActual
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal17FifteenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem width_bounds (width : Nat) (hw : 6≤width) :
    5≤width ∧ 4≤width ∧ 4<width ∧ 5<width := by omega

private theorem cut_index_lt (width n : Nat) (hn : 0<n) (hw : n≤width) :
    n-1<width := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

private theorem source_fifteen (j : Fin 5)
    (hv : Terminal17HighSixth.sourceFifth j=15) : j=3 := by
  have choices : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  rcases choices with z | o | two | three | four
  · simp [Terminal17HighSixth.sourceFifth,z] at hv
  · simp [Terminal17HighSixth.sourceFifth,o] at hv
  · simp [Terminal17HighSixth.sourceFifth,two] at hv
  · exact Fin.ext three
  · simp [Terminal17HighSixth.sourceFifth,four] at hv

def ActualRoute (rows : List (List Nat)) (base : Nat) (r : Fin 3) : Prop :=
  RouteData r
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    ((rows.getD (base+20) []).take 5) ((rows.getD (base+21) []).take 4)
    ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
    ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3)

def Future (rows : List (List Nat)) (base : Nat) (r : Fin 3) : Prop :=
  if r.val=1 then Terminal25OtherFourth.ActualProfile rows base 14
  else Terminal25TenFull.ActualProfile rows base

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (r : Fin 3) (x t : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  original : Terminal17HighSixth.ActualProfile rows base (3 : Fin 5) x a b c d e f
  coarse : ActualRoute rows base r
  tval : t.val=(rows.getD (base+21) []).getD 4 0
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,6+r.val,t.val]
  q22 : (rows.getD (base+22) []).take 5=tail22 r t e
  q23 : (rows.getD (base+23) []).take 5=tail23 r t e f
  q24 : (rows.getD (base+24) []).take 5=tail24 r t e f g
  q25 : (rows.getD (base+25) []).take 4=tail25 r t e f g h
  gate21 : (t.val+e.val)/10=cut21 r
  gate23 : ((tail23 r t e f).getD 4 0+g.val)/10=cut23 r
  fourth_values : FourthValues r ((tail25 r t e f g h).getD 3 0)
  selection : TailSelected r.val t.val e.val f.val g.val h.val
  future : Future rows base r

private theorem actual_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (r : Fin 3) (p : ActualRoute rows base r) : Future rows base r := by
  by_cases hr : r.val=1
  · have q25 : (rows.getD (base+25) []).take 3=[8,12,14] := by
      simpa only [third25,if_pos hr] using p.row25
    have next := Terminal25OtherFourth.caps_phase25_fourteen_profile
      width rows hc base hb hw q25
    simpa only [Future,if_pos hr] using next
  · have v25 : (rows.getD (base+25) []).getD 2 0=10 := by
      simpa only [third25,if_neg hr] using
        (take_value _ _ 3 2 (by decide) p.row25)
    have next := Terminal25TenFull.caps_phase25_ten_full_profile
      width rows hc base hb v25
    simpa only [Future,if_neg hr] using next

private theorem actual_fourth_values (rows : List (List Nat)) (base : Nat)
    (r : Fin 3) (p : Future rows base r) :
    FourthValues r ((rows.getD (base+25) []).getD 3 0) := by
  by_cases hr : r.val=1
  · have q : Terminal25OtherFourth.ActualProfile rows base 14 := by
      simpa only [Future,if_pos hr] using p
    exact fourteen_fourth_values r hr _ _ _ _ _ _ _ _ _ q
  · have q : Terminal25TenFull.ActualProfile rows base := by
      simpa only [Future,if_neg hr] using p
    exact ten_fourth_values r hr _ _ _ _ _ _ _ _ q

theorem caps_low11_high13_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ∃ r : Fin 3, ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base r x t a b c d e f g h := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨hw5,hw4,lt4,_lt5⟩ := width_bounds width hw6
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ :=
    Terminal17HighSixth.caps_low11_high13_sixth_profile
      width rows hc base hb k11 hentry h13one
  have jthree : j=3 := source_fifteen j (p.jval.trans hv)
  subst j
  have first := Terminal17ElevenHighFifth.caps_low11_high13_fifth_profile
    width rows hc base hb k11 hentry h13one
  unfold Terminal17ElevenHighFifth.ActualProfile at first
  rw [hv] at first
  have late := Terminal21ThirteenLowFourth.caps_low11_high13_fourth_profile
    width rows hc base hb k11 hentry h13one
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  obtain ⟨r,coarse⟩ := route_certificate
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ first
    (by simpa only [take_getD _ 4 3 (by decide)] using late.1)
    (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have route : ActualRoute rows base r := coarse
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let v : Nat := (rows.getD (base+21) []).getD 4 0
  have q21v : (rows.getD (base+21) []).take 5=[9,5,13,6+r.val,v] := by
    calc
      _ = (rows.getD (base+21) []).take 4 ++ [v] :=
        take_succ_getD _ 4 (by rw [ports21.1]; exact lt4)
      _ = [9,5,13,6+r.val,v] :=
        congrArg (fun q : List Nat => q ++ [v]) route.row21
  have vb : v≤18 := ports21.2.2.1 v
    (List.mem_of_mem_take (by rw [q21v]; simp))
  let t : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have tval : t.val=(rows.getD (base+21) []).getD 4 0 := rfl
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,6+r.val,t.val] := q21v
  have seed : Terminal17HighSixth.row21 (3 : Fin 5) x a b c d=
      [9,5,13,6+r.val,t.val] := p.q21.symm.trans q21
  have q22 : (rows.getD (base+22) []).take 5=tail22 r t e := by
    have full := p.q22
    change (rows.getD (base+22) []).take 5=
      (step 21 (Terminal17HighSixth.row21 (3 : Fin 5) x a b c d) e.val).take 5 at full
    simpa only [seed,tail22] using full
  obtain ⟨f',fa,edge22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f'.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := fa
  have fsame : f'.val=f.val := fcut.trans p.fcut.symm
  have q23 : (rows.getD (base+23) []).take 5=tail23 r t e f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f'.val).take 5 at edge22
    simpa only [q22,fsame,tail23] using edge22
  obtain ⟨g,ga,edge23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw5 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ga
  have q24 : (rows.getD (base+24) []).take 5=tail24 r t e f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at edge23
    simpa only [q23,tail24] using edge23
  obtain ⟨h,ha,edge24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw5 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := ha
  have q25 : (rows.getD (base+25) []).take 4=tail25 r t e f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at edge24
    simpa only [q24,tail25] using edge24
  have gate21 : (t.val+e.val)/10=cut21 r := by
    simpa only [seed] using p.inner21.symm.trans route.inlet21
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23 := take_value _ _ 5 4 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23))
    4 (by rw [ports23.1]; exact lt4)
  have inner23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((tail23 r t e f).getD 4 0+g.val)/10 := by
    simpa only [value23,←gcut] using rec23
  have gate23 := inner23.symm.trans route.inlet23
  have future := actual_future width rows hc base hb hw4 r route
  have fourth_values := actual_fourth_values rows base r future
  have value25 := take_value _ _ 4 3 (by decide) q25
  rw [value25] at fourth_values
  have selected := tail_certificate r t e f g h gate21 gate23 fourth_values
  refine ⟨r,x,t,a,b,c,d,e,f,g,h,?_⟩
  exact {
    original := p
    coarse := route
    tval := tval
    gcut := gcut
    hcut := hcut
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    gate21 := gate21
    gate23 := gate23
    fourth_values := fourth_values
    selection := selected
    future := future }

private theorem phases_twenty (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+20)-1=base+19 ∧ (base+19+1)%240=base+20 ∧
    (base+20+1)%240=base+21 ∧ base+19<240 ∧ base+20<240 ∧
    clock ((base+20)-1)=0 ∧ advance ((base+20)-1)≠1 ∧
    clock (base+20)=1 ∧ advance (base+20)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_twenty (l : Nat) (hl : l≤1) :
    (norm [12,15,9,3,13,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem caps_phase20_thirteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q : (rows.getD (base+20) []).take 6=[12,15,9,3,13,9])
    (cutB : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0)
    (cutC : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) :
    False := by
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ :=
    phases_twenty base hb
  have edgeA0 := actual_edge width rows hc (base+19) ltA
  have edgeA : edgeB width ((base+20)-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+20) ltB
  have edgeB' : edgeB width (base+20) (rows.getD (base+20) [])
      (rows.getD (base+21) [])=true := by
    simpa only [nextB] using edgeB0
  have lo : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 6=1 := by
    change (norm ((rows.getD (base+20) []).take 6)
      (leftLow (base+20) (cut (base+20)))).2=1
    rw [q]
    exact low_twenty _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+20) (rows.getD (base+20) [])
    (rows.getD (base+21) []) edgeB'
  have value : (rows.getD (base+20) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q
  have prevB : highDigitAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports.1]; exact cut_index_lt width 6 (by decide) hw)]
    change ((rows.getD (base+20) []).getD 5 0+
      highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6)%10=9
    rw [value,cutB]
  have nextCut : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+20+1)%240)) (6-1)=0 := by
    simpa only [nextB] using cutC
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    6 (by decide) hw lo cutB nextCut prevB

private theorem phases_twenty_four (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_twenty_four (l : Nat) (hl : l≤1) :
    (norm [14,3,18,5,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem caps_phase24_five_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q : (rows.getD (base+24) []).take 5=[14,3,18,5,9])
    (cutB : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (cutC : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1) :
    False := by
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ :=
    phases_twenty_four base hb
  have edgeA0 := actual_edge width rows hc (base+23) ltA
  have edgeA : edgeB width ((base+24)-1) (rows.getD (base+23) [])
      (rows.getD (base+24) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+24) ltB
  have edgeB' : edgeB width (base+24) (rows.getD (base+24) [])
      (rows.getD (base+25) [])=true := by
    simpa only [nextB] using edgeB0
  have lo : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 5=0 := by
    change (norm ((rows.getD (base+24) []).take 5)
      (leftLow (base+24) (cut (base+24)))).2=0
    rw [q]
    exact low_twenty_four _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+24) (rows.getD (base+24) [])
    (rows.getD (base+25) []) edgeB'
  have value : (rows.getD (base+24) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q
  have prevB : highDigitAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 (by rw [ports.1]; exact cut_index_lt width 5 (by decide) hw)]
    change ((rows.getD (base+24) []).getD 4 0+
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5)%10=0
    rw [value,cutB]
  have nextCut : highCarryAt (rows.getD (base+25) [])
      (scalarCarry ((base+24+1)%240)) (5-1)=1 := by
    simpa only [nextB] using cutC
  exact MovingColumnTrap.moving_no_trap width (base+24)
    (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    5 (by decide) hw lo cutB nextCut prevB

private theorem middle_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 1 x t a b c d e f g h)
    (tt : t.val=3) (ee : e.val=0) : False := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let z : Nat := (rows.getD (base+20) []).getD 5 0
  have q20z : (rows.getD (base+20) []).take 6=[12,15,9,3,13,z] := by
    calc
      _ = (rows.getD (base+20) []).take 5 ++ [z] :=
        take_succ_getD _ 5 (by rw [ports20.1]; exact (width_bounds width hw).2.2.2)
      _ = [12,15,9,3,13,z] :=
        congrArg (fun q : List Nat => q ++ [z]) p.coarse.row20
  have zb : z≤18 := ports20.2.2.1 z
    (List.mem_of_mem_take (by rw [q20z]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  have q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,13,Z.val] := q20z
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,7,3] := by
    simpa only [tt] using p.q21
  have edge20 := p.original.q21
  change (rows.getD (base+21) []).take 5=
    (step 20 (Terminal17HighSixth.row20 (3 : Fin 5) x a b c) d.val).take 5 at edge20
  rw [←p.original.q20,q20] at edge20
  obtain ⟨zz,dd⟩ := middle_three_inverse Z d (edge20.symm.trans q21)
  have literal : (rows.getD (base+20) []).take 6=[12,15,9,3,13,9] := by
    simpa only [zz] using q20
  exact caps_phase20_thirteen_nine_excluded width rows hc base hb hw literal
    (p.original.dcut.symm.trans dd) (p.original.ecut.symm.trans ee)

private theorem middle_large_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 1 x t a b c d e f g h)
    (gg : g.val=0) (hh : h.val=1)
    (bad : (t.val=4 ∧ e.val=0) ∨ (t.val=8 ∧ e.val=1)) : False := by
  have g0 : g=0 := Fin.ext gg
  have h1 : h=1 := Fin.ext hh
  have literals :
      tail24 1 t e f g=[14,3,18,5,9] ∧
      tail25 1 t e f g h=[8,12,14,15] := by
    rcases bad with s | s
    · have t4 : t=4 := Fin.ext s.1
      have e0 : e=0 := Fin.ext s.2
      rw [t4,e0,g0,h1]
      exact ⟨(middle_large_rows f).1,(middle_large_rows f).2.1⟩
    · have t8 : t=8 := Fin.ext s.1
      have e1 : e=1 := Fin.ext s.2
      rw [t8,e1,g0,h1]
      exact (middle_large_rows f).2.2
  have q24 := p.q24.trans literals.1
  have q25 := p.q25.trans literals.2
  have value25 : (rows.getD (base+25) []).getD 3 0=15 :=
    take_value _ _ 4 3 (by decide) q25
  have future : Terminal25OtherFourth.ActualProfile rows base 14 := p.future
  unfold Terminal25OtherFourth.ActualProfile at future
  rw [value25] at future
  have cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1 :=
    fourteen_fifteen_cut _ _ _ _ _ _ _ _ future
  exact caps_phase24_five_nine_excluded width rows hc base hb hw q24
    (p.hcut.symm.trans hh) cut25

def MiddleRefined (t e g : Nat) : Prop :=
  g=1 ∧ ((t=7 ∧ e=1) ∨ (t=3 ∧ e=1) ∨ (t=8 ∧ e=0))

theorem profile_middle_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (x t : Fin 19) (a b c d e f g h : Fin 2)
    (p : ActualProfile rows base 1 x t a b c d e f g h) :
    MiddleRefined t.val e.val g.val := by
  rcases p.selection with wrong | middle | wrong
  · have impossible : (1 : Nat)=0 := wrong.1
    omega
  · rcases middle.2 with selected | large
    · rcases selected.2 with small | s | s | s
      · exact (middle_small_excluded width rows hc base hb hw
          x t a b c d e f g h p small.1 small.2).elim
      · exact ⟨selected.1,Or.inl s⟩
      · exact ⟨selected.1,Or.inr (Or.inl s)⟩
      · exact ⟨selected.1,Or.inr (Or.inr s)⟩
    · exact (middle_large_excluded width rows hc base hb
        (width_bounds width hw).1 x t a b c d e f g h p
        large.1 large.2.1 large.2.2).elim
  · have impossible : (1 : Nat)=2 := wrong.1
    omega

theorem caps_low11_high13_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ∃ r : Fin 3, ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base r x t a b c d e f g h ∧
      (r.val=1 → MiddleRefined t.val e.val g.val) := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fifteen_profile width rows hc base hb k11 hentry h13one hv
  refine ⟨r,x,t,a,b,c,d,e,f,g,h,p,?_⟩
  intro hr
  have r1 : r=1 := Fin.ext hr
  subst r
  exact profile_middle_refined width rows hc base hb
    (Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry)
    x t a b c d e f g h p

private theorem route_one (r : Fin 3) (hr : 6+r.val=7) : r=1 := by
  apply Fin.ext
  omega

theorem caps_low11_high13_fifteen_middle_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=7) :
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 ∧
    (((rows.getD (base+21) []).getD 4 0=7 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1) ∨
     ((rows.getD (base+21) []).getD 4 0=3 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1) ∨
     ((rows.getD (base+21) []).getD 4 0=8 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)) := by
  obtain ⟨r,x,t,a,b,c,d,e,f,g,h,p,sharp⟩ :=
    caps_low11_high13_fifteen_refined_profile width rows hc base hb k11 hentry h13one hv
  have value := take_value _ _ 4 3 (by decide) p.coarse.row21
  have r1 : r=1 := route_one r (value.symm.trans v21)
  have refined := sharp (congrArg Fin.val r1)
  simpa only [MiddleRefined,p.tval,p.original.ecut,p.gcut] using refined

#print axioms caps_low11_high13_fifteen_profile
#print axioms caps_phase20_thirteen_nine_excluded
#print axioms caps_phase24_five_nine_excluded
#print axioms profile_middle_refined
#print axioms caps_low11_high13_fifteen_refined_profile
#print axioms caps_low11_high13_fifteen_middle_tail
end W20ScalarT240.Terminal17FifteenFuture
