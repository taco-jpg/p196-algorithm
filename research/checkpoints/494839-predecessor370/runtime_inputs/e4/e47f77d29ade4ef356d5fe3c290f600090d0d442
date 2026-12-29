import P196.W20ScalarT240.Terminal17FourteenFutureAlgebra
import P196.W20ScalarT240.Terminal17HighSixthActual
import P196.W20ScalarT240.Terminal28NineDualExcluded

namespace W20ScalarT240.Terminal17FourteenFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤24) : base+t<240 := by omega

private theorem width_bounds (width : Nat) (hw : 6≤width) :
    5≤width ∧ 4≤width ∧ 4<width := by omega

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

private theorem shorten_three (q : List Nat) (v w : Nat)
    (hp : q.take 4=[8,12,v,w]) : q.take 3=[8,12,v] := by
  have value : (q.take 4).take 3=[8,12,v] :=
    congrArg (fun s : List Nat => s.take 3) hp
  simpa only [List.take_take] using value

private theorem source_fourteen (j : Fin 5)
    (hv : Terminal17HighSixth.sourceFifth j=14) : j=2 := by
  have cases_j : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  rcases cases_j with h | h | h | h | h
  · simp [Terminal17HighSixth.sourceFifth,h] at hv
  · simp [Terminal17HighSixth.sourceFifth,h] at hv
  · exact Fin.ext h
  · simp [Terminal17HighSixth.sourceFifth,h] at hv
  · simp [Terminal17HighSixth.sourceFifth,h] at hv

private theorem fifth_fourteen_middle_one
    (v a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (p : Terminal17ElevenHighFifth.Profile v a b c d e q18 q19 q20 q21)
    (hv : v=14) : c=1 := by
  rcases p.2.2.2 with p | p | p | p | p
  · exact p.2.1
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega
  · rcases p.1 with h | h <;> omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  original : Terminal17HighSixth.ActualProfile rows base (2 : Fin 5) x a b c d e f
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  source_case : (x.val=13 ∧ a.val=1) ∨ (x.val=18 ∧ a.val=0)
  middle_one : c.val=1
  next_zero : d.val=0
  tail_zero : e.val=0
  g_zero : g.val=0
  h_one : h.val=1
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,4,0]
  q22 : (rows.getD (base+22) []).take 5=[18,11,6,9,0]
  q23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9]
  q24 : (rows.getD (base+24) []).take 5=[14,3,18,10,9]
  q25 : (rows.getD (base+25) []).take 4=[8,12,10,1]
  cut23_four : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=0
  cut24_four : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4=1
  future : Terminal25TenElevenFourth.ActualTenSmallProfile rows base 1

theorem caps_low11_high13_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) :
    ∃ x : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base x a b c d e f g h := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨hw5,hw4,lt4⟩ := width_bounds width hw6
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ :=
    Terminal17HighSixth.caps_low11_high13_sixth_profile
      width rows hc base hb k11 hentry h13one
  have jtwo : j=2 := source_fourteen j (p.jval.trans hv)
  subst j
  have fifth := Terminal17ElevenHighFifth.caps_low11_high13_fifth_profile
    width rows hc base hb k11 hentry h13one
  have cut19five : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 :=
    fifth_fourteen_middle_one _ _ _ _ _ _ _ _ _ _ fifth hv
  have gate19 : ((Terminal17HighSixth.row19 (2 : Fin 5) x a b).getD 5 0+c.val)/10=1 :=
    p.inner19.symm.trans cut19five
  have cover := Terminal17HighSixth.cover_fourteen x.val a.val p.cover
  obtain ⟨t,seed,row21eq⟩ := seed_certificate x a b c d cover gate19
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,4,t.val] :=
    p.q21.trans row21eq
  have q22 : (rows.getD (base+22) []).take 5=tail22 t e := by
    have full := p.q22
    change (rows.getD (base+22) []).take 5=
      (step 21 (Terminal17HighSixth.row21 (2 : Fin 5) x a b c d) e.val).take 5 at full
    simpa only [row21eq,tail22] using full
  obtain ⟨f',fa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f'.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := fa
  have fsame : f'.val=f.val := fcut.trans p.fcut.symm
  have q23 : (rows.getD (base+23) []).take 5=tail23 t e f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f'.val).take 5 at e22
    simpa only [q22,fsame,tail23] using e22
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw5 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ga
  have q24 : (rows.getD (base+24) []).take 5=tail24 t e f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at e23
    simpa only [q23,tail24] using e23
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw5 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := ha
  have q25 : (rows.getD (base+25) []).take 4=tail25 t e f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at e24
    simpa only [q24,tail25] using e24
  have checked := tail_certificate t e f g h
  have not11 : (tail25 t e f g h).getD 2 0≠11 := by
    intro bad
    have full : (rows.getD (base+25) []).take 4=
        [8,12,11,(tail25 t e f g h).getD 3 0] :=
      q25.trans (by simpa only [bad] using checked.1)
    exact Terminal28NineDual.caps_phase25_eleven_excluded width rows hc base hb hw4
      (shorten_three _ _ _ full)
  have not0 : (tail25 t e f g h).getD 3 0≠0 := by
    intro bad
    have third10 : (tail25 t e f g h).getD 2 0=10 := by
      rcases checked.2.1 with ten | eleven
      · exact ten
      · exact False.elim (not11 eleven)
    have full : (rows.getD (base+25) []).take 4=[8,12,10,0] :=
      q25.trans (by simpa only [third10,bad] using checked.1)
    exact Terminal25TenElevenFourth.caps_phase25_ten_zero_fourth_excluded
      width rows hc base hb hw4 full
  obtain ⟨tz,ez,gz,ho,v22,v23,v24,v25⟩ := tail_selection t e f g h not11 not0
  obtain ⟨source_case,cone,dzero⟩ := seed_zero x.val a.val c.val d.val t.val seed tz
  have q21zero : (rows.getD (base+21) []).take 5=[9,5,13,4,0] :=
    q21.trans (congrArg (fun z : Nat => [9,5,13,4,z]) tz)
  have q22zero : (rows.getD (base+22) []).take 5=[18,11,6,9,0] := q22.trans v22
  have q23nine : (rows.getD (base+23) []).take 5=[16,11,8,15,9] := q23.trans v23
  have q24nine : (rows.getD (base+24) []).take 5=[14,3,18,10,9] := q24.trans v24
  have q25one : (rows.getD (base+25) []).take 4=[8,12,10,1] := q25.trans v25
  have value23 : (rows.getD (base+23) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q23nine
  have value24 : (rows.getD (base+24) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q24nine
  have gzero : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 :=
    gcut.symm.trans gz
  have hone : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 :=
    hcut.symm.trans ho
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23))
    4 (by rw [ports23.1]; exact lt4)
  have rec24 := highCarryAt_eq (rows.getD (base+24) []) (scalarCarry (base+24))
    4 (by rw [ports24.1]; exact lt4)
  have cut23four : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=0 := by
    simpa only [value23,gzero] using rec23
  have cut24four : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4=1 := by
    simpa only [value24,hone] using rec24
  have future := Terminal25TenElevenFourth.caps_phase25_ten_small_fourth_profile
    width rows hc base hb hw4 (1 : Fin 2) q25one
  refine ⟨x,a,b,c,d,e,f,g,h,?_⟩
  exact {
    original := p
    gcut := gcut
    hcut := hcut
    source_case := source_case
    middle_one := cone
    next_zero := dzero
    tail_zero := ez
    g_zero := gz
    h_one := ho
    q21 := q21zero
    q22 := q22zero
    q23 := q23nine
    q24 := q24nine
    q25 := q25one
    cut23_four := cut23four
    cut24_four := cut24four
    future := future }

theorem caps_low11_high13_fourteen_sixth_tight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) :
    ((rows.getD (base+17) []).getD 5 0=13 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
    ((rows.getD (base+17) []).getD 5 0=18 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0) := by
  obtain ⟨x,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fourteen_profile width rows hc base hb k11 hentry h13one hv
  simpa only [p.original.xval,p.original.acut] using p.source_case

theorem caps_low11_high13_fourteen_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 ∧
    highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4=1 := by
  obtain ⟨x,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fourteen_profile width rows hc base hb k11 hentry h13one hv
  exact ⟨p.original.ccut.symm.trans p.middle_one,p.original.dcut.symm.trans p.next_zero,
    p.original.ecut.symm.trans p.tail_zero,p.gcut.symm.trans p.g_zero,
    p.hcut.symm.trans p.h_one,p.cut23_four,p.cut24_four⟩

theorem caps_low11_high13_fourteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) :
    (rows.getD (base+21) []).take 5=[9,5,13,4,0] ∧
    (rows.getD (base+22) []).take 5=[18,11,6,9,0] ∧
    (rows.getD (base+23) []).take 5=[16,11,8,15,9] ∧
    (rows.getD (base+24) []).take 5=[14,3,18,10,9] ∧
    (rows.getD (base+25) []).take 4=[8,12,10,1] ∧
    (rows.getD (base+26) []).take 4=[17,5,1,3] ∧
    (rows.getD (base+27) []).take 4=[14,13,6,4] ∧
    (rows.getD (base+28) []).take 4=[9,7,13,8] ∧
    (rows.getD (base+29) []).take 3=[17,11,12] := by
  obtain ⟨x,a,b,c,d,e,f,g,h,p⟩ :=
    caps_low11_high13_fourteen_profile width rows hc base hb k11 hentry h13one hv
  obtain ⟨_x,_a,_c,_h,q26,q27,q28,q29⟩ := p.future
  exact ⟨p.q21,p.q22,p.q23,p.q24,p.q25,q26,q27,q28,q29⟩

#print axioms caps_low11_high13_fourteen_profile
#print axioms caps_low11_high13_fourteen_sixth_tight
#print axioms caps_low11_high13_fourteen_cuts
#print axioms caps_low11_high13_fourteen_future
end W20ScalarT240.Terminal17FourteenFuture
