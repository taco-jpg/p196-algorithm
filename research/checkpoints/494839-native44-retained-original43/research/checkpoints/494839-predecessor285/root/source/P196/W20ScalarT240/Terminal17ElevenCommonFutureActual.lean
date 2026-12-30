import P196.W20ScalarT240.Terminal17ElevenCommonFutureAlgebra
import P196.W20ScalarT240.Terminal17ElevenSixthEightNine
import P196.W20ScalarT240.Terminal17ElevenNinePortsActual
import P196.W20ScalarT240.Terminal25TenFullActual

namespace W20ScalarT240.Terminal17ElevenCommonFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal17FifteenFuture Terminal17FifteenOuter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem nine_plus_lt (c : Fin 2) : 9+c.val<19 := by
  have bound := c.isLt
  omega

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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x t : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  original : Terminal17HighSixth.ActualProfile rows base (1 : Fin 5) x a b c d e f
  source : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0)
  tval : t.val=(rows.getD (base+21) []).getD 4 0
  tlink : t.val=9+c.val
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5
  carry_selection : (c.val=0 ∧ t.val=9 ∧ e.val=1 ∧ f.val=1) ∨
    (c.val=1 ∧ t.val=10 ∧ e.val=0)
  last23 : g.val=0
  last24 : h.val=1
  q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,t.val]
  q22 : (rows.getD (base+22) []).take 5=tail22 2 t e
  q23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9]
  q24 : (rows.getD (base+24) []).take 5=[14,3,18,10,9]
  q25 : (rows.getD (base+25) []).take 4=[8,12,10,1]
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0
  q26 : (rows.getD (base+26) []).take 4=[17,5,1,3]
  q27 : (rows.getD (base+27) []).take 4=[14,13,6,4]
  q28 : (rows.getD (base+28) []).take 4=[9,7,13,8]
  q29 : (rows.getD (base+29) []).take 3=[17,11,12]
  future : Terminal25TenFull.ActualProfile rows base

theorem caps_low11_high13_eleven_common_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    ∃ x t : Fin 19, ∃ a b c d e f g h : Fin 2,
      ActualProfile rows base x t a b c d e f g h := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  have choices := Terminal17ElevenEarlySixth.caps_low11_high13_eleven_sixth_cut_profile
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨cut19five,cut21four,cut23four,_row21,_row22,_row23,_row24,row25three⟩ :=
    Terminal17ElevenEarlySixth.caps_low11_high13_eleven_return_ten
      width rows hc base hb k11 hentry h13one hv
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := Terminal17ElevenSixth.index_eleven j (p.jval.trans hv)
  subst j
  have source : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0) := by
    rcases choices.1 with s | s
    · exact Or.inl ⟨p.xval.trans s.1,p.acut.trans s.2⟩
    · exact Or.inr ⟨p.xval.trans s.1,p.acut.trans s.2⟩
  have seed : (rows.getD (base+21) []).take 5=[9,5,13,8,9+c.val] := by
    rcases source with s | s
    · have xx : x=(8 : Fin 19) := Fin.ext s.1
      have aa : a=(1 : Fin 2) := Fin.ext s.2
      have q := p.q21
      rw [xx,aa] at q
      exact q.trans (eight_rows b c d).2.2.2
    · have nine := Terminal17ElevenNinePorts.caps_low11_high13_eleven_sixth_nine_profile
        width rows hc base hb k11 hentry h13one hv (p.xval.symm.trans s.1)
      have cc : c.val=1 := p.ccut.trans nine.cut19
      rw [cc]
      exact nine.q21
  let t : Fin 19 := ⟨9+c.val,nine_plus_lt c⟩
  have tlink : t.val=9+c.val := rfl
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,t.val] := seed
  have tval : t.val=(rows.getD (base+21) []).getD 4 0 :=
    (take_value _ _ 5 4 (by decide) q21).symm
  have seedRow : Terminal17HighSixth.row21 (1 : Fin 5) x a b c d=
      [9,5,13,8,t.val] := p.q21.symm.trans q21
  have q22 : (rows.getD (base+22) []).take 5=tail22 2 t e := by
    have q := p.q22
    change (rows.getD (base+22) []).take 5=
      (step 21 (Terminal17HighSixth.row21 (1 : Fin 5) x a b c d) e.val).take 5 at q
    simpa only [seedRow,tail22] using q
  obtain ⟨f2,fraw,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f2.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := fraw
  have fsame : f2.val=f.val := fcut.trans p.fcut.symm
  have q23 : (rows.getD (base+23) []).take 5=tail23 2 t e f := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f2.val).take 5 at e22
    simpa only [q22,fsame,tail23] using e22
  obtain ⟨g,graw,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw5 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := graw
  have q24 : (rows.getD (base+24) []).take 5=tail24 2 t e f g := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at e23
    simpa only [q23,tail24] using e23
  obtain ⟨h,hraw,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw5 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5 := hraw
  have q25 : (rows.getD (base+25) []).take 4=tail25 2 t e f g h := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at e24
    simpa only [q24,tail25] using e24
  have gate21 : (t.val+e.val)/10=cut21 (2 : Fin 3) := by
    simpa only [seedRow] using p.inner21.symm.trans cut21four
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have value23 := take_value _ _ 5 4 (by decide) q23
  have recurrence := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23))
    4 (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
  have inner23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((tail23 2 t e f).getD 4 0+g.val)/10 := by
    simpa only [value23,←gcut] using recurrence
  have gate23 : ((tail23 2 t e f).getD 4 0+g.val)/10=cut23 (2 : Fin 3) :=
    inner23.symm.trans cut23four
  have future := Terminal25TenFull.caps_phase25_ten_full_profile width rows hc base hb
    (take_value _ _ 3 2 (by decide) row25three)
  have fourth_values := ten_fourth_values (2 : Fin 3) (by decide) _ _ _ _ _ _ _ _ future
  have value25 := take_value _ _ 4 3 (by decide) q25
  rw [value25] at fourth_values
  have selected := tail_certificate 2 t e f g h gate21 gate23 fourth_values
  obtain ⟨g0,h1,selection⟩ := small_tail_selection c.val t.val e.val f.val g.val h.val
    (Nat.le_of_lt_succ c.isLt) tlink selected
  have small : (t.val=9 ∧ e.val=1 ∧ f.val=1) ∨ (t.val=10 ∧ e.val=0) := by
    rcases selection with s | s
    · exact Or.inl s.2
    · exact Or.inr s.2
  have gg : g=(0 : Fin 2) := Fin.ext g0
  have hh : h=(1 : Fin 2) := Fin.ext h1
  have tail := two_tail_certificate t e f small
  have row23 : (rows.getD (base+23) []).take 5=[16,11,8,15,9] := q23.trans tail.1
  have row24 : (rows.getD (base+24) []).take 5=[14,3,18,10,9] := by
    rw [gg] at q24
    exact q24.trans tail.2.1
  have row25 : (rows.getD (base+25) []).take 4=[8,12,10,1] := by
    rw [gg,hh] at q25
    exact q25.trans tail.2.2
  obtain ⟨cut25,cut27,row26,row27,row28,row29⟩ := ten_one_future _ _ _ _ _ _ _ _ future
    (take_value _ _ 4 3 (by decide) row25)
  exact ⟨x,t,a,b,c,d,e,f,g,h,{
    original := p, source := source, tval := tval, tlink := tlink,
    gcut := gcut, hcut := hcut, carry_selection := selection, last23 := g0, last24 := h1,
    q21 := q21, q22 := q22, q23 := row23, q24 := row24, q25 := row25,
    cut25 := cut25, cut27 := cut27,
    q26 := row26, q27 := row27, q28 := row28, q29 := row29, future := future }⟩

theorem caps_low11_high13_eleven_phase25_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=1 ∧
    (rows.getD (base+25) []).take 4=[8,12,10,1] ∧
    (rows.getD (base+29) []).take 3=[17,11,12] := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p⟩ := caps_low11_high13_eleven_common_future
    width rows hc base hb k11 hentry h13one hv
  exact ⟨p.gcut.symm.trans p.last23,p.hcut.symm.trans p.last24,
    p.cut25,p.cut27,p.future.1,p.q25,p.q29⟩

#print axioms caps_low11_high13_eleven_common_future
#print axioms caps_low11_high13_eleven_phase25_one
end W20ScalarT240.Terminal17ElevenCommonFuture
