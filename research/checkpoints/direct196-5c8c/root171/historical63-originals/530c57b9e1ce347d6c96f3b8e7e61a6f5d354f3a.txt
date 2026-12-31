import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual

namespace W20ScalarT240.Terminal57FiveFifteenFourteenClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenFourteenClosedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenFourteenClosedEdge

elab "p196FiveFifteenFourteenClosedPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenFourteenClosedPhaseLt

elab "p196FiveFifteenFourteenClosedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenFourteenClosedForward

elab "p196FiveFifteenFourteenClosedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenFourteenClosedValue

elab "p196FiveFifteenFourteenClosedTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenFourteenClosedTakeSucc

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by rw [ports.1]; omega
  calc
    _ = ((rows.getD t []).getD n 0+
      highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
        highCarryAt_eq _ _ n hi
    _ = _ := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem extend_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let x0 := (rows.getD t []).getD n 0
  have hn : n<(rows.getD t []).length := by rw [ports.1]; omega
  have qnext : (rows.getD t []).take (n+1)=p ++ [x0] := by
    rw [take_succ_getD _ n hn,hp]
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [qnext]; simp))
  exact ⟨⟨x0,Nat.lt_succ_of_le xb⟩,rfl,qnext⟩

theorem caps_phase61_eight_twelve_eleven_eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry61 : (rows.getD (base+61) []).take 6=[7,8,12,11,11,18])
    (cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0) :
    False := by
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have minWidth : min 6 width=6 := by
    have lengths := congrArg List.length entry61
    simpa only [List.length_take,ports61.1] using lengths
  have hw6 : 6≤width := calc
    6 = min 6 width := minWidth.symm
    _ ≤ width := Nat.min_le_right _ _
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=late62 a := by
    change (rows.getD (base+62) []).take 6=
      (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
    simpa only [entry61,late62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=late63 a b := by
    change (rows.getD (base+63) []).take 6=
      (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
    simpa only [q62,late63] using out62
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6,
    Nat.lt_succ_of_le (ports63.2.2.2.2.1 6)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6 := rfl
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 c ccut
  have zero : ((late63 a b).getD 5 0+c.val)/10=0 := rec63.symm.trans cut63
  have one := late_high a b c
  omega

theorem caps_phase58_nine_nine_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry58 : (rows.getD (base+58) []).take 6=[16,18,11,11,9,9])
    (cut58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0)
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0)
    (cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0) :
    False := by
  obtain ⟨u,uval,q58⟩ := extend_one width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 hw7 _ entry58
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  have q59 : (rows.getD (base+59) []).take 7=row59 u b := by
    change (rows.getD (base+59) []).take 7=
      (step 58 ((rows.getD (base+58) []).take 7) b.val).take 7 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  have q60 : (rows.getD (base+60) []).take 7=row60 u b c := by
    change (rows.getD (base+60) []).take 7=
      (step 59 ((rows.getD (base+59) []).take 7) c.val).take 7 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have q61 : (rows.getD (base+61) []).take 6=row61 u b c d := by
    change (rows.getD (base+61) []).take 6=
      (step 60 ((rows.getD (base+60) []).take 7) d.val).take 6 at out60
    simpa only [q60,row61] using out60
  have rec58 := actual_cut width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 6 hw7 _ q58 b bcut
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 6 hw7 _ q59 c ccut
  have first : (u.val+b.val)/10=0 := rec58.symm.trans cut58
  have middle : ((row59 u b).getD 6 0+c.val)/10=0 := rec59.symm.trans cut59
  have entry61 : (rows.getD (base+61) []).take 6=[7,8,12,11,11,18] :=
    q61.trans (forward_certificate u b c d first middle)
  exact caps_phase61_eight_twelve_eleven_eighteen_excluded
    width rows hc base hb entry61 cut63

theorem caps_phase57_five_fifteen_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    False := by
  have p := Terminal57FiveFifteenFourteenNext.caps_phase57_five_fifteen_fourteen_next_profile
    width rows hc base hb hfive hfifteen hfourteen
  obtain ⟨i,a,b,c,d,prior⟩ := p.previous
  have value : 8+i.val=9 :=
    prior.ival.trans (take_value _ _ 6 5 (by decide) p.q57)
  have i1 : i.val=1 := by omega
  have a0 : a.val=0 := prior.acut.trans p.cut57_six
  have fixedI : i=(1 : Fin 2) := Fin.ext i1
  have fixedA : a=(0 : Fin 2) := Fin.ext a0
  have entry58 : (rows.getD (base+58) []).take 6=[16,18,11,11,9,9] := by
    have image := prior.q58
    rw [fixedI,fixedA] at image
    exact image.trans fixed58
  exact caps_phase58_nine_nine_tail_excluded width rows hc base hb p.width7
    entry58 p.cut58_six p.cut59_six p.cut63_five

#print axioms caps_phase61_eight_twelve_eleven_eighteen_excluded
#print axioms caps_phase58_nine_nine_tail_excluded
#print axioms caps_phase57_five_fifteen_fourteen_excluded
end W20ScalarT240.Terminal57FiveFifteenFourteenClosed
